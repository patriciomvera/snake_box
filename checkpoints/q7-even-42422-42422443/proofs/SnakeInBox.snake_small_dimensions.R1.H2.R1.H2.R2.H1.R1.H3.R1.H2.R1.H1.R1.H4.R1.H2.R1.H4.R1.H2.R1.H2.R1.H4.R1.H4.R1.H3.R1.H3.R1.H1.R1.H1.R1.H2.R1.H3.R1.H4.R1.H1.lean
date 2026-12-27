import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s33286 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 6789194540624220913696) (lf 90117)) (node (lf 99517413499043) (lf 12482723868) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 140754334187576) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1138699) (lf 3539291) (lf 8560118009296671146032) (lf 1138699)) (node (lf 1417261) (lf 113261241024556) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 9372062995410194464846) (lf 16040730831) (lf 16040730831)) (node (lf 8523735087) (lf 5903651734897633214476) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 136348368306204) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1035926877187260468) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650887) (lf 140754333827084) (lf 16577650887) (lf 16577650887)) (node (lf 8523800663) (lf 6936669404126758780942) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868939) (lf 16912539772) (lf 120409073868939) (lf 120409073868939)) (node (lf 136351858458776) (lf 1144037459110920246) (lf 136351858458776) (lf 136351858458776)) (node (lf 6510288929) (lf 792721501991600160) (lf 6510288929) (lf 6510288929)) (node (lf 141304359002337) (lf 7674701299961603538964) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597575) (lf 3473719) (lf 1153024869437767712) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 123151745384476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 131956697071716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1044959920871243838) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 1153049059767681072) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 9298167914032467279916) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353743) (lf 9371954915616207143002) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 7674566187574735667212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 1135002772669693998) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8043708256622689763380) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 140752723230734) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466033208) (lf 1153018271159943182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214830093) (lf 136348502523980) (lf 2214830093) (lf 2214830093)) (node (lf 9224227824150620029098) (lf 136351925076026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 1022420480512458788) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 6936768487716607623190) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3227973) (lf 7674593222366639472676) (lf 1105927)) (node (lf 3288670245) (lf 1135024762163740700) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1117005965339246668) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1044959922079203408) (lf 1958059) (lf 1958059))) (node (node (lf 9961593105863866925062) (lf 3252619) (lf 7969930291925018607676) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 117659421818926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 9298240000213807661152) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 7969786150348663422988) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 138547525812278) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995733) (lf 12482723894) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569883) (lf 1022401787874983958) (lf 14698569883) (lf 14698569883)) (node (lf 1153058409375531192) (lf 6493947549655459119124) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12819062927) (lf 1080987064797626464) (lf 12819062927) (lf 12819062927)) (node (lf 103916399665325) (lf 9371927876426256826426) (lf 103916399665325) (lf 103916399665325)) (node (lf 1044961022799544484) (lf 1022424878693253158) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 7674638259462424887334) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1117019159478976540) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1144037459110920268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389500973) (lf 5682263784414951669772) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 3441023) (lf 1153049061915164752) (lf 5436088337)) (node (lf 105015105872015) (lf 9371873826633658515502) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 1022398488668962828) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 8560226075896518934540) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 15033491552) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 125351037075510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255887) (lf 1022405086678351898) (lf 15101255887) (lf 15101255887)) (node (lf 139105000063164) (lf 7674584206371291693076) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 123156108083344) (lf 1008901980485435420) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 17046683724) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 140749300326448) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 7010609509406131847194) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3408175) (lf 7969786161343779700768) (lf 548871)) (node (lf 125905692598437) (lf 13825064988) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369576645) (lf 126458467762266) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915945) (lf 1022425979681292348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3375461) (lf 1153024870511509552) (lf 9597722763)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781587041621250719886) (lf 9150566962934502342742) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 7010456379322219577356) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 11543814188) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 12080218164) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7010483402019495477262) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477275) (lf 17046757502) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 1117019159478976566) (lf 1531963) (lf 1531963)) (node (lf 15101272273) (lf 1022420480244023328) (lf 15101272273) (lf 15101272273)) (node (lf 141304224686305) (lf 1153049057888632852) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3277113) (lf 8560145022098342395936) (lf 1335443)) (node (lf 127005338443943) (lf 136347495530524) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 131956831289446) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 1022431477776384068) (lf 811083) (lf 811083))) (node (node (lf 95117487743115) (lf 3285391) (lf 7674701319752812838968) (lf 95117487743115)) (node (lf 103915728511117) (lf 8264952088618760306734) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 9150621008329054142554) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347121) (lf 6493992581253686394892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 47832447000599) (lf 98964972601396) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 9298122882434240004148) (lf 1482805) (lf 1482805)) (node (lf 15101272265) (lf 1022407285298987028) (lf 15101272265) (lf 15101272265)) (node (lf 141303956299961) (lf 1153024868229808142) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4093878293) (lf 1026933973798649934) (lf 4093878293) (lf 4093878293)) (node (lf 9224227823600260169882) (lf 981886979388571706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 1153022669743390742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3162439) (lf 7231916400593078714404) (lf 581639)) (node (lf 7046832169) (lf 1080983764853276700) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1080981565829988428) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 140752723837016) (lf 2056363) (lf 2056363))) (node (node (lf 113811198697611) (lf 3449251) (lf 7969930293024530235454) (lf 113811198697611)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 9298194966416557129828) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 7674674273965792755724) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 927843783054671877) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 13825065014) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389402715) (lf 1022418280549646358) (lf 8389402715) (lf 8389402715)) (node (lf 1007707) (lf 8559982885914686996500) (lf 1007707) (lf 1007707))) (node (node (lf 1237135) (lf 1144039658738401380) (lf 1237135) (lf 1237135)) (node (lf 103916332548268) (lf 9298185936127558189114) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798918) (lf 1022435873809694758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 8560009910810986151962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3424599) (lf 8560118003799113007142) (lf 1646727)) (node (lf 3959775267) (lf 1135043453861691420) (lf 3959775267) (lf 3959775267)) (node (lf 5436448781) (lf 1135032458745249868) (lf 5436448781) (lf 5436448781)) (node (lf 16175177901) (lf 6789068428839538032652) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 136348368306183) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 9371927869829187059758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 1022407284762116108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389599349) (lf 6124985643284297842702) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 1144027563506122806) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089185) (lf 1022418280818081818) (lf 2089185) (lf 2089185)) (node (lf 1720444884832141374) (lf 7674593213570546450452) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11476967587) (lf 1008905279020367900) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 125358150811726) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 1022420481854636088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277089) (lf 1153025968546758682) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7010591498306157215776) (lf 286739)) (node (lf 8412526037914533249156) (lf 15301640220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 139652607492186) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 1044959920737026108) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3506533) (lf 1153025970023153712) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 139649520484396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 9371954913417183887446) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 1153006176397639692) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1144008872278605868) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 125356405981236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882073) (lf 1022420479036063758) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 1153009475066789902) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946378261) (lf 123154228576332) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550600218) (lf 12482871354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101206689) (lf 1022431475360464928) (lf 15101206689) (lf 15101206689)) (node (lf 1157564759124410592) (lf 6051252714582900473878) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 106501) (lf 3440955) (lf 8560172043696106668064) (lf 106501)) (node (lf 1035920284480454790) (lf 1026933971449659420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 136355548954736) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 140754334285892) (lf 1958125) (lf 1958125))) (node (node (lf 94567463469188) (lf 3457393) (lf 8560226100085774745656) (lf 94567463469188)) (node (lf 130304812884133) (lf 1135002771930923054) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906933904) (lf 9372081016405773746266) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 1153011673955860492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777044238889312262) (lf 1089590) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538661720085) (lf 8855464075059188760628) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 1022421578950361108) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956185305) (lf 7969930266636251168782) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12819112087) (lf 1144031962157006934) (lf 12819112087) (lf 12819112087)) (node (lf 68723570860085) (lf 1144016568389828666) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918533) (lf 140752723410980) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3342663) (lf 7674674287159932289060) (lf 1630343)) (node (lf 12416524455) (lf 1080987063388209180) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1035947767908483148) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 5460875833932270125068) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 3375485) (lf 1153049060707205182) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 981880382318805038) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14161584277) (lf 9372063007504822370404) (lf 14161584277) (lf 14161584277)) (node (lf 111830139851395718072385586) (lf 7674692288364302270476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1089612) (lf 10805780631) (lf 10805780631)) (node (lf 828761849185206420) (lf 15301640246) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389353501) (lf 1022424877619511318) (lf 8389353501) (lf 8389353501)) (node (lf 2056411) (lf 6789122476433113088020) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 94561624227868) (lf 1318945) (lf 1318945)) (node (lf 138551150149804) (lf 14362001484) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108608413863) (lf 1022418282294476848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 6936768489915630878746) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3227993) (lf 7969849215037097885734) (lf 1646725)) (node (lf 12550774955) (lf 98967589650476) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 8855419053356566134862) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 7305577262904345001996) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 1105948) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 9298167915131978907694) (lf 1450033) (lf 1450033)) (node (lf 14564384967) (lf 1022420478901846028) (lf 14564384967) (lf 14564384967)) (node (lf 8389566517) (lf 1153002877996924942) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426366930962) (lf 16107044869) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 66524279136281) (lf 1144031961552699446) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794255) (lf 1022425977399590938) (lf 1794255) (lf 1794255)) (node (lf 141304358953151) (lf 1153018271562596372) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8338730055520019054755) (lf 5100716060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 138552290541646) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1022424879901212728) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227941) (lf 6493992592248802672672) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1153022670414479392) (lf 1335429)) (node (lf 30239724216359) (lf 16912449564) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 1022425979815510078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 3178857) (lf 7969930285327948841008) (lf 13624369291)) (node (lf 103915728511147) (lf 8043708252224643252268) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 9372081014206750490710) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 6936696424625011425292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 11678048302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 1022425976594284558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 125353386082380) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 123157785346106) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441441) (lf 140754333990944) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195139) (lf 7969714098252183502870) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3309887) (lf 1153035864554209312) (lf 1155205)) (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 139654889193596) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 140752723689542) (lf 1941675) (lf 1941675))) (node (node (lf 9961448974183116652550) (lf 3359091) (lf 7231979464182001549372) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 9150422825756193669166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 6936768482219049484300) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 117656804573238) (lf 1253401) (lf 1253401)) (node (lf 103916265447603) (lf 9150620987438333214772) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586587) (lf 1130517865612050452) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315186392) (lf 5903633724897170210836) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1564833) (lf 1026943869269082208) (lf 1564833) (lf 1564833)) (node (lf 33538661785629) (lf 8043744288718243676218) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076771388835266596) (lf 1022420480646676518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 8560226081394077073430) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598023) (lf 3457359) (lf 1153024869706203172) (lf 598023)) (node (lf 15637749925) (lf 1080989262411497500) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1026943867054456908) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 6936615359831718608908) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 3473789) (lf 1153035866970128452) (lf 2214731789)) (node (lf 105015240155303) (lf 8265069182209072152622) (lf 105015240155303) (lf 105015240155303)) (node (lf 118761350267028) (lf 9372063008604333998182) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023603) (lf 1153025967607234572) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 14630469639) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 16912449590) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389238813) (lf 1022435872735952918) (lf 8389238813) (lf 8389238813)) (node (lf 141304224653501) (lf 7674566191972782178324) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089471455658008) (lf 1080958476085461020) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 69823216705583) (lf 15435874380) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 1022424879364341808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 6936804518712649908250) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3391835) (lf 1153035864956862502) (lf 1384601)) (node (lf 11745452171) (lf 102266124582956) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758518798) (lf 8855446074954330406990) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735143) (lf 5903633720499123699724) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 113258757996572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914795094032) (lf 837768490630168628) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 7305586271203111387150) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 16643981317) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 1026943867054456886) (lf 136901614280873) (lf 136901614280873)) (node (lf 2089167) (lf 140752723329050) (lf 2089167) (lf 2089167)) (node (lf 17114718399) (lf 7010609506107596963860) (lf 17114718399) (lf 17114718399))) (node (node (lf 88253503491431971867082756) (lf 123151745204252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 125358687682646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1130517868027969592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 1153011675298037792) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 6936768493214165762080) (lf 155653)) (node (lf 125905692565667) (lf 102259682131996) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 139652339056726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 1022421581634715708) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1006739467) (lf 3318163) (lf 1153022671488221232) (lf 1006739467)) (node (lf 26941055131661) (lf 117659287601196) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448463) (lf 8265123247394833252438) (lf 14027448463) (lf 14027448463)) (node (lf 7449731119) (lf 6493947545257412608012) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 94566925910060) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 1135006070465806388) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430036119) (lf 1022399588314824718) (lf 14430036119) (lf 14430036119)) (node (lf 8523800631) (lf 7010456380421731205134) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 17046683653) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1035953265466703926) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510223393) (lf 1022413883174158368) (lf 6510223393) (lf 6510223393)) (node (lf 141304358969585) (lf 1153025968144105492) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1204363) (lf 3178809) (lf 7305766425083811184672) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 125351037075484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 136354743648356) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 140752723623998) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 7010609525898806263864) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 9371954890327439704108) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178595473) (lf 8486529214475047567450) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 7969714092754625363980) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 12147957909) (lf 12147957909)) (node (lf 12550824099) (lf 8265069185507607035956) (lf 12550824099) (lf 12550824099)) (node (lf 14564384921) (lf 140754333843470) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543862660726840) (lf 1153022669206519822) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4093911069) (lf 138547391594572) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 138550948364346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 1022421580024102948) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3260741) (lf 6789194542823244169252) (lf 122887)) (node (lf 3825541157) (lf 1008926169741606940) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1135020364117164108) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 140752723771472) (lf 1859787) (lf 1859787))) (node (node (lf 9731956875) (lf 3375481) (lf 8560226102284798001212) (lf 9731956875)) (node (lf 1433647) (lf 119858445107246) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 1153018271025725452) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 139647037456438) (lf 2214797333) (lf 2214797333)) (node (lf 99517816152213) (lf 1008908577555300406) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698504347) (lf 1022405086409916438) (lf 14698504347) (lf 14698504347)) (node (lf 2056315) (lf 6789095454835348815892) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 1144037459110920197) (lf 1269903) (lf 1269903)) (node (lf 139100906021045) (lf 8855446063959214129210) (lf 139100906021045) (lf 139100906021045)) (node (lf 1062975421309026468) (lf 1022425978204897318) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260687) (lf 6936696432321592819738) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3342673) (lf 8560081975002093977638) (lf 1187975)) (node (lf 3154485291) (lf 1135033558256893980) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1035953265466703948) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 131403384938639) (lf 8265105211006091182126) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1153035863212032012) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 139646433067062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843415) (lf 1022407285701640218) (lf 1843415) (lf 1843415)) (node (lf 2089087) (lf 1153011674492731412) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 12080021532) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 117661569302606) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 140752723509296) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178785) (lf 7674692296060883664922) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 8560081971703559094304) (lf 155659)) (node (lf 125906229502117) (lf 14362001436) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 131956025983066) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 1130512370738184252) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3391845) (lf 7305766433879904206896) (lf 10403029131)) (node (lf 33538393350157) (lf 131952938975276) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7674539165976971395084) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 11543830572) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 113261777895476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7674566188674247294990) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214830107) (lf 113258623778892) (lf 2214830107) (lf 2214830107)) (node (lf 34638710399003) (lf 1144046255204073526) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248821465) (lf 1022421579755667488) (lf 17248821465) (lf 17248821465)) (node (lf 141303956250849) (lf 6936669408524805292054) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597587) (lf 3309881) (lf 1153025968949411872) (lf 1597587)) (node (lf 127005338427555) (lf 139646433067036) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 136354877866086) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 1022435875822960708) (lf 811051) (lf 811051))) (node (node (lf 774698310208405636) (lf 3375473) (lf 7969849224932702535736) (lf 774698310208405636)) (node (lf 130304812916909) (lf 11677384750) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322158224) (lf 9298239996915272777818) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057660081) (lf 6789140486433576091660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632912558071889926) (lf 1116991671687872519) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 9298140896832749518900) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950553) (lf 1022413882368851988) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 7969849201842958352398) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093878285) (lf 1135020364855738446) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1008908577555447866) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 1130517866685792292) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 7010609507207108591638) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3227975) (lf 7674638258362913259556) (lf 1171591)) (node (lf 7046897705) (lf 1135026961187029020) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1117010363385823308) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 140754334449752) (lf 1663147) (lf 1663147))) (node (node (lf 13892968591) (lf 3473785) (lf 8560226103384309628990) (lf 13892968591)) (node (lf 34637904994319) (lf 138550143057966) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 9371981942711529554020) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 7969822179145682452492) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 1008908580172857402) (lf 5972959257) (lf 5972959257)) (node (lf 103915996881045) (lf 14362001462) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510305309) (lf 1022420479572934678) (lf 6510305309) (lf 6510305309)) (node (lf 1007675) (lf 1153006176934510612) (lf 1007675) (lf 1007675))) (node (node (lf 1564823) (lf 1135033558995271782) (lf 1564823) (lf 1564823)) (node (lf 1135011022429913260) (lf 9372026955618059157562) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 1044959919260631078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 1153009475872096282) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3473751) (lf 1153022670817132582) (lf 1187973)) (node (lf 3959775243) (lf 1144052852273938460) (lf 3959775243) (lf 3959775243)) (node (lf 5167947789) (lf 1080990361923141708) (lf 5167947789) (lf 5167947789)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 98965106622492) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 8412724199592309817390) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419007622332438) (lf 1022408384273760268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 6493920524759159963662) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707979) (lf 15435874309) (lf 50031738707979) (lf 50031738707979)) (node (lf 31339772813337) (lf 981902372551442486) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698602703) (lf 1022420479841370138) (lf 14698602703) (lf 14698602703)) (node (lf 1720444884832075838) (lf 6789194534027151147028) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013838499) (lf 1135006070465789980) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 126457662455886) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 1130506872911527992) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 8560226083593100328986) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 7674674284960909033504) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 15435874332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 125359358771296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 1130531062436134972) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3408231) (lf 7674728336952530599984) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 981879282807177260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434513) (lf 8486529212276024311894) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 6125039685380314759180) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 1144008872412823596) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 131953475846196) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769417) (lf 1022421578547707918) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783959) (lf 1153011674090078222) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025421) (lf 123151745384455) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 113262180548666) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248821409) (lf 1022435873407041568) (lf 17248821409) (lf 17248821409)) (node (lf 1157564759124345056) (lf 6493974572352735019030) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 172037) (lf 3473723) (lf 7674737335355692335136) (lf 172037)) (node (lf 1035923583082487942) (lf 1035941170838618140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 138554572243056) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 1022431477910601798) (lf 1941731) (lf 1941731))) (node (node (lf 94567664820356) (lf 3482023) (lf 1153035866164822072) (lf 94567664820356)) (node (lf 130303739076749) (lf 1144009971319881774) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 8486529217773582450784) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419117745) (lf 7010510422517748121612) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14429659287) (lf 1105974) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 9150611980239078457396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 1022424877485293588) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956185273) (lf 1153035863346249742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319063) (lf 1008926172358901850) (lf 1319063) (lf 1319063)) (node (lf 33539064438813) (lf 8043708259921224646714) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280644) (lf 140754334023716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 139271) (lf 3457357) (lf 8560118002699601379364) (lf 139271)) (node (lf 15637749927) (lf 1135030259721961500) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1080983764853276748) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 5903597691702104670220) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 3391869) (lf 7674737355146901635140) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 1008901980485681198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564237461) (lf 9372081021903331885156) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 8560136003903971360780) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 13825064965) (lf 12416393367) (lf 12416393367)) (node (lf 846776247694688404) (lf 15435874358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389402701) (lf 1022425977131155478) (lf 8389402701) (lf 8389402701)) (node (lf 2056379) (lf 6936696429023057936404) (lf 2056379) (lf 2056379))) (node (node (lf 53328528777241) (lf 11543085084) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 14630469708) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 1022420481317765168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 7010555466210603302938) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3277145) (lf 1153025969352065062) (lf 1253521)) (node (lf 11611234443) (lf 8264952087519248678956) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 9150566958536455831630) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751535) (lf 7674512144379207122956) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 8926101532) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688749) (lf 9371954891426951331886) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577667287) (lf 1022421578413490188) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 5903633721598635327502) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426366930954) (lf 16107217008) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11511025036863824265240) (lf 1008926169741606966) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2089179) (lf 1022431474957811738) (lf 2089179) (lf 2089179)) (node (lf 17249067247) (lf 7010591491709087449108) (lf 17249067247) (lf 17249067247))) (node (node (lf 1351717) (lf 113254932594716) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 139651802185806) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1022425979412856888) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 6789140497428692369440) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 7674692299359418548256) (lf 1597573)) (node (lf 30239724199971) (lf 17046683676) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 138553498501216) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579047833768) (lf 936853182742134846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 8560226095687728234544) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 8043744281021662281772) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 8412724223781565628506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 7010483400919983849484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182728842672787832836) (lf 963865986829303854) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 927840484519936052) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987383320) (lf 1022431474152505358) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66527500640313) (lf 7010555459613533536270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477269) (lf 126452897726540) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 125356808634426) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345375905) (lf 1022408385884373028) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260675) (lf 8560009908611962896406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8560262115688654241824) (lf 1220741)) (node (lf 3288670247) (lf 981902372551442460) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 981897974504865868) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 140754334302278) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 3391859) (lf 7674701321951836094524) (lf 9961593089371192508422)) (node (lf 8707655931444491223180) (lf 9371783754641110941742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 8855473106447699329120) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107209818288) (lf 7010555458514021908492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 119855827861558) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740197) (lf 9298194940028278063156) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107521051) (lf 1022435872601735188) (lf 6107521051) (lf 6107521051)) (node (lf 1153058410315186360) (lf 6789077440436839301140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403111055) (lf 1026943869403299936) (lf 10403111055) (lf 10403111055)) (node (lf 68723570810925) (lf 8265123232001670463546) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 1130506871703568422) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 1153035863883120662) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204817) (lf 3490127) (lf 1153025969217847332) (lf 204817)) (node (lf 12416589993) (lf 1117018059967332380) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1035951066443415628) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 7010402336126691033100) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 3359103) (lf 8560226107782356140102) (lf 3288473613)) (node (lf 97318524477583) (lf 8412643134799017001006) (lf 97318524477583) (lf 97318524477583)) (node (lf 14094467220) (lf 9372081023002843512934) (lf 14094467220) (lf 14094467220)) (node (lf 2056419) (lf 7674728317161321299980) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 15033171973) (lf 14563877013) (lf 14563877013)) (node (lf 31339772698647) (lf 17046683702) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101288655) (lf 1044959918186889238) (lf 15101288655) (lf 15101288655)) (node (lf 140754468946156) (lf 8560009907512451268628) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1297089471455658000) (lf 11677319196) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 69823216672815) (lf 16107044940) (lf 69823216672815) (lf 69823216672815)) (node (lf 8781695141208057757862) (lf 1022425978875985968) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293463) (lf 7010591495007622332442) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646745) (lf 3440987) (lf 1153049059096592422) (lf 1646745)) (node (lf 12550758563) (lf 8264979109117012951084) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 9298167932724164952142) (lf 14027448523) (lf 14027448523)) (node (lf 7449927759) (lf 6936651388628737638412) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 117656804573212) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 981883680853508148) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134471) (lf 1022435872064864268) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 1153003977508569102) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 16644087928) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280857) (lf 1035951066443415606) (lf 136901614280857) (lf 136901614280857)) (node (lf 1144037465285902542) (lf 140754333941786) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 9445881521099734106302) (lf 7674692292762348781588) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274378863047984037892) (lf 126450682740764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 126458199326806) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1022435875017654328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 6789149504627947126816) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 7010555469509138186272) (lf 90119)) (node (lf 125906229436579) (lf 1008908577555300380) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 123159932829786) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608659625) (lf 1130507972691607612) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812045835) (lf 3490145) (lf 7010609521500759752752) (lf 1812045835)) (node (lf 33538124898341) (lf 119858310889516) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198023) (lf 8412697199984778100822) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 6789095450437302304780) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 102266661453876) (lf 132503030833321) (lf 132503030833321)) (node (lf 16577650839) (lf 1022401787338113038) (lf 16577650839) (lf 16577650839)) (node (lf 7986798679) (lf 6493974567954688507918) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 17046741118) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858360472) (lf 1117018059967332406) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287299617) (lf 828750299010629664) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224751857) (lf 8560226080294565445652) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1335435) (lf 3211577) (lf 7674701306558673305632) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 126450682920988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 138553766936676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 140754334236734) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 7674692312553558081592) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 8855464095949909688410) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 8560009903114404757516) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 12080685108) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 9298086853637220974644) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 1022401787740766228) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956300009) (lf 7010609502809062080526) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 33537050976269) (lf 138547525812300) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 139650460008506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 1022424878559035428) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 1153018271696814102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3293509) (lf 6936768495413189017636) (lf 188423)) (node (lf 7046766629) (lf 1026940568519524380) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1144027563506122828) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 140754334384208) (lf 1859755) (lf 1859755))) (node (node (lf 96216999387275) (lf 3408249) (lf 1153035866433257532) (lf 96216999387275)) (node (lf 26941189349391) (lf 123156980039726) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 9372081019704308629600) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 6936804511016068513804) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 12483338298) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 1116994970222805046) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020317460381850) (lf 1022407285433204758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1024123) (lf 6936669407425293664276) (lf 1024123) (lf 1024123))) (node (node (lf 1564827) (lf 1035953267681312868) (lf 1564827) (lf 1564827)) (node (lf 139100906021037) (lf 9298167921729048674362) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 1022431475763118118) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 7674566195271317061658) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3359063) (lf 1153018272770555942) (lf 1253511)) (node (lf 3959791659) (lf 1117024657037197340) (lf 3959791659) (lf 3959791659)) (node (lf 5436448837) (lf 1080989262411497548) (lf 5436448837) (lf 5436448837)) (node (lf 16175177957) (lf 6051198665889813790732) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 8265123225404600696878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426915254295) (lf 1022401787203895308) (lf 65426915254295) (lf 65426915254295)) (node (lf 1728691) (lf 1153049057351761932) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397651) (lf 15301910628) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104730988573316399126) (lf 981897974504865846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603727) (lf 1022408385213284378) (lf 17114603727) (lf 17114603727)) (node (lf 1720444884832141422) (lf 6494001592850987663380) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2617548835) (lf 98961147199516) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 119860592590926) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 140749300523056) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211553) (lf 1153024869035114522) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 1153018272367902752) (lf 286731)) (node (lf 6641602578041397330052) (lf 14630469660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 1022431477239513148) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3424613) (lf 7969849220534656024624) (lf 11476770955)) (node (lf 33538124849165) (lf 136350985551916) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 8486511197877514797142) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 7969687071156861091852) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 94566926090284) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 119858847760436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348809) (lf 1022413881966198798) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 7969714093854136991758) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 117656670355532) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 1144050653250650166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272225) (lf 1022424878290599968) (lf 15101272225) (lf 15101272225)) (node (lf 9482770506747171700960) (lf 7010456384819777716246) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1597603) (lf 3359035) (lf 7305793446681575456800) (lf 1597603)) (node (lf 783718705347707014) (lf 981897974504865820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 138553901154406) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 1044959921273897028) (lf 614443) (lf 614443))) (node (node (lf 79174300680324) (lf 3408241) (lf 1153025970560024632) (lf 79174300680324)) (node (lf 130304007577741) (lf 1008901980485500974) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 9298276025712291807322) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 7231862344203410636812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256777027746147745798) (lf 1144013269854748677) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 8855446060660679245876) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885001) (lf 1022418280415428628) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 1153025967741452302) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819112091) (lf 1144027564110495822) (lf 12819112091) (lf 12819112091)) (node (lf 33539064504365) (lf 1080966172667117626) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 1022435873675477028) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 7674692293861860409366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3260743) (lf 8560081973902582349860) (lf 1237127)) (node (lf 11342766245) (lf 1026943867054456860) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1008926169741606988) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 140753059471464) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 1153035866567475262) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 139649654702126) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564352197) (lf 9372026978707803340900) (lf 14564352197) (lf 14564352197)) (node (lf 811059) (lf 1153022669072302092) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1135009369739460666) (lf 5973155865) (lf 5973155865)) (node (lf 846777897163571364) (lf 14630469686) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389353549) (lf 1022421579084578838) (lf 8389353549) (lf 8389353549)) (node (lf 2072827) (lf 6051252713483388846100) (lf 2072827) (lf 2072827))) (node (node (lf 1564815) (lf 1144040758250029158) (lf 1564815) (lf 1564815)) (node (lf 138551150198964) (lf 9372062984415078187066) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 140752723427366) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 7010510430214329516058) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3178841) (lf 7010609516003201613862) (lf 1253509)) (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 1117019159478976588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 229381) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715618958) (lf 8486511175887282241582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384979) (lf 1022413881831981068) (lf 14564384979) (lf 14564384979)) (node (lf 8121131061) (lf 7010429358823966933006) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404224881745549475850) (lf 15436128358) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 66524279136309) (lf 1008923970718318646) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794263) (lf 1022421579353014298) (lf 1794263) (lf 1794263)) (node (lf 14093884496544902529086) (lf 7010555462912068419604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 102258474139676) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 131955220676686) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243881) (lf 1022421581366280248) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 1153035864151556122) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 7969822190140798730272) (lf 1138821)) (node (lf 8412526040113757855876) (lf 16107044892) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 126458870415456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 140752723607612) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3424615) (lf 1153029268558086192) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 1008900880974053420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 9150611998930776129622) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 6493974566855176880140) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 95666571755566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 1130507969604599822) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 7305658328797149446158) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378253) (lf 123154362794060) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345441489) (lf 1044959918857977888) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564758855909600) (lf 6789122477532624715798) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 303109) (lf 3506491) (lf 8560181050895361425440) (lf 303109)) (node (lf 1035923583015338118) (lf 1080977167783411740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 139654083887216) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 1022435875957178438) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3506545) (lf 1153040264211398712) (lf 1171471)) (node (lf 130304812884109) (lf 102266258800686) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 8855464099248444571744) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 7674593209172499939340) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642899) (lf 8926101558) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 9371972909123995729972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843141784) (lf 1022425976996937748) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956054201) (lf 1153040261392826382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12819112079) (lf 1117012563281772634) (lf 12819112079) (lf 12819112079)) (node (lf 68723570860077) (lf 8265069188806141919290) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 1022413883576811558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 1153025968278323222) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204807) (lf 3490125) (lf 1153022670682914852) (lf 204807)) (node (lf 11879653541) (lf 1144037459110920220) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1117012562409111628) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 6124958620587021942796) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 3416479) (lf 8560181070686570725444) (lf 3288473615)) (node (lf 97318524510375) (lf 1135002771931103278) (lf 97318524510375) (lf 97318524510375)) (node (lf 14497235140) (lf 9372026979807314968678) (lf 14497235140) (lf 14497235140)) (node (lf 2023651) (lf 1153024868095590412) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 14630469637) (lf 14563877015) (lf 14563877015)) (node (lf 846777897163456660) (lf 16107044918) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6510190621) (lf 1022431474689376278) (lf 6510190621) (lf 6510190621)) (node (lf 2072701) (lf 7010483405318030360596) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836503805968) (lf 94563100622876) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 34638576148527) (lf 15033172044) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 1022421580829409328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 7674638252865355120666) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3293529) (lf 7969930279830390702118) (lf 1384593)) (node (lf 11745452195) (lf 1008900880973873196) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551622) (lf 9298140911126400680014) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 5100503047) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 9372062977818008420398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384919) (lf 1022424876948422668) (lf 14564384919) (lf 14564384919)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 16107044871) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 1135026961187029046) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1761487) (lf 1022435873004388378) (lf 1761487) (lf 1761487)) (node (lf 17249067199) (lf 7674674278363839266836) (lf 17249067199) (lf 17249067199))) (node (node (lf 55528894275619) (lf 117653515976732) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 936849884207251512) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 6936714450018637217824) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 7969840204539308245024) (lf 1138823)) (node (lf 56628540203047) (lf 113254932774940) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 139653010145376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 1022431477373730878) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3228009) (lf 1153035865627951152) (lf 1155085)) (node (lf 103915460059301) (lf 8855419034664868462636) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461298454544) (lf 8855446081551400173658) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 7231844329804901122060) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1035923580867362862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 981883680853688372) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 1022435872199081998) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164312) (lf 7674638246268285353998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830101) (lf 131950321729612) (lf 2214830101) (lf 2214830101)) (node (lf 103916399648923) (lf 126456320278586) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214162190496) (lf 1022413883442593828) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3547567) (lf 1153040262600785952) (lf 1351813)) (node (lf 3825541159) (lf 1008923970718318620) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1008919572671742028) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 972891875365814352) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723237347941498886) (lf 3424627) (lf 1153025970828460092) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 11677564974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 9298194964217533874272) (lf 1761491) (lf 1761491)) (node (lf 9445818464106941382832) (lf 7231916387398939181068) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214797335) (lf 123154362794038) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740181) (lf 9371981916323250487348) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 1044959918052671508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153058410315055288) (lf 7674521155976508391444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819062935) (lf 1035951068523839584) (lf 12819062935) (lf 12819062935)) (node (lf 68723570810909) (lf 8855419042361449857082) (lf 68723570810909) (lf 68723570810909)) (node (lf 1062977070778040516) (lf 1022421580158320678) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162383) (lf 1153049058022850582) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3178833) (lf 8560226089090658467876) (lf 335889)) (node (lf 15637815465) (lf 1135032458745249820) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1080987063388209228) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7674485122781442850828) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 3383707) (lf 1153035867104346182) (lf 5435957261)) (node (lf 131403519221927) (lf 8486430111093989425198) (lf 131403519221927) (lf 131403519221927)) (node (lf 14497120404) (lf 124805710831654) (lf 14497120404) (lf 14497120404)) (node (lf 2056403) (lf 8560172032700990390284) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 15033475168) (lf 12416458905) (lf 12416458905)) (node (lf 34638307680279) (lf 119852807847990) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114603739) (lf 140752723296278) (lf 17114603739) (lf 17114603739)) (node (lf 1153060609606910140) (lf 1153009475469443092) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1297089471455625232) (lf 95662612267036) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432179320012849198) (lf 16643981388) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9076870067985174806694) (lf 1022431476434206768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 7674674281662374150170) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646761) (lf 3473755) (lf 6936804530807277813808) (lf 1646761)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 14027448519) (lf 9371954909019137376334) (lf 14027448519) (lf 14027448519)) (node (lf 7449927727) (lf 7010438364923710062604) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 123154362794012) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 1008905279020384308) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134423) (lf 1044959917515800588) (lf 14430134423) (lf 14430134423)) (node (lf 8121147447) (lf 6125012664882062114830) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 16912449541) (lf 14698373275) (lf 14698373275)) (node (lf 101716906541208) (lf 1080987063388209206) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843297) (lf 1022407286104293408) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 8560136008302017871892) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414891845003001860) (lf 131948911968284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 131955757547606) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751488355205487591464) (lf 1044959920468590648) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260711) (lf 7674593220167616217120) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3522861) (lf 7674638256163890004000) (lf 155655)) (node (lf 99517413531813) (lf 622620) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543875) (lf 125358956118106) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803303) (lf 1022424880169648188) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812062219) (lf 3514795) (lf 7674692308155511570480) (lf 1812062219)) (node (lf 33538393350181) (lf 123156845821996) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893165199) (lf 8855419057754612645974) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 6936669403027247153164) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 11543085061) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8264979113515059462196) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 1022405085873045518) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6789122473134578204686) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 17046683655) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 1135032458745249846) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585320401054597152) (lf 1022418281220735008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304224751841) (lf 1153035863748902932) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1597579) (lf 3227961) (lf 7969849211738563002400) (lf 1597579)) (node (lf 96218610196643) (lf 131948912148508) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646665) (lf 139653278580836) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355))) (node (node (lf 81000834017453136398098436) (lf 3457387) (lf 1153024871048380472) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 9298185953719744233562) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 1153009474932572172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (node (lf 837768498751226002) (lf 9150548929844295155764) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043033) (lf 1022405086275698708) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956299993) (lf 7674692289463813898254) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1946329101) (lf 963883579015348302) (lf 1946329101) (lf 1946329101)) (node (lf 9224218816401005428890) (lf 927843783054819386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1022425978070679588) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 7674674279463350894614) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3342661) (lf 7010555471708161441828) (lf 319495)) (node (lf 3825606697) (lf 1035947767908483100) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1008923970718318668) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1044959922616074328) (lf 2056395) (lf 2056395))) (node (node (lf 11745222795) (lf 3424633) (lf 1153030369009254462) (lf 11745222795)) (node (lf 34637904994343) (lf 131953073193006) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 7010591487311040937996) (lf 1007735) (lf 1007735))) (node (node (lf 5972893717) (lf 12483354682) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 622646) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510305357) (lf 1022408384944848918) (lf 6510305357) (lf 6510305357)) (node (lf 1040507) (lf 7674539170375017906196) (lf 1040507) (lf 1040507))) (node (node (lf 12819030159) (lf 1144039658604183652) (lf 12819030159) (lf 12819030159)) (node (lf 139100905971885) (lf 9371954898024021098554) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 1130517866820010022) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 7969714100451206758426) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3408215) (lf 7674674288259443916838) (lf 1384583)) (node (lf 3959808043) (lf 1135039055815114780) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 1117018059967332428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 6493920523659648335884) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 3539327) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 9298140893534214635566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788998) (lf 1022405085738827788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126035161941164210) (lf 5903624714399380570126) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 32437539397643) (lf 15301640199) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515577) (lf 1008919572671742006) (lf 1515577) (lf 1515577)) (node (lf 1843407) (lf 1022413882771505178) (lf 1843407) (lf 1843407)) (node (lf 14093884496544902529086) (lf 7010510426915794632724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 981883680853491740) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 123159127523406) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498665) (lf 140754334122032) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 7674701303260138422298) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 6936804522011184791584) (lf 548875)) (node (lf 8412490009117514285188) (lf 15033171996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 138553095848026) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 1130517868296405052) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3457381) (lf 8560145030894435418160) (lf 13624254603)) (node (lf 59927477723173) (lf 138550008840236) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434573) (lf 9298167937122211463254) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1080958476085460999) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 123157382692916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769431) (lf 1022418280012775438) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 8560009904213916385294) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 119855693643852) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 1144052852273938486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821457) (lf 1022425977802244128) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124410608) (lf 7674539171474529533974) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7674728328156437577760) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1008919572671741980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 139653412798566) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 140752723673156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 774698310208405636) (lf 3441009) (lf 7674728341350577111096) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1116988373153005614) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670224) (lf 9372063002007264231514) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314353) (lf 7674584201973245181964) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 9298167918430513791028) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 1022420479438716948) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 1153030365788028942) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319067) (lf 1135024762902249558) (lf 1319067) (lf 1319067)) (node (lf 33539064504349) (lf 1135009369000869946) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 1153024868766679062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3293511) (lf 1153018272636338212) (lf 1368199)) (node (lf 11879653543) (lf 1035951066443415580) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1026940568519524428) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 3219847) (lf 1153040264614051902) (lf 1187857)) (node (lf 34637770711055) (lf 927837185985052718) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 9298276031209849946212) (lf 14564352149) (lf 14564352149)) (node (lf 679987) (lf 7010609501709550452748) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 622597) (lf 10268893333) (lf 10268893333)) (node (lf 846777897163571348) (lf 15033172022) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107537437) (lf 1130507970141470742) (lf 6107537437) (lf 6107537437)) (node (lf 2089211) (lf 6493974571253223391252) (lf 2089211) (lf 2089211))) (node (node (lf 855771900466610318) (lf 1144052852877934716) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 138551150198956) (lf 13825065036) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288167) (lf 140754334040102) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 6789194537325686030362) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3211609) (lf 7674701309857208188966) (lf 1384581)) (node (lf 11611234467) (lf 8264925065921484406828) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1144052852273938508) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 7231790286609372577804) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 1089564) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 8855446057362144362542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 1022418279878557708) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7674512145478718750734) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404368996933625331722) (lf 15436144742) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66524279136297) (lf 1117010363385823286) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114554575) (lf 1022424877887946778) (lf 17114554575) (lf 17114554575)) (node (lf 17249067255) (lf 7674638249566820237332) (lf 17249067255) (lf 17249067255))) (node (node (lf 12013854883) (lf 442396) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 136353267253326) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1130507972423172152) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 1153049058291286042) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8560118000500578123808) (lf 1204357)) (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 140754334220348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3457383) (lf 1153030368069730352) (lf 11476885643)) (node (lf 97318390292645) (lf 1135001672419475500) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9372062999808240975958) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 6789122472035066576908) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 11678031918) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495359512) (lf 1022424877082640398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1144050661371723990) (lf 1153012773601722382) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4093878299) (lf 125353251864652) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559987) (lf 119859250413626) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622460577) (lf 140752723378208) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157563659344281824) (lf 7674566193072293806102) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 565253) (lf 3522875) (lf 8560226086891635212320) (lf 565253)) (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 139654620758136) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 1044959921408114758) (lf 1941707) (lf 1941707))) (node (node (lf 43433863553039) (lf 3539313) (lf 1153049060304551992) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 8264979110216524578862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 9298185957018279116896) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 6789194529629104635916) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 963853893275631750) (lf 113258757996598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 8855473082258443518004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 1022431474555158548) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 1153049057485979662) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319055) (lf 1135026961925505114) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 8855364999165921312826) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598382910851810972958756) (lf 1022418281623388198) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335879) (lf 3440975) (lf 7674692301558441803812) (lf 335879)) (node (lf 12416524453) (lf 1035953265466703900) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1135026961187029068) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 6493893502061884063756) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 3441021) (lf 8560226106682844512324) (lf 5435957263)) (node (lf 97318524510351) (lf 1144009971320061998) (lf 97318524510351) (lf 97318524510351)) (node (lf 14497235092) (lf 9298276032309361573990) (lf 14497235092) (lf 14497235092)) (node (lf 2023635) (lf 7674701295563557027852) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 14630821978) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930791) (lf 16643981366) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402653) (lf 1130517865746268182) (lf 8389402653) (lf 8389402653)) (node (lf 14020088513050675347516) (lf 7305631310497920057364) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10625756950164750401552) (lf 1008900880973791260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 15301640268) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 1130507971886301232) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 1153018271965249562) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3342681) (lf 8560226090190170095654) (lf 1646737)) (node (lf 12550791339) (lf 1144008871808253996) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551566) (lf 8412724217184495861838) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210991) (lf 1153002877862707212) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 9060319260) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 9372080992216517935150) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 6936651389728249266190) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111123) (lf 16107233392) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 1144034160575987766) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2089175) (lf 1044959918455324698) (lf 2089175) (lf 2089175)) (node (lf 17114783935) (lf 1153022669609173012) (lf 17114783935) (lf 17114783935))) (node (node (lf 55528894341157) (lf 119852807667740) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 123159664394326) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 1022431476971077688) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 7674584212968361459744) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8560136014899087638560) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 119852807847964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1022435875420307518) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3260777) (lf 1153040263674527792) (lf 42334217805837)) (node (lf 95119232770189) (lf 9298140892434703007788) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461164236816) (lf 9298167939321234718810) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 7305631306099873546252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836931263069331460) (lf 1080959575597105157) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12148170915) (lf 1008905279020564532) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466164280) (lf 8560081961807954444302) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477261) (lf 136348368306252) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399583387) (lf 131953878499386) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859683) (lf 1022418281489170468) (lf 1859683) (lf 1859683)) (node (lf 3326211) (lf 7674593214670058078230) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3195205) (lf 1153049058693939232) (lf 1613957)) (node (lf 7046766631) (lf 1035945568885194780) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1026933971449659468) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091))) (node (node (lf 9961593105863934074886) (lf 3539315) (lf 1153030368875036732) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 113261375242286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 9371981940512506298464) (lf 1794259) (lf 1794259)) (node (lf 9445818463007429755056) (lf 7674638245168773726220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3825410071) (lf 126452897726518) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995749) (lf 9150666023434607001652) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569931) (lf 140754333892628) (lf 14698569931) (lf 14698569931)) (node (lf 1121531562716496056) (lf 5903651739295679725588) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269911) (lf 1035951068658057312) (lf 1269911) (lf 1269911)) (node (lf 68723570745373) (lf 9298140900131284402234) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062977070778040484) (lf 1130507971215212582) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211535) (lf 6493974574551758274586) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3211601) (lf 6789194543922755797030) (lf 598033)) (node (lf 15637881001) (lf 1080990361923141660) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 1135030259721961548) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 5534689831825006821388) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 3408255) (lf 1153040265822011472) (lf 3288604689)) (node (lf 105015240155279) (lf 8855364992568851546158) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022395190134030348) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1153029266142167052) (lf 2056371) (lf 2056371))) (node (node (lf 14563942553) (lf 15033171975) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 123151745384502) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843419) (lf 140754333909014) (lf 1843419) (lf 1843419)) (node (lf 140754468946108) (lf 6493992585651732906004) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10625756950164750401552) (lf 981880382318559260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325103) (lf 16912449612) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 1153022670011826202) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454317793767374980) (lf 3490139) (lf 7674674293757002055728) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 11543347244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 9371981930616901648462) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 7674521151578461880332) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 126452897726492) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 1026919677798301748) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 140752723214348) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 6493947546356924235790) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858458792) (lf 1135030259721961526) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510288977) (lf 1022408385615937568) (lf 6510288977) (lf 6510288977)) (node (lf 141304359002353) (lf 1153024868632461332) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88255274414894044227608580) (lf 136347495350300) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953832472922519257092) (lf 136353804124246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205353373736) (lf 140752723574840) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309863) (lf 7969741125347505913888) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c35b86b50b7a1cec2df825b01ee00fc03f913700a217644c0894712de36ec1da83b11216082c4934dbb9c2636ec2e38e0a989f1b4c31e860f0d6a112c39c4bc983fe385c5e4875317352f2661283b714211fbe0ff86df0da61d4c4d4860b1c2e1fbc39e8e0102b60d3c69f832d16211fbe3058c250c161fba4d4c6d30e72058439d47efa2320ec45cd41ff8da607fc39e91db0fde057c6cc47efa3b61b4c0ff873b0c1e184439e91cd1792366462786470c7a1aec72287ef01e601fc895804b1c76122469184711351476e36981ff0e761cf48e68bc923da47848f286d30e7a1d4429591daa3cb160c72251e18c1e1844627c7510a56313c2a491e123c9313e64d8553189d47b636981ff0a5e1cf28f5c7510e9e15ea8f4c30307cd479e290857aa3cb26e44dd807ea3c708743a7875307ce08cc6df51e18ea2129c8edcc590a9a326a0ffc1ff0e6e476a8efd14709ad477628d87ad80c21eb443951db8dba1d4c26b8347079947663d588c110c1475e183807e8fdf391401f80391c623404233899683ff1b4c31e86970e321adc35a873904b603dc22581611c9e475414082a9054634046d98031048a475c2ff889b119e1fbc0ff832906f9475e21784351c7638c4028803f00fd47563a983cea3a7192431e913700fe474602582ee93931f043f8c8c10fe1271e4e389c900fd473636d863d0ea6182c8e686b70b7e0a8c1e551cf81d601fa669c8e3238246ba653c16100fd2f263a88ca70ea62f2452e81691af60714712875317921d3c66983d7170d473636d86d30c161cec1a285bea3970c048e4c68b05d547161c891c50a79471e1fb83ef09a9471641b883d110145de3a787110d1a1dea442c74b07ae22123adc7510eb5228e3a6875a90d32324434462f8c5e1a6c8bb88a290b7221c42d48a58ce61c0445251c3907a20da8e0c8b3112d457e3a583d722bd236e18a86e68ecf236c41686cb8e8e1d9c365838ca37f443446851bd85e20b9a8ddc0f7096646e603e8312a36f104471c51638b46458a8dac28d1d7546ce37f86790ec946c632186e10a8946be20885c8a30f112403f50e78ea643941d390e706460c948c351ad8cce1e523efc8cd0fbd46ae3f491a98f5a0182872c7530c9609ec13e90e4904f2304413487590ea20ae441882aa34f12dc27447a58f4a20028d2c6730ec9234e34586ba914f229c31747a18f42234a8d1c48f0d3d46863d288d10ead467e13b864ca33b1b9426b476b8e8e1daa880c7532201221638187688f471e8c442515780c2455c1bb519b8ce61c0c3b2430f8982130c017430b861e01d418551998d021d1c38183db0ecd116622d8459005d465e3a386ff0cf21d9a2e6c5a30b9946563bf877aa327094c12685bea323169c2d5822e914b22943b2518f8f4a228c317518d8c5e234446e88a2a3171694875911704a616fa43fc7a310fd462646a8878a30f117c22e802e895f12bc43c5185878a19bc15c51838bc2172a8c0d16711c145fe2d485ab005d45f6380876490a722cc429517b91a623544565179a1d222aa8bbc8dd115545d633991738e8e1d9a8b8c5a50cd616fa8b7c1ef046945b6065827707be0baa8b5c27705d545a68ae88daa2cf232444a516584ce0b421c0c3810c5d458e20885cca2c3225c459886aa2bf0c6c1c648998c4218b434f82c508ed1d963a387649093212444c515d91ba2342406c8b31019456e116869104614566027822d0d22445a1bac37500c2455e41487ad91521eb28aac3ef083d454e01e824d03ce08428a8c0f303c102ae01c82a90155453e3e58173919e1f920b8c173001605c28a6c0d903a9042608481070dcd452e18e83a089db13b427986e6a2934524800824b201545261238249202d451e01d815900fd174e2d385d30c9945160f3820ea28716942d4840aa277093c12682b8a06344ec8188431206d40b6816842b085240ba816d033086240b28a0cd8f0856364289fd13f206a10a4818513f885e10d4816513d890a0fd420e513b887210d48175139801e00041ff40af80720acc0574501809e140289bc04f04a201fa89ac105024944ce1238372a263150c326512f820a05640924501846200b421044fb8a0213ec373512d887e11f4258512b80a2110c03f5129a07e1a6481c512785520c4a892c5a70e9e1c443735123855e4472890c34506f9447e08283490249447601c80aaa237233c3f75117849a445a88cc37b0c162c4288bc04f03ce08c288ac2d9009e093c1194849919a2122889c0ef01594446226807ea21f05dc0bd802ea21b2374416510b8e8e0c6c3818395221343fc3b344af8f42237a254c4a900ee12ba85cd0b91d9e119c85d42958cc60a52883c74707b21a04133876b21fe0e4287bc5a10de6197487b5105863a0d4a881c5a50b7944061d286390ec143ee3eb88c10f8143d6378866107761d5a417c74721f61e9446890f5105e1e8446f87690ed61b0430f8756a1eb0e3c36290f4a1ff237c87ec8d5105d43ee3a3882d11b60e3c3658768852b027c14a50f986320e3287bc1f70b7143d61c886210ead43ce224861aa1e31d1c34082630ece229631788df07032354452437f870201e41bf50ef8dd2197c3ab50ed86360e4a875c323046143a646e88daa1cf151437283a6a1cb151426484cb005d438e229841108e9185603980790625184e309807d0c29) (ReplayFast.packedGroup 6 0x206e44788b310352e3e01c803d060209b415d4803911a23244014af78c821aea4e7c80d106522f646484b5117926a611c8dca927b2e3c030489585ae0b7c1d448718d0e1dea3f5c64105751ef634285d88f5700ec01f84da8dbb2254464885683ff07fc01d803f0dba136a3a1c8b3111d191e29584d88b7b010c46687bd017514ce46087ab00c1146643181d710761faa24ec49d0607476403041ff8a321b4c62785bd0c2218f43a186bb03fe0c0c323893f0d2e3664299873710e22bda49dc88d1192235a438ce010292391407080ef01d234046918083008602ec3de88cd0fc647940ee45339c8a1b4c49f8d9901c21c6472584370296161424e8861118221c428d45198da6313c2de86110c7a1d0c35d81ff0606191c49f86070d2e1c642378e451b320384299873d1c9610dc0a585850a32108c49e8e3b01d2012403f914702a634fc49d8d5e8a333914725843708de1b7436984df0a3221c44608861093e26a449e850901d2054c03f49a9883e45540138e3108ce444c68045338a66149c03f80e909e224f2299c46f0ea21d3c211893d01d201fc299857a934f0b64117493f956224dc39e493b81fa138c28c812d10db21b43e9c8cd0fa524e6299807e926f05744d446478c7a181c2ef85a10c8e012c0288489126e1cdc49c893d127522ee46a88bb0da124f67228e3b08e2348a49dc6dd009a01443698509134e392c2718e3a927301346af49378c8e012c31e8051091201343a8874f0da61cf449b8d5f12720d6c7004939809e373a49bc50b128624ec49f89370cf224f42928939096e10445e4493d8a9224f248dc47109c6269a3a1c5bd0c22313c3588743139e246c369873d0dba477a6fccdf914f20ec45384df9876a0eec5824dc780c21eac460881305f136ee0eb8947928e1f5a48dce4b1bce1b7436986490c7a0134025804f00a2357c6918dcf05d238ec28482c909c6246a6d9ccdb023636ae43787cb919e1f2a4e7cc4f0b7a1d0c303871900c6033c07880f50946273a69cc54d18c1336e219851a939f36644e78d00971f1fbc3d449cf9c96052c36e8581034213548aa8e3b085a146c4a0c87111821f163f381de8e871ac430386110d2e1cdc3a18063019e03c425380eb094647ac3e284f11c751f160248e011bce3404691824701061f1416182c90466373a3e2c2f901721db640a88830f891d0e39b86b10c2214bc03f863d0096192402782e9009a38046f38d5f1a46373c1ad82c912290f2e07e812c860716f430386110bbe07fc627874f0e861b4c324863d06061aec1e5873d19b61db44a089cf15ef14bc03f49cf8da61cf43a8874f0946479a3dac827102505ce0b987b4928314cc490c4a700fd1db62d0804b009e273c4e582e90cf21bfc4908941043a1db42e543cb99b60f2a493c927171e2bda66dc74f0ea6207e44b8c388b93232440f43cb8b7a1cdc18186070c2207fc6278d3919b601940ac83cb0b9208c401685ad0dba102c26c4d398c7a0c0c35d84a301d6129c03185bd0e6e181c3088c4f1c4a192431e83cb05d208c4016841f0ea21d3c36e86d3039614242bd4cdb930201fa669c6f31933232445ec8bd0da1205e46a8816935f230443849ab8fc6253646687bc928f23043f345c98c9218f417481cd05cd0f2e3a78753128d0c0e2de86070c22177c0ff8c4f0e9e1b4c3a986b107961cf464c830300e6054c44b85c90602251e1f38e248b931d4c44b83090b9230b244bc94d1745172671282df0b421d0c36e86d30c8e18f42e48947112e30022e4c6ff0cf21724284476da3021db24a3c6ff0cf212242e4c40d0eda46042e448978dfe19e43b688e31166225c8d78bf08607184430386d30e7a326435885df0b421d0c36e86470c7a251c18191d300fe44ac1e982df009a272c28484890cf21bfc4d589ae928f18443038c990ea62e8c4c08947185a2d641ec91e299331d3c61c43cb8b7a1ac430386110bbe07fc2d08c4f0ea21d3c323863d0a160f2c65889cf19b614ac290852f193215ec03f84b701d20c0c2448af7081a19f45e44b8f87aa2e3a5e4c70509ce45842e443cb8a560f2a4d5c76d19a626aa42fc85f0fdf233c3da43cb8b7a1ac430385df03fe16843a186470c7a1d4c3f78ba307962534712494780fe0c0c56543cb989e07fc2d685bd0d6218441e586070ea21d3c323863d05b208bc01685210af610840e684888797184439b86b10c0e1d443a786df0ea61c644a68e251b7615ec4a384870396108401683ef179204e40ad83e70602083c1a883cb1a7238046e78db31c62357c691823d008e00d4218835b01ae0dd26abc35b06e934e636f834f1c1e37e46ab8dc71b5634e4198835b160536ee2938bc9a3d201fa558c15f135303cc03f494d87ae2d624a3c6470c7a12240e680cb1c4a249e1eb83d915611fbe0258051129a272c24486790dfe25044d583d70eda238c4598897235e14844d745bd83fe313c36d86d30c7a1adc35a873b1352096c07b85bd124e01fc89b80510bb21fbc4e545bd8b7a249e01e803f1c9e36cc2d78e308b7b03dc369873b135216f23f7ce4f1b9e171c71d45bd8c7a1b6c36991370bb2096c03f874f0e861d4c4c4894712de19e437f85bd0602474c48583d304ca0ed4499910922bd16f63a789890ea6251c48c83d907ce24cc10e8dbe83ff313c36d86d30c7a1d4c0ff87ef1792)) (q (ReplayFast.packedGroup 6 0x2eb2934c44f0c39499e0fb86f30b69499618b8c98a4c718b41ca52618762230292fc6210725497613682eaa4b709b4326525983ee0cca92bc39d0dcd495622c864ca4a7204c4138376a4a3197c62e524f811200ba926c70d0bb9492e10585bea493460471d52478b461c1c64c5245863a0e8a921c27d074946ae8d581d4a483192c15e523f86360e3a91ec251046548ee2ef85bea47312f426b523782ba0e1291ac073096548ce18e834ea4630ac4326522f841619b42e1522d86320e4a915c4db02be111c29a522984e20e82913c31d0dcd4896138914aa44709ec910c27d061d487e10082b8a43b177c20685d6a43712fc26a5219a2d21d5a90bc6910bad48560f5820ca4270fbc20e52118eae46fc1c7520f8d1a1c44220844f0bad483634687110bba175c905c2530c39482625e84d4818b09e406282eaa40f102c26a520584a608b2901c15906f948060f7822ca3ff04248fec33d024947ee1ff883b00c147e613b82eea3ef0d9c1a651f58cd6440a8f9c73b089e1cf28f8c25f0c2d476637585e30e3d471612d837ca35f0bac17682750461465640a87a8a3170564092518382120492893c81505f1447e105834ca2171f4c3cf48c9891a2322884c66b114543b62788534a1c7097430b4e0b8f52205417d4bc984ba186a42bc85710d2139a4d3c3ef084124de3a591c4914b1d1c45248998d06226246ec5a523b123562d18bc8919f1c148d748cd87ae442a464c67b21c5231e3a89108912b1d4c44a48c18e96382a1e5c045079522fe02789a69173096c49b45278e1e149a459c04f231522c63a791949153056488f48a784ae448244fc0ef224d0e463a583908b6716842d94119806604620fdc03503f507f601a81fc83f300d40fc4401806e10021ffc03707fd100e01b8402814b00c405240a180620282051c0310145029e01880a6825f0114097412d808a04b2098c045026104ae022812a823b00cc08e40b9808602e205ec043017902ee02180ba8183010c06040bf808602fa110c0470441088e0238222843f011c10f411f8066047a202c037080908960238224823700cc08d489d8e9643b220ac0490829105e02484168827012420947698e8e1da22e5c5a30b95222e46a888a8f5f23743d7486591ba21923cdc8a90f35210e45488428ffb22a43fe47f391521fca3dcc8a90f71221e454889e8f8722a43e1484d91522132425c8c11139210646088408ff723043fd47d791821f5a3e6c8c10f9920f6460884a903b20f440e4807907a201a42ac88710a9228645988a6911b22cc45848839192231a40cc8c91031211e464888c907720ec4234877907621da431c83b10c5214641d8850907f220c4504839910620e240ac88310291ffe44187fe8feb220c3fa4799919e1e623fbc8cf107d1f8646787e08f6323343fb46d1917e1b423d7c8b90da101863d880608f531ebc03047a78f5201823cfc7a700c1004e3cf80128f371e6c009479d8f3a004a3ccc799002520de41b883d11ce45ca877c6710b46460a43cc8d510f214f21c6c74b07190e563a58394871f1d2c1c743938e960e4a3a4c74521dd14f63a4853c8b6b16842da45b78b4216da2dcc5a10b71474e33491d29c8b1d3c72248718e9e21c23dec5a70f7907fe3a681fea39709b48e5516f809e45ba8acc24d22b1456e027915a815703bc05551938b4a464a8aac05122a946161389184a2db1a548b651ef8cfe45f28a5c753229544f6028913ca28b09348a2512f807644ba89ac03b226902be07880aea3db022c891422d809e08b2117c04f045d08c60278230846b013c11a442180a21082212c0510849107e028841e883b014420e442380a2108a3bdc74f0ef508ce0278232841f00f410750eb809e43aa1d4c753075115163a885448ebf1d343af40b1807202c2056c039015907c62d581f087f316a41fc412580760492066c04b019917762d385dc826f013409b40b3807202ca2dfc5a50b7d17062d285c08bb7169c2ed45d98b4e17622ebc5a70bad083601e820c842b00f410a4211807a0842109c03d0425102e01f840a87431d4c1d043a38ea60e8a1d2c75307490e9e3a983a6a1eb1d1487a45c38b4a170a3b0c74d0ec11d763a6875c971f19a45c751b18ea246c28c8c04f2321450e01f9142a3d70a2c1438eb0a3d3025432651e7884216a41fb86e6a3cb1b9c08a91e2898f191413e827b0dce131626284c7005d478e32291e29b67051c01b8db2a3c7190c04d917ea3c31b5439c51df8096013c17451db8cba07dc14851d98b56191410882baa3a70c1c25151cd9fae061c76151a19eee06147ef51618e1e148439e45318a62167249cc15f03c114c62988938a2bb05540a9873c8a4f149c28451198db2444e39c873b02c20df2884c4bf0dcd408e74d81a71ea93c268118f0908e24092882c1af0b3943e6296873889471a2425186ba989f20dc41e8c4e9abf1d146af4e4fa1d2222271dc5a30cfa1c1c10e85ca8ecf1d143b3482d807600fc71d47a58f4a20b2725c6ef0cb21d5e3a287569c03169c7004e458e1621c2402c8b3100938ee29584dc9c6306346b04e13807600f48824e0f92fe373e6e788ee9c17099c87c4e018c0e1c343de44a18d12128435d47678eae45743b34859916621626e7c55912a1357e8d0882c9a7f0c9c3734d018e96099c1ea838c989f239c8cb488f8666) (ReplayFast.packedGroup 6 0x16942d3807b00f2185a495c07501e603b446e48e980ea0782443cc1d183219bc3be88a28a2f2364468888d221a497c34d4507889a1ac420cc0f709610e0e33986f722e5001e02280071df501663d6851480af18c431c82ea800f348c6908049008e3cbc78b84190ba2175400387390e7613dc99440079a42348c0238f1700923cbc20c85d5021a001c4378f34800f23a42d68007008e3c5c1c18f231a42348c0248f2f0832175408685d11e6e171402c80570e3617ec44388730a0e145c09b48e9800e011c78b83831e46348469180491e5e10642ea810d0ba23cdc8a98f1311d23cd438d892b271a0cbc0928ef09e2307bc19348e9808e3c5c6908d2300923cbc20c85d5021a21ba280d153271613fe33691028833011c78b80491e5e348c6908419046200a40f784ff0a0204da437c15525a110660238f17222e3c4c0248f2f00fa01e420c8f3509ee108401581368833011c78b82511e46094c79b8079000e142c38d874112560cbc778805582060492003c0491e5e140c0238f1700923cbc003841902a605542808f231e6a174438d8f36800f0ca400380550832048c28b8ef110de1f2c08e44198832011c78b80491e5e348c69088e88a2f015402c815102aa3c4479a92cb0a35141e0248f2f00aa016426f84f70a2e3cd220cc41900923cbc220843d00f6136425e84c3026d106603d80491e5e348c690810308323c8c19e850688330124797844100fa01ec03b841891d304dc015810d0baa108220cc0471e2e01247978d231a421064118802903de141e27f813688333cd40238f1700923cbc0268d231a4217442ea93911e6e043438d813711d2106403f44ff89fe141c37353998fce0772280c07b00f214029cbc25104614e560819393829e04da9c8c5d10baa1ce2965c0491e5e15f42c28f33087e11f49658503005604dc9c7c07309554e360a781531de20cbc791538b83ce08329c4c0ef223948162ee92050bad2b3e24b8491159d4e1e0ad9134a67b1bac99e53858e521b9a355c6ab0d4e19329c1c0f312714e0625b853ca6ff1c0c8b9537d838a0e9a9bdc5a70e2a4dd29bcc66726ef0f0c3ae5375897a1b9a9b9c87f11ca47ba35fd2190ec91af635f86310d79233e2d188cea6e300a4116536f8a661f129b6c45308e94dae2f7871ca6d3022c1d253678efe1d729b2c0db05ea02843f78810a6c70c840848352a6c345cc313838ca6bf220c457535da52245ca9adc85511214d6626a84dd0dae130c8c5873ca6af1b5c260873926ab1124205535389aa137436b83470e794d46301873ea69f10448f788e310b211d29a6c6730caa125c34d534b84ca0e329a4c5df05e21a72990c6730dee17bc9999172a4431b949909221074d4d1e22e840aa3ef238c4708743110616d438f81f323ed4cee99d88e2a68b05f48735343841619b415c48ad911622b2956d2ad11c14d062f785b5116e1c7a99fc4bd0a694cf62f785b2916f222c4624807900e22da99dc88d0d394ce61db89daa66f1bc41d88756a66b45e43b2524b8cda492a999d1790d35182630492010bb94cc63088e0f00fd4cbe39586e6a65b0b3c10f532b81a60752994c1530e5e043e09b810d821e043437347c790a21f1a993c69105cd4c9698d879ea64703f408e524d8c2e493430e451981c2146424d5321864609ec1d3531f8b8e088298ec66d0b7d0e0e0a9825107054c6e3e9812aa6330364018804501fa1e9c3e5819902354c5e07f8185023525064a08514a5eb1cdc22786190b861cdc97a93158cca1862989c8510fb94c461f583fea61f0ffc41d87baa61b186c985c0790a694c26226844b00fa01ec39c8384a60f03dc259530580e614d2981c0f1096149be03c926ea60304ac008821ea59b021c96692a0a5ff05740f052fd8dae135a97dc15f25ee4be603b81e0a5ef057c29a52f58e6e186a2dec0870b794bce079831100f20782978c0ed12714bbe2178532a5db01f418852eb8c6e192c15c52e98cde1d82973c243006a011409f91a8a5cb14d4971c70d0dcd4b8626686e6a5bf0444045839d03054b7608886e6a5b703f408d52d983d6084296bc34302494b56126822ca5a716ec30e52d189ee04da967c0ff031a046a966c7bf01494b2e23e850308394b2604580aca58f107c30084aca58b020c05d80a30f7f1fbc3df52c38cda193414f85bea583046493e812ca57f020c05e52bd89e21072365d0e9221a1b2a95dc74b0d92228441988e30d951b2636486cd257345cc95bd0ff07194ad607880aca5670954108527b88b249ea958c54d0aa228828c3c03f230d4abe06583e6a55b220c38f52ab861e1362954c6eb0dee1c7c46588c30e8643a42d9861f22e524ee49d85b296f30c6c5bc52a7820204aa952c0d501a6401a951c159068e0e1a950c08701754a7e07080d71e094a7621b8e40a53705641a952999c6a37242e38e46a52b01d494a5297822a00ba94ac07307094a4e03d8384934f10f44d3529191062382947c1e503f14a36152820ea5170ecc4f15289a5120eb41d789d2a51329e41dc8a00a50f0ef44e9528597b612345f6528384e20e92940c0ed016549fe08c927d8f961f5293dc68f0c9949e60f98294a4ef0394059527587860c743ae8639074d49ce12291a8a4e31ee43e7526f80e60c42936c68115dd49ae33783c50eb92ede06e849f10be02925d6cbb7091a))) (q (q (ReplayFast.packedGroup 6 0xfb46ca8079024a03ec0818d5b0292059c0ec836d27474c6c3f1539d9b2a34f40ce89e302ce3cd61b689ee92bf05942d285a724be1e1c3c4861291bb1e244514165878e1b842d285a70cde059438c88dd12be3cd49ec93db1b2a4e7430c844f27454e764af93d90cde0f1c0b288dd1e6a4f6c6ca806f00ea01e412e939d2786257c33783c702ca237479a93d927b636549d88f37161d4f6e38c85a50b4e16ac9d3892b03c201ec03c8157042218649d48b0ea7b323740b285a50b4e4f6c60a4f3591ba169c60a895f0cde0f1c79a81650e324f646ca88dd0b4a4f6e2f18c12a7b316942d3825f0c3201ec1c352cb8b4a16ac96552a98b4a169c65dca4f0bc62932627c1d1137a068467d871b19dd25864b08cb30bde32ea4b0c5e30bd232d24afc95f11ba05942d285a7141e25744b08c13182a178c789495f82ca1c642d285a72552257c6278618a7ab37dc6f8846719dd257e12e825f046e4aa40b287190b4e1694309869711ba0f1c337828111461ab44ad895f161e4f549ebc36d169d4f566fd8df71ba2052c21b93c8a5530f1c9d881650e32169c2d286130bbe23741e286450cde113c30c807500f2097415d88a30efe4f0c95453d3804602b2954c6e10b4a136c1fd8c13161e2e6460e8b4f06da0f5c95453c58b5e363252fc5a714b217a450948dd94be4f14225914311b94f466ad8dcb1bfa0d6c4f748dd8cde297c9e283c702ca1b8426d815b11b94f3e09e812ca79b03341f381ce91bb112c38c853511ba15d425553cb809201146a953c981be382a9e2ca5f278a11149e3c6e109a94f16370914309a94f0e056802302494f064e091b0a77f16046c353b58daa1b842d385a90a1211f420f4a5f878e19bc52f93a71256450649c81e102ae3bee37084d694bf059438c866f1df6297c8a087190b4e169430993bf1c99450631d85a50b4e1ad435d8305089e186252fcefb02ca1c641e3863b0b4a169c337828122824ed49de93bf0d720aa44de8a5f14254efe9df85a50b4e30a42f18c2094bf178c5084a598b4a169c52f85e314b14efe2d285a70bd217bc60f53bd8b0639029ddc5a70b5608c29dac5a50b4e184c357844f0c321a5c03c823704be094c29a93b50b0637da9dac4df0292160c6ee8dc501be0bec27a88131aaa1f5c1ad8130a2831c642d285a7050236449da93af2282363c02493bb0c261abc9d886190d2e360c6be8079046e097c07180350a6a361c27a8d43027e382a9ddd3b51b2a450c9dccd910b4a169c6c6846517ae178c5ec53b78eea1e529dacd910b4a16ac03e844f088e08446ca8d8d1afa16bc2328bd69df74ecc77d8d92a767160c2c08e3ea76316942d5825904212376035807501e203dc46e53af8b4e16a427884209c93392472185851b2d4eb6222840a97430c1412f86b682cb0f1433788a302ca1e143bf8ba1142d4eae1ad8d4297430eac5ab86430dc2169c6158c3717420f5c8cb88df21fa48fc0b181690a8a303277dc57f1b21270601d8efa82cb19bc1e386e102ca059c9d3892b138207840ab84d6a75336bc69e832f1bf94e9e035806d03c14e962d285a72737296c53285e114c1059e2d385a50c2630ac50b897b184630c42f083ec82cb1b843d5866f11461df40b383c5078e05924b7c061107610124acc44501e212ca0b2d39b0dc216942d38165184e286c6178c350bc20fb43988d230a9625646084165a73616942d381651426285450885e10ca219e44b78d950e62364c2bf881092df19e42c1881082cb05944bb854b12de302a9cfc8df266743f41c74165a7361b842d285a702ca2e6c5ce85e107da1cc4691854b172e256626b8887a26a46c2408d333236505969cd83ab050220443988d230c861b842cf85a50b4e152c6278617046e135c89a8545110e2c344ac8c0712aa2d341eb8164989f1b849d149698b4a169c03480670c2d20461f6881112d126461ec8c4f118125a62d289690a96301c4b7c17b236120462f088870b4e25bc0bd8810910f190c37085a70a8a20462a58c0887db36540c5819d1e2635dc69e80652269059e1e283c7075616942d3866f05023064443925f0f0a26445078961182630545cc8c170bc24e6c9cf82a902ce07d67898d9482cf305c5878a0f0dc216942d3873102ce4e8c30b41678b4e30542d28c1312be256c31d86450b3e08dc129816507a60f641738ac482cb178432886790dfe1bcc18c8747232e238c47088df0e86223464c90fd0b6616d434d869d07da23041c781f501c60bd40b381650f3220429cfc645273e3c4c39993a50576096446e539b9e6a4e6a4c8c5a50b4e01c403780390c2e26429d2c6d50dc216942d389bd0e7e438c9d1c44909a94e860ce81a119c14e6e36a892b27354e7e6ca8ce71a4606540d38d61226a349a9cec6450576237403a807904b207846ca539b93820784691873ea733367c2d78df0938324ac49c49bd937a339c0c5819d19ca4e1c67049bd834206540d38d61270e349a4dcca4f0bc229424c8c5a50b4e00fc4de89b9138217844c88cfd08d638b279acf3502ba01ac0f04f1383163c4a9c6c533273146568ca82f4a653058403f825b04ae0aea968c0f1095505ee0bd817722fd4b2e12b8210a4bf19bc4514f379b0e35f41978d269e6b24ac97f4f2f86021ada78bc25f06f93c4e6bb819d034234f467e8efb820a3bc6045917e9a47) (ReplayFast.packedGroup 6 0x11f421144d189a21b9a097c4e3020204baa73c029026d539602281410a65538e881820ea9c308fc2d781e503f5537e07480cd05ae47a2a6ec6950911536e07f81470322046aa6cc24b029a14caa6bc6690d710ffe0a6871b0a35002601b88410a6600241ff54d581de529a000c001000605baa69c32f023d534607a81e0a99f1f940ea54cda41a184aa65c0210815532607a8938a223097488854c78132025c32654c581ea12caa61c31f005d53061f792bca5ab079c96a54bf890652f607584aaa44f1d4c91354bb8d260f943bd54b9863e0c8422c54b7887e107aa40c66711454c16950810129010bb603b930485cb0bb432082e4a96b19ac3b054b3a29652c631c8760a95f237c87e923ea95b1bc435f54ab876a2812a54d17f07de1b9c191802ea94f022c88e54a58dd21afaa51c2730135528613388cc91ab10442f088d4a93f06bc2a2549d82de1f7c3e453fb81fa4fea96dc13b25b52c9e38d832f164d526e20e944508414b7608992dca93311a40d394978106525a474c07911d1525e06880a2a92b0a7c326549383ca087aa48c01f002e056c225807e82e705cc051548f888201faa1bc087286d514e0c3803101c204f4a29548da10a0d6483e548b8d2e12a2a44c7270219521e0c281d6a61f11040af84f10842163497242c188ce4c3ca3942b7856e18e416052ab8046007c00b8029255552162c586baa90704bc9898416a90343ec095547f82be50c2a3ec5c5046151ee2e88230a8f30634a385477841a13fc10853a3a7460752a3ac0ed223951ce06e8467014551c604280a29b7704f46dd812ca8df12fc2a2541b90561f6a9fdc13b28364feaa36c25106f951ae04180d1017551a633286b69c8b1e0c722546788821072a32c7e503bd518e04480e50159518612c912aa8bb1fbc3fb945ca8bf040c09b545d88d606841ff800f01454bbe02492eea8b7005c00f807e802b005400e807ea8b30cec373545788d6028aa2ac07300ea0ce41be5453808a46aaa28c3f108154af6225847d2579513e387870d0841513602483eb23f5512e30a826d24dd512619d8210a88f097c30c4c9b98b2326c2a68cb6a88b1a3c2ec5443868e462a98bc143262d510608984bf030550fe1a3912ea87b0234047864c90eb146c43a8376a87716ec2055439859e02e29c5c24d271550de23880baa86b0b2405c53f580664fd2a19c3eb0b8e1052052c08308ce0292a18c03901da01faa17c44b0b2a12caa16c3e5045950ae1e392e8a853138c09652d388924b4aa13c7a910560dcaa12c7ff044549ce01a8141008a10ec9395423827a04046dd812a9b57051c08d8dab0a295086121835906e5507e11c81e503f9507612f82570b7d506e93e811aa71b037c9c642d781260b5c066541983ae453c08d5417887a121c909511181ee4442a0ac08701714fce9f9819f03123392a09c2b9057e504607780aca81f138c6ad540d9826178460a540b812245fa4dcc9b914993bc69908ef09aaf11c45f34cf39c4233cc6f68dbd1a9a092c01880d90292355aa04c04b00c60bbc188540797320f5c5a754058ce6123c9a74d2d9a52367c6f483311a59500e0698d1aa8031a646c853ff865a051408c53fd82764fee07e812aa7b717a460f4c6d8bc231b29e8d3d11c5a10c472049a9a7b626a46d753f9802207e29fbc331251d4fd68d487cf02354fce6b5818719e14fc66f4819f19dd4fbe01e8039057d4fa632286e30b4a16ac15e82b913824fa2959c5a50b564aca9f6c07b25f14fae07180d51a354fa61a78210a7cf03cc0ab81e0a7cb06dc1774d2f86b63542694d3e51a5e0cac69453e5865a0cbc6d053e381da07829f0c6990e3630c2949c5a70b4a097c949861882cb19bc0b28760a5370dfc94d8384a7b7091411f8d9aa7b300dc01a8da4a7a310e421a8e28a7934f240cd81891a494f2669781851ad54ee606c80e119f14ebe51285e314454e9637084d8a643007403180aca2774e746bb4f378f9e047269dc349259534ae12d8384989f011c0218d0a985702240664b3fa27608c259ccb391bbe08ec6e54b39849208fc6da4b3788824eba0b2c66f02ca228a599c6b123e1257e06c808527b5059e1648d1e82cb059c0b283c712bd2cc603d807d070d297e328932094b304f40a18d5900aa34ea4afc78706fd059e3378167114524ae035892a82cf059c2c9816491bb1784618486d825a21b428a416782ca19bc46e81671b0e05941e3895f1bfd295e2f08c2a92bf16942d387870c2637f44af93a514b225d62f485ef14ad257e0d0819d031633bc69693d11ad1059e0b283c70cde0a044af824b27722cc40a481670e36237452f925f189e0abc154819d1a5234ac69d80350b2a34dc21c869912ea4f220b3c16502ce1e2492f416782ca0f1c33788a30f0e059a598d3b912be05941e385a50b4e365c69387870f124e740d38ce7055e0aa479b8d8316622ce459985e1167d2cc62d285a70e36364c2ca8d910d322cc42f18b36a773257c0b283c727b2365c3c3878902ce1c6c6c9859509a64ee29ecc3c712be059492f87870f124e740c593d902cd4f7e439851aa7b3313c38d93d10b1635d29e8d13500ca27029ceca5f2749257e4af8e4d12be05942be83c70b4e16ac3c38789273a00ec1f689e327b2015411893d080ab053c02a53dd929a02e29edc0a102e705cc0eb53d98076)) (q (ReplayFast.packedGroup 6 0x5282ae7c26305e6198aae6c2710611572e3ba8790ab9353dc90c515f91a2189c886915eab8f18fc17455538bde554a583ca7b21ea2c1a63cc6730cfe31e2ae2c04d0096073aae1d5950ec957061d994feab770f5c18d854502c656ec3b4521d84ca20da0edc4530d36487423a41d983b2016c0ed415382a604daadfc44d095556a613395a8a6ef0f0c8a5863926ed56f63a582652a7f114ca9f55bba1fe0e52adcc253046556de37b91a4895f12bc8be55b58ce645f2ad9d4c703051b361d982650cae1b32ad8d0ff070556be2d386131c99200e32882f324ce200c8ed433783ee499c40d8336ab5b0c6437b92b987b21a0413392b8ab57192c17555a98d06114c8c755a78c820af2ad2c67f0ec9558687e83928b47168cab04cb38bde32ca591cb23163d553e180954e965b192c22e845f27de00ba591cb2d091e2c8a047c0b12a3e023c2a255a3a9d652c435d55a18e261b9aacfc6670efe228aacec33f0dcd566e33f8453257546b63af91ad0ec1566607692feaa4f09b433483012a4d188e0be952089931d1c311424da36213242a2422f849a08baacac6812b29565e41895968c47188c3688c992386565e47093608c4718ac31155958cfe2b628cfc68b233d5436345950cab27093c18455918e9e1a4c8cf558f86322bf20c0c3cd214d05fe0c0817f22fd4bb603b92ec926f05a449b557daafa0ea2ab3c39f0c99132e30086b88993132426595670c9942662c19098ab1b1dd40e7527f81fa04ec93f558ba52a0782ac4d29525fd561e34685d6a4b719bc0b2925aab0b19ac2e15583807e00f42e1558180c600baabfd43d016155f613883d08d9b1b341c9557ba9861b9a1d2c3a9074a0c741e85579887214caabbc5df07f6440aabac27707be0e92ab9c31d2a4155c638685d6aadf1b6439f556d809e01442ee47fd8c960aea10fc21f0ffa1f6242fc85f093555ae4d581d682e7021406c818702e555a607f8118a4ff49fc0954d3f805600b469f556784f209d4017556588be1174a61802f2ac708041a645b38cba16caab0c67b231d557e33a9554aabb0254230555b8116060a403c8070d3d55660708dbaaaaf19442f7869aaaab123c34d5553a67a22b6456869aaaa3518c0e7554f84da54a4a939159057146f634e91bd0b95553634687110bb1552e16c81f0aa9318dc32582beaa8f09d411581f0aa8b00f401c82b698d319543288c688d9b1b3445052658dfa49923dec7150f79198e04f86630525550e03c8073061155067b68fd3031a3aeaa9fc663114154f612d830887e30fc4230553b862e0cd2a9cc271063a0f041d3522587824892a9bc4570a79468e33a91a299af17bc66b4fdd9fba3b240c39012a68319449a05535a87a02b2a98d41301160afa444c7af111152c607780b2a04752c41d34f419e8206748115003aa62400aa8cc3df2a3154ce7df81931d2954c675c81871fa1408e7a081911f7d39b6811819d034239b27a0cf4103163d3aa97c5df03e616fa8dec217237954b607894a6aa47451417382ef04aa548aa95c25d0625332e2f48ccaaa530af4a3182e4aa4f0af4a31925caa4b03dc1895193a32608ba879d1930b7e43cc2e1552381d20c4aa90c27707be0ea2a8fc08b0161547633486ba90430d84168880d1041487e137921eaa37177c1b3871eaa3309dc8a555178cb21bbc2da55158bde4ab41c1533b8ce619441c185ef2675544e13191daaa23196c2d081f704c60ee48c788010529543e345826d060219a41739153057153f6468862729f9543613686690c99542e221841caa131bcc2f79500aa0f00941379412916f197437985ef2a0222dc9335369816202349b45219a43245ca490c4a51241498699b91bf24c14d2e18c83ad269554061b686fd0e3d21d60a68874a663183c99852e58b4e4b9293dc5a724f550660a19418a61f2cdc987544d88525132a04c06728114b8e2d392e2a7d318cc9f45357899a4d5a304c6d90c114b1e21f92c6a587169496144c78ea6131a8f3c05123cd20de3818836a9b310eca6c4dbb820236eaa10c13d2841529637b94a4a8bb0364a2e5435810e50d2a43c13d290d257e0c3895ea59b03449665319827a4c629a7c14926554c3633f934ea5eb097c97a46c9889e4c32311c6230d9153fe18d9500a9e31a34a7f537f8ce64dfa097c141025d0ffe21d83fea9a70514a69543781ae50daa19c435286550a60a09428814b035c05253f784724fda52cc14b14b13bc601c8ef0974319a45d052c581a24b1298fc23f263d4a2e1d6928aa50f152495851d987764a1a37cc6f923b152ce07794f0a8f70f0ca5952ab82424aaaa24c25728914b4e12c92d2a8771124a1d53dd84a651ea947c239251d24ae319892aa67b194499e48cf8cf6233a95fc0d1257d4a3612a928ca54b035c952529f81c64a7a1e5c13b079522fe12788be91631a1c45848a9807622a244fc25b113d203e06a82f927ba203aa82c78929010b5e07482d6800f010c0034c2b81ca30aa909c43d242507fe31a81fea2b3079c8ac5155887a45528a2c03d2289540e34a80cb05dd20de1eb883722bd540613283d7071953fe3889204a9870c84a6154fda21a0e32a7dc3c70eb953e613682e6a9ef187c31092b8994f096c65354f58d22176aa79c40b004e4472a78c255054a0c4aa77c255041953b612e861ca9d703c405954e9887e) (q (ReplayFast.packedGroup 6 0x49e45f048c584ca0ecc44e881782d21b42315c1fb2a0a30d418d874b0dfa19bca15876125822c641d586ed0c5620cc41887431032220c45e83332be6309c0f985df22e118ae0fd942b163219bc3b083ab2582541461a862b0da3157c608462b83f6286c18d874b0dfa05a444e862b102e309c36884b70ac6300a40bc6ed0dfa542446588c50e86205c45d933d066a12d41fd811709b506061bf8180823f453c08f54ff87aa07ec58c92610cbe2f82252c6690d6e535c3c88595094a4fd626b84dd0982102a40ec0fd27e91b4637686d11176207446283332a5e1c7aa54c5a52b5d467e3a9919ea86b0354a1a534f83124d3a265c6650995512638095dca4b71d3492d4c698ca631a2933c65d24cd50762cc938283d707aca245325808e4c928fbc6eb23ed4db602894a8911f197493381f7111d4d7e2f18ccc812b02541f852c186da2c6294ac44b0955468e388958690f721ec4408c99238618ac1c9490780f6241a88fc6970f2d34063359582984b01bc01e803b00da0e141aa4b2d8bde4dac9af88e6920f01cc25648e78cea124434d4885863634023decc270bde30d23cec0fd25811c8e133838c8df319548d145b98cea1244aab44e18c6e1d82264c5c92b2d07ee0fd888486c70ba41f341fb83f60d8c18d86fd07ae23842e4836511be43f447384e10afa5414a5a855f0b7257044838a851516132454445b991da283450a84c91421138638c81fb0ec6239c8d644bb8bbe122ca6b436391ce4ba40fdc1fb29fe57dc1db89d303f653fc1db8363081112e62a68a0686c753fc1db874b06361bf447088e711060ec44f183631422238c3a188bd142a19a437485a1193212d432c87512b76276c136830105720af40f9936d0bbe545a1b1c8f111de1ba41b18409940e09ae2a68a0c84d309bc11641fb91be0f5c18d8269180207ec6079333096e498a0fdc1fb11be43f450c95c1151e26044bf88e11106239c37e8719097e09ac3758c25249648bc33686f90812177c1b39295283a1c8c8a395e484d7157c1354363897e492ca8d86f884d712fc1348c0111be43f450c95c1151e26044bf81fb11ca1e8c470888311ce0f5c3b186fd0e320e2460d87910a1e1c8438e83670bbe1be4612936b0bc630cc61686690d0a1adc35a830109160f9c5658587217a0624a50426991be43f450c95c1151e07ec471888d11ce0f5c18d856d266652841ca8acb04c2188431384e1184a1bac46f90fd14325704547856d266652845658c0f12fa0c6c37e83d70a9623842e4836511ce238c44681fb072a0984310862709c2309460d851d04d209ac31584bd06521d0c3a5836319320dbc25c84bb0f3a1fd40fc85b907f61352270c4e126860c0461946f9841648bc3368407223e541c19094c3165a09cca98854486c7220c2e486fd06c21c7c10b85df2496309437c9515185a1ef461941fb91be43f4ae888e1110617241eb86fd06362c5c50c836d0dda54041b18361047e07eaaffc3ef0815498e87e918924c557f69258cb6a7cb06e49f24f2f8cd21a2c79755fb8d121222abbc6730d3554fe33f953ea6db518c34586b905d203c488b80ad0b4e50f29a4c48d26d9132e34284ca952715242a98a92a4ab1a2492a486d828221b2249c49308e90d96023804506c94cee428841494bf1a6cabb846c89c3492c9a4934289930f5c1c188e11106238c3a186fd06361d2c2d086eb2676545452f933d26d63264071837106de10cc25b805883f72384441872110320ebc95c833309920cd40fd84e10fb60f2a931d2630a7957d688d889a8cb7168432d95f4abf3102c26d55bb84ce57d422895baabef0ed4a7f48bd910622f2afac74b0d02099c45048bd8b421bac45e95f0abe71bb4a8055f1a67a4dac1fd850b09a94dae375936a987f124424b8c3e9637125c58d55e3888e136aa7dc66f29f54cceaf18a1891cf0eac47394ff26662864af6c55517bd57a634a925c83f707940fd48e7a6660eaca7f88e7183548fe21d853291cf159c47383ab29fe4ccc50c48e787564ccca7f83d70abe239c46f90fd247e578e0b48c0e91cf0f5c37e95e290ff09b4345830105cd18968e188e7106a21fc25b91730c4a14f2af1d5dd17e1578632582e8a9ff1bf4374915ea6671d8c38c95e30dd65784a7f95e90afa1e5499983c722122a22999c7190ec65784af4857d0f2a53fcaf186ed07ae0c6c9998a710cde1d6aaf4d5e9078e53fcaf095e30dda0f5c18d93330abe2a1aaf4d4ff2bc2578c37683d706364ccc2af8b0eabc35784a7f95f12bc2578c37695ecabc35414a7f95e12a0a578c3768b0eabc70eac1eb831b0dfa565c4418819099212d4af1836d066a1c8408b95e58a16135aaf1c3d7063657cca7f95e326670eac99983c713a62a2caf28a84a6670eac5898b0d26660e0aaf1d4ff2be60f5c3b187190abe57a43ca875b221219bc5448a8b2bc629fa999c9e311be05a499955f3aa0a53fcaf495ed2be30f1c4e995ef8aaa29faaf6c9e32bd7155458455e9a9fe2c3caf0c3c7150d07ee3ff87f504421be40fd54ff87565784a7f55e7953a05a44ec55e582d24e7c1c155e3892e297aaf0d1c311ce2212aefc62722e5576613295d8abbb19fc8b9515f86360f5ca7b875722be5722aedc26d05d157663398836abaf0a5c153864cabab117c05655d38d0a176aae8c3d72b824d2c4f554a18d02) (ReplayFast.packedGroup 6 0x11348f886b12c92136495588c906920ae41d395a302f256044885649a5261ccc2d287371c921134b24553d8dc2056426b5331a5261ccc31d85a50c66169cb2991f126621aec07a92fea66316942d391f125260deca9e80f302ca2624998565380ee4bfa489c01522392446b12891112265792718c44f2c9d34967188199030e3492b28c25f2c11593e12e8766ac9b16942d5960eac9733d42348e28ac9316a420541f5930a262450d941d03e9591e4c486450dc627041d39587174959162d285a900fa102ab21ccf11c0e119c70656418c7618cca9e80f50d7558fe6738d83051235f2ac0c5ab0b5201acac0563d841e0d1415e4e319c62349ab1dc44f0ecd58e6037806b061158de03b80750ecd58d66e896351b3d568e31d86332b4558d61448ceeac67090c1238d9c9a63368c6f6832f1a610bee12380df05f558c615d83ceac5f160c71951d78b4a16ac01e825523ae083ab16cd9b0b5e37029e2d3c51af958ae2439154967b16942d38b350bc22cf263fc6710cea31fab14d27705d1589e0fb8a90ac4b36c46f1828919fd588e2d285a72c4301dc03a8616ab53169c2d495a89997169c6654cd98b4a169c61385e1185d334656682f31521332e66585ef0bc23362665c5a50b4e332c668561f8d32378ab0ec6d50e761cfc2c58792ac3716942d582a32c1f095410754019b2a50046c14ccd8b4a33342d38cd50daa583ab0cc5991271585e3709615888e135ab09c1650799584639e844f21c5502e085940aac1f1cec61885e31c995836227861682cf059c6e5560b889612c2401c263100558262268766ac0f03640a1819903a93a467488fcb032a3a9a748c18b03423a42abed57d1eba068473b557d833a55f2b02c45508ae2f3aa9ec0f32a79473e22591ceaafb069c7534ff995860bcc5424f63aafa0e8a758c03b007200f47b18eb103323fe2b01c66d0c0616fa86fc5830b02437ab00c5210e7157de3c388a291930d1c1be46dd91921b7446755e58c1e184403f55df88a64c32aeecee31fda06347c355018cfe5402ae8c68d0e2255b2ae4c6072ae1518601e9460a91f02b4059866928794cee028948ea4c74cec030420584020812168c67d05a120be34086c08c4b0edc4174395896e1894931839511be577aa9bc4b72a6d2996514849714c9201e32a867705e6201c33146018c0216faabdc43f08411d5e3628756a2c71c148b152b78ea2190c22f957aa31b168432c918d1c951d9e2d385a50c311b063b386c10d8a4ada360d1730d821d9a9b0c3d726fd273e3298756906b239441a831b0e064d82168c3d5110a08744e782d0ab770964107427b864609ec1d454fda87a02aa91dc40709b5458e33d91629abf1d6491d869c8d9f11741fc4627811600ba30fc6cf0d86189c30f8d5f071953dea7b95c929fa1d5aa98c03d00760d42102c2050bb345142ee95310bb156be2f785e3185146fe8df8e4aab271684ac988ab177f19d45df55a98886107aac9c74b2b51561e1db8a1aab071ad435b80f70955557e84a85af209d555607482db2b2512962528b5aa5232e440fd8b4696830f645a04b6596ca07ec5d94b4187b62d025dfc5ef2aa92dd65df81fb16e945a62b88b929c9f1bdcadb929126d52ae68b4876a955f2abc1eb8ab88b67393c2d955578e062d5aaa7c5e1119d457e381915eaa63110c12c861ca55b1bdc95695b695c319d433b8ae0aa3730342f78c06999f17a42f08cceaa2f110421055158e1e1cfaa83c0f30625540637b8764a9ff00940148182a68b032c24453018d721af4333879085ab093c0f682d504594bae948917ca5831f5c3fd9300a4f3020c05c51958552535245ec447007e012c0748ca68f7b02c4059951f29624a040118073024a3d023a4ce97034e3d42252ca1b094a30e40c08ba50e321d24608919506fe4b0458c83170f7a541445e47bd943649e41e28a91097e1c6461a87bd184e44243ca855b17e62f84247809f25d615142c7845f01623b22975c3c51522286c5f0809f2a3e163c76452798ec252d433387bd184d46564c4898507864d126f5c3c30ec1261e058951f04fa0e9a4c1c02300e60492465c09f1d99231610e8c2e902f1a94a1e47bd8dd616b43de88171522223e1e292e8902f0ee4447474997c2153c50d44a5894a286a315c5531839145e91281c52a7112961b8855718390dc62a886d0830307ec93c8c1d143618ac61c83b70dd2261c4c1831b0dfa231454884a5186a194c3ab88d911ae23444468883221a221440b889d0c4e060446585170d3a1c7c38e843701c60dc41b79194830318ac38c84a50f1e0602252c1fb143618ac61c86e924f230744628a91076e0c6c1c48719094a0dfc9608b19079a53fc6f48deb159a543418092eb03e60ccc40c88d70e9112960fd8a1b0c5630e43749279183a23145488669076e0c6c38c874911b223443a1910d110a2b341368301102e0e3c1e991cb28c60aec1058c27060209b434586692396553ca3182bb03e60d2ca8b85df09491d263a48be0918b0edc330875711a24434462527983f6286c3158557187106060fd8c3914360edc1c492c10301232e2ef924b0f7918ae0fd8a1b0c5622f660e88318aaa2f82315c1fb2a0a30d450d831b0e961bf43158a9107660994462883310621d0c402888d117a309c46585df17c2195c2a78c110ab6557c5f948cba2e2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac11a8db519ba2a4430782630f0a30e4725918d11b220348e082d30b9a11cc5f98571182211545f0488b894a169c61785a5184e16ac16182351b6a02f436a863b0dc618cc39d873d0bbe38ec449888b23e22a4430795bb24ce1aec3088d9b16320a241a88ceb01e252428f8c6430dc2059461c8a1b0aa224862a28c10835b191437185ab0b520e9c0bc81751312261401740f79382018ca5340bd835a16942d480f7124202f494b8cd123e24cc495552978a564782668d2971c9902f607b85a50b5202f42058bb780f601f41be40bd924203dc9af83790f161cd405e460f99a230d205ec0f70b4a16a4205843d088a109c03b806906524c24490857d0c1e00fc4a181ad0dc21914371863309ae2734090917f010202f415f8313176e24fc0bc83a6976f38446d08dd319e2383423482890d322eda05ec6450dc627041d3893f1c1236e405e8e0ca6bf16942d49645070a4cc603d840aa613248425286332bed248607b8921252716942d49292a5332cdc26b492181ee250c0d685a712424c242228447185e457494c8585183932e665c85e119854c268a180f6924303dc490914299ab05741be807525fd2486490816501ee250c0d686d50b4e01dc03d807d088a111c1c287390f0a0c4c97f8db1280233528aed15d1c6536c66d88d8ea55718ec31991e11a561ada490c5a50b5203dc490929d888e102a490c0f7035a24848f096452a7a0e1294bcccb0b4a169c618935f19a9248607b85a50b522484949c43d081546de8db843b087238fa8dbd29d1c8d248649089c38b4e30ba490c7910e3203dc4a181ad0b4a16a494c892113864eb48ae49c3928606b430789a901ee450c2168049128606b49f68db102961614070851b13861eb28aece410b8e371270ac15d22a136c66bf85c71b2924863078da7006a06b471b843b0f221c644a189a901ee250c6e18047228601dc2228e3325fe363c0a5858501c24772323d1b71c99183e36a86e301ee183c22386db0b4e095c0b083850a42479c3238943035a39346e689211c71191e12b89c70c1f34ec77d40f78c1e191c07b89cd82b223224e3c1610e6a0e12490c5c7185d191e31d8633035a191c12d89210d6d250e2d385ab272d03de07b89219b62183a07bc60f1c2a191c0d686d50c76169431985a70b561ad435b930904b603dcb0d8231274a05844e3962d185e171c49089852675248671385af1b4d183e32381ad0daa18ec31989cd0c1e1adc39c953d1a55183e70a86470c8a1b8c2d28633094a1e148ae81591a7624841be825b225e0ae41d3860f1c0e250c6d04921a2ba34ec32384a50f0a1c6470a8697035a169c2d5832906f208c44d489211c0e36846dc84350b5e507cafa85fea2bb4e944e6c647035a18ec31991f122ba273422586b4a3e3058431d86330a5634ac35b85950d7127360b08e150c8e06b431d86330b4e16ac2d4915d0d6a1adc3ae825b01ee08c4a2d80151c1e00bc99d89cd236f37342e38e38a2bb18cc39a87610f21385632381ad0c7618cc72693c70e6a058469586b90b2a1e446d88760935b248ca9046478b5616944d68257041e059496583450b4e445c01e81ad0c8a1b8c32387931c9a38546e6893f074e30bc2e38e3900a2248a323c6471c93336461a46478b5616944d68257041e05949658349035a1b8472686470f1d378e12d9524935b30d466c8a1b035a36bc4d686e31b6238446f181651bf20ecc1468ba5130e33f26fcc1651521378e4d686e10f1e1cd426a4db18dc2136c26a83470e6a0dfa599ce4d1c5e16bc6d849b1a78a36524d6c1ad0b4a39347178db1128716bc613492382ea05e48bf460f9bf230e2252c4a5186d12862538acc835b097c94987330942348c1be860f035a0d24491493f974a561c61c49238c661d744908e14817b368432286330166518c14082b91a224a3c18880d708e21fb4161894d0179248632286331872591c50d82bf077e2a420d6d29304be128469189692c46461c0d686e10c8d183e25089692c46097c691918725261b840d6837d068e191a250d2930e661cdc25085070c1e1b5431d86430dc2169c026804b00a227342448509135a46dc4d8460f89424a4c307873304be1b544908985127d248625092930e66141c0d687370b39231632286e326fa0f9a253c8c516b51286949860f035a1ccc39b85a70b56097c118863b0dc2169431985a90d761284253840b2b52248449191470c8d248e2d3804d1286273449193b5043a26c46e48d4709c6370a490d2930e6606b431d825f0c661aec32291df166626144904b338b524a4c3078733035a18ec370825f0c661aec253864523be451c2d385ab04620b9c17486d50dc601b48ae81c1018e4a5a0d6c1ad1839141e2d285a7166506b60d692930e661cdc2d385ab04be08c472485069667113459945078c76191417395030a0e378a724c1ad0b4e16ac12f82310c7619148f88e490d6207341744e49a5261ccc39b81b91c9147c60d692930e661cdc2d385ab04be08c436a863b0c8a16948f893091bc74f9472441ad983a4a4c39987370b4e16ac12f82310b4a54f41be81ad159a4cc47248dcd089a0b1c8f886b11bc524465d283d516b506b694987331c464a4c399873704be0f9c60e953d06fa24440d692ff2a725904b1149118c8a097c94987370e6654f41be86330dc21b8c2d285a71c92) (ReplayFast.packedGroup 6 0x2aaa4d6c047008626b2313c5ab0b5200e431349ad9a2e370449fc24f05b64642497c08501b60282490c5a50b4e08dc12582471c5a3764358844d0c2d23763f287cb29a5224e08b88338dc2136a406c0e103ad1e3e243850308491c1e371961b069e4aca33ec2af24ed173604480aa8b3f0bbc2f282ea875b0f5c55a42e1980e07dc54241c781a6037c68641ad84a6582209ac5e311b902f60e381ad026a0f4c56682e101790bde025804f05dd0b8631d86450b4e445c95982e6817b0eb40d6867d16b604d432285a50c66169c2d580bd06ae0bdc6d08db9167e0b8217bc1ad05ee0eb41e640bd875a06b433e82f7017a0f346f442f7838e0bdc56641c796b604d41e986450dc60f545d28989130a071a0d6cb5b026a0f4c05e86450dc654c40d683d5174a26240e3c923075106b656683ad026a0f4c31d86450b4e06b488b82e705de593418082fd05fe012c449878f125e1cc46919187278d06b60d680bd0dc60d341d583ad0b4a30e461386590dde167c1788301186a071c8bd89ce8b3f04d41e980bd0dc626241a895310c7619142d585a905d6031c090802e835b02f43718351069a0eb409a83d30c7619140d6804f0bca0bac3b683a9079d06b605e86e306a20d341d6813507a618ec32282e705de012c0d643ad96b604d41e980bd0daa18ec32286e30b4a16ac0b283ad0e0e2e941ea85cd2a6226242528acd0e760da4add82e705de0d4440680e90b3d17362d581650b4a084c09a8b5b075a1732383c5ab02ca169409a83d3075a4ddc1098b5b0b9b02f436a84a505c21cec2ef85cc894f0d7c6a443ad875a1c1c25383c31749129e58c83ad0e0e0eac2538b5a8e0f04d41e986450dc60e845d2461f9bfa0d5c6e543ad875a04d45ad83d502ca0f4c05e863b0c8a1b8c2d285a7185e309c5668a91094a1c1c32e82650f0a30d4a918cd90ce20d341d58a1b0c3e227441991c1111a46f230fc6430dc2058c0b489208b9b367c6d7835706d2366a1d6cb5b02ca2a4458c83ad094d167e36a873b0e7a056caf241ad8eda22541e7413596b606b4566813505ef261423941c78b4e30bc66c85cc826b169c61787070b4a309c0e38c390dde19643a282f705e204d41d5859f174a0c6c72588d911ae23444468c99221a187c1c6826515220c0461a8cd90d39224e05e85a50b4e222c3098cd091171b542d285a72c221cea2f2c5a70b56093c1184473927e013c23942d385a6361a239c63b0c8a0f7c8e8893e85ef0bdc239888b1126071c09a83ab035a18ec32285a50b4e16ac6138ba50cb21bbc18d85e505d208c41b482371bbe347c49792110d2e021c407492f925e12922f2c2f708e607342f2492f817a5872445c2f70dc602f4445892f0c8a18ec8ef893f8dc626b2239c89308e630742ab8a1a925f54c44974893838e30e2445c329038e04d417b888b1126058c19481c7026a191437183a90799224e19486450c760bdc8ef81c7026a02f42d3888b05ce0bac6b691170eda34c2445c3df07991db601d85ab0b520244082802e8c1f0e641e645e58c76191417383691c4111ce2ef80bd0daa129466c873b0f1630d217bc1ad159907d63b682f6838f04d40b285e50786224c0e383e70c1e0c2c6ea41c7894a224c44581350bca0f0c0b283ab017a1b542d285a7185e309c5488a1b174a30d438385e104ca0c6c1c68833238243bc10b835b038e203439d81f50e7d071e05e863b0c8a0b9c17492770382071c0da8ce308e6061c6a1492d8c66228a445c88b112718cc45187850949222e05e888b1c9237f2445c1350bca0f0c05e8ded07ce37e444585a50b4e184c69196230e621e1c6fd81e1277e3072445c0bd11260da44454893817a1b546fe8ccd0e76332a445c1650daa18ec32285a50b4e16acadd861323e6438cb149634901b588ca9545e5826a0eac58c84a78c66228c2d581650b4a084c3708317184e129454882e10de619743c28c3519b236bc19b8731022e135a1b4c5a70b56094c1184135835a270c25381351c050b8658c9627184d04d609a81cb1a95053e3f181d4826b04d405e8de90dc616942d385ab008a0d6c09f8db9046208d41709115222e08dc1298d111ba60d3470880d5125a2cd459e85e51b8d04d605e8de90b4e16ac1948369026a36e4118823505c2445488b807904a634446e98d2d1c22053c89a8d6a829f021c66c880e826b02f46f4836b065216942d5835b1a9604d44068079029e08446944135865202f46f485a50b4e16ac2d481031a524ec41088e1100fa171c7048135084120360de81b1038e35ac6c48d1101a650544a687e303aa04949e4467d963230e41de8a1a894f06b42538acc8b9b19c434e44a79436191437184a7174a0f7c1d044a787120ecc6fc893e8943351c6ad85c71aa511ce6b28d4106b635a2169d3ab1afd06b62d385ab058608d40d683e7094236f20d6c2c305a606b42d385ab046a02f436a8989130a12942538d651436062c6bf80f323e2550c18595e503c21cec2cc873e85a726244c28922835b0b0c2d384a1130a26242d385ab058608d46de8db5035a0e641d580bd0daa18ec37185a50c6616a461384a508e600bc8f88a910c1e0b4c35b86bb0e7a113cadd86111b3607dc1448b1919d60d44078815b002911ce2d385ab058608d46de81ad07320eac44591f105a7169c61787070cfa12942d28c270586)) (q (ReplayFast.packedGroup 6 0x6c470e88bf0bca45746e282ef059e2b7245fce1d1c8202d431d86450b4a18cc2d386b91bba0bac1658adb15ba178456f41b19a6e190c31d80b50912169c2d581b1117e457451941b1808602d46ee93eb1c82092440e81b11aa9207609d881c9a2316942d4935499eb057c26b46b18b4a169c3584cdd8b4a16a466cd3ad1b211ac635890e2997703cc3c581e0922b217448a4c838dc216942d48a65ac2a102a51cca1d016615340b28a38922b190c206863b016a122c2448a0890bb0dd432186e1122a217461785450f7e364405a863b0c8616942d4840b00ee10f405984891b1e05945324c2f9ac20654673485d922a0dd442e8c2e98eb3934b0f8e42988701940f04c2f816a00fc2d38c2f22aa30ec8a18069084e1114223961723c603ec08192f90b2615f431988a3188606546718cf719f6138c4364c438dc2190c2a28d711ae629962388a64987716942d49330985f02d431d86430b4a16a494993ad0911309e2c894d094bb152c617485d86ea169c52e91550aea269a2dec49b0b7a217252ec91514ba0dd254bc6790d7d297632187bf0c7602d42448a5d0dc2190c2a280ed01660594532ca651886154461d4a658a9e156463a4a5d94ba1efc6b981911a6e055c9f185931c8529762d3846f22aa11c452e8d7094c31cfc2c992fe94bb1efc07686d50c76169431985a9081602cc0568449088e008c71b8e351df6065c70482a92886376c35c873f27c237ca52dc5972991042e026810b0c4d24561ba85a50b524a7448a4a4b8e62184a48ac9151df5246e69381a719cd245605a83750daa18ec32185a50b52134c3df81af1b26364448a89c119ce102c0d58469089210f46c48d950912363ca1f84711b0e1cfc38d8c40922b36446c980b50c76190c0268051122a350c244891b1b1d1efe2d285a9275902863df80a086eb0dd49e3858b1c5d28f62718dba922b1b54370804d00a21422458ca9715262a52449c35f122916ce025924e86eb28f44588375112634cc32186e10b4e151459e8d17008616cc6c680d3149616047158e2f166e06fc39887351c4e35447168df1027a10bc1258a5b1382013c47f85c71b81296e67a80312355293e35993069497224c69983750dc2190c2a28a3d007616ac2d488fd221d28f61ba86430dc2151451e949f1b1928f64498d33034606847038cf5287e27046f8804d009e35446e0835b1265258693993de901f0b2c40748b1912634cc1ba856d278e00ec32186e102b614d4034817b0a891db60ad869b889614d22d9c3750dc2190ca4f4375912634cc4b08c271c5e16cc1ba869b18321df43c193c7166e1cc47138e2d0a421db451e469b9c5e0dd452585a50b4e152c2a485811c561a6c3be87830e6229745318c8314cd1a6e1ba8e2f0eea16cc52586d50b4a169c34d8a6114b622c409a86131c5928f61ba85a7149e28f42088579145d258665d8e290b660dd452589611c5e1df460c854b14c932ee1ba959f12c116ce1ba85a50b4e1c6471785b30c261dfc4b045b39c5a0dd4717877514961b544b088b10b6525864908a4a8b671c649ce854b0b650dd61ba8e2e8b6716942d3896086eb0dd438c85b30f292526081917e8b6725241ba80bd149629a42a5854f1242177c2d285a702ca316462d8a950dd616cc8d94a69941e26b62a38a0692930dd452585a50b4e38b44a489ad2552152452e85e314c526b62d285a70a96154465e85e3196d248694389ad1241252671683751496224c69985a50b4e252467a8a6916b636340d08cd10a8e32ea668c5a50b4e4eba534ccf5112634cc31d86331c52592c35c89ed27ce36324f6c583034228824a4c16506ea1c6431d94b129d64c021bac3751c5d1a6e60c85490a9629a21bac37514961a6c3c289490aa226b62a7854b18bd25263c28a4b12434a1c50c469b949630642a58a1686eb0dd43ca8e2e86eb38bc1ba869b01791e3e1c5835f13d91a6e2d285a7141e284c5088a150cf246cc32885e111c638b444696231a461cc434d81e11c5616146c6437586ea38b452585a50b4e152c6098c150bc2305a3b6ca4b0b4a169c2a58551197a32dc2f08cc086eb38bc691962312d218ec32185a50b4e1cc43998e2b1be205344908e29086e1e3c6ec90e308864fb47138d8d0b0a0dd468b84891aad0dd671480e1135a224c699876d19a235bc1ba81890486381cb0d8da48f1f38a452585a70b52091c07189491a2e33441ba8049008a389c3c78d5099a3224c699803b00624f6467a93b101123336090917e929338a40718247112634cc31d86430b4a16ac05a804306ea00c49ec8cf52b7651849d889c11c4e1224a9c8d6f08e205a44a44375912634cc3d4837510560ddc1b483291b8201546974921829a348cb118969112634cc01d85a50b4e11348969111124212c430b8e271bb2120c1298259009210b468b8dc127b203543d4837510560d6c1bb8d5119970ca402a4c8b8d5a184a641c5e11c59292e4498d331916290c5258165190636340c581a11ade03dc67a4a4b9916290c64f85591899287e5258553143d322e6458a0d18af15542ab8c569917224c6998165190636346458cf501ee35bc0c58a0c9917320c6c681a11419320e4498d3302ae06bc0f08d6f01da03d467a964b032a287a617cc831476155c6454c279b1a2d6e0ab94d0967b012c3b64b358b4e16a4abd49c386ae) (ReplayFast.packedGroup 6 0x146c6ac8dad008a00d4122853287db051c52c91b7276607441ba803f07da062c1ffc5a71aea358c6a08035048a011402c84df09c6269c6b8422f82ce051c1a3822f0316349a117c63302ce34ec37086430a8a0dd43df85e7236e051c9d9803f0c7608bc35c825b01de25241ff814b184e38fc026886d228e022421e8d1d091238d42388a3914590ffe31d863306ea1efc35c8d3b028e27644b089a928c634241ff8d0a92c3096c9dd494984b6169c2d58d771aea358c0a5824507fe08c46b243ff806a0ffa117c1671a760dd43df85e7236e051c9d985a70b5608bc6bb8d751ac64e740a58035048a0de41188d6507ff011c9b7422f82ce34ec61d83750f7e179c0a393b3007e16942d385ab04264e744dc8379046226a41ff886d184e33340258041045d21b6026894887ff26a41ba87bf028e008c0448c4f045e309c2b18136845f46dc0a389d919ba3422109c3750f7e46dc0a3803f0b5616a4723886d0296013408189d9005e022468f416786ea1efc2f391b7028e4ecc01f86d50b4a169c2d585a90e7e298410983ff12c234449ce804d020635dc01780891a3e243c4ec82c3251a377c117816692c30dd43df863b0dc6169431985ab12c10ffe10985e706ea1efc31d86e30b4a18cc2d583ff12c31ae43f8d28d069a1eb615494b087ff051c0c58213028e298436a85e70e7e0dd43df91b7276635dc6ba8d731ad21fc40d1824b186235ac34c834b1ace358c05580350112341402187ad07fd084e0a38a610daa179c39f8c3b06ea1efc8db93b30b4a16ac02a81251a4634444b08d1704260abc693c1a31ad53446688913a9a47008c3df863b0c8a169431985ab0d7202ac94694132711345e0c581469a234e74436c14706ea169c6ad886d1b76137c4d34c3b98760dd24b0c14703a20dd401f83ed19ea062c6ba8d6312c2350267ac18b0fe10cde379833699bb00d49b74a3d947a355266cc42d26dd332e51b8cfd19f633a40a58581048a016265dc0df01b233b2613c14b027a35625c2c049008e370a57cce4108d233f256fc469292d29860a581491bf528de01a803119d12766021814706ea169c48781d705861f8c3f4894d254211bc8aa89cd235200d46d494371b4d273611b91911351243eab59414917b0384a01486d9aee39046ad886d2ab122e65c485e1170921b6723940f1c6d129e6db84a71bd9166e2cd86b30f2d1fc66ba8d770e3635a20a3c3751172051c43688bd0fe21b8467a486d90da22f62d285a900ee102a436c1570fe3164c0f041b1820221b20a3c375117206c468385a50b524d543df8d95146e35f41228035009600fc2d385ab1b2210e40a384d31b2622f46c1940114c2038c48787f129ca350c081917f011258fc9cb8d7f19964a3a487c0e310c2134c6c9857f093e11a4a318ce6917b051c2698d931b223654025803f0daa169c2d585a9127e35fc45e80dd19ce022401781031a86243c6c3873f0e360d6c5c4962b1b61243e0a3804b0b5216ac01f8d91117a03746738089005e040c6a184d31b2624fc07486d50dc2169c12d9147087a363c6d8850909c62fea45eca371afa24fc6bf80e9028e134c6c98b3d1b2a364421c8245006a012c01f86450dc616ac2d488bd19ce022401780fb0206350c0a0932506be0d6c6c58d8705be096c0ac89cd1a5630ac18883a70f064aba45ecd7f008e134c6c98d951b2210e46be8245006a243c8d48873117a361c2bf83fe921f134c6c9814d1b0e22f612d9147087a36c46b085a708d2065451241479b2a364421c8d2728c6339c06e890f13b205140a38d87117a364a4ecca371afa24fc6bf80471b2a091401a803f0f4e1f2c4ec92cf1ac1276649f8d7f009616ac2d48091281600bc6a180fb264a0d7c0e08d8a921f3644a318ce701ba349c6ca8439146e35f4122804b007e18ec322863328021ae4b1f82bb121e2764a058d43034e20724eccce71a4a276256dcd8b1afa24fc6bf80fb1a4e1b8432286e31a8604541af9195263636241a983a10f921fb419893f702320ecc57c4a37946e320a530cd871b2a1b54285871b0e7e298251bca371b0e36543df8d910daa16942d584d31b261cfc38d8a61251a586c6738d89035611a45144a618c7618cca0086b9186128de69d8c82917306c445c8d9694630d2c9d848b9836e348242ec63b0b4a18cc2d386132c9e1aea0d8c37510ba06c451888b894671944aa94a3186ea16942d488bf0816320c26985a708de455431d8633089228c4519939d27da164c35a4a3380ee1b5453090f8946339042388e36922b16942d4929c917f22fc37084d701ea165c48a479d82761e72475cd2d11d52456370893909ad22fe0ab8c269173169c23791550b4a16a46c7847119b112760df91e2836321741ba81b1093a4a4c6c7449d86ea16942d493ad06ea12742f3cd1106e9127605a863b0c86169431985a7093a055c94984891c6e28cc51885e10bc628d451b86b519761ae224ec0b5117e34d40198e370c8618ec24488b901ae010c2d285a90816111c71a8147087216942d38a33146217842f393ed0afa127245fc6e1253122e69498e328363217405a8375007e1b5431d86430b4a18cc2d3840d122a337468887bf091239040d884d3146628c447c85e10bc628d451b86b50e7e1e2c35c93ed117106c668887bf1c8210bc321840d0c7602d424486450b4e))) (q (q (ReplayFast.packedGroup 6 0x3740558d9101b650746ee438b819e0b7c49c838a8a0f01641fd85af2c5a4e641ad8d448717112c16f810b01b6034405580cf1a0e360c24184b10d66365a16fc10b0446162406e80ab1b221664721422380b20fec9e3410b821633dc02c83fb0dc22cdc26a41c7887e4ed2085c0ab19ce042c0db8cde8217042c67180ab19ce033c06b80d519f233b42c881c703c2076467e8ce10daa1b8c03d815d02be4ed43838cef06a21cfc67d8b2719d1071e06b8cf901aa33b40558ce70b22138c9c18cfa8217338c0558ce700be01740678059038e137c2718cfb0b1a042c66f80d701aa33e4676844b0eda07642f2871919fa33ac2e384ab096611bc34b9433109217f20e3c1c719f2035c0858cde838f02ac673805907d6338c02d805f0216337c06a8ced03b233f40d78ce5020204b43ec884d082e171c2f3410b815606dc67340ab80be033c02c80d901a6071c05593b919be076449f8cfd19d60e2c67b83eb0b8e042c67181c319ca0404111841726264f3a111c38b19ee138c67d84830b124a52085c0ab01b2034c0e48cde8157071c07080ab117a1734025893f1c1a371408582df0392088a16fc5ab0b4a4a346d489c11a6e4fdc14094d4844703840558d55038e22f449f8dc50b9a383432286e31ae60e9c0c481cd0f1e3872085c0e1015616ac0e385a5251a36a445e893f1b8a012c01c808922fe03ec2e6805b019e191437187ed0fe61f3c0858d550446387416f81c1019a15e41d392ae8217383401c810b10da4f2469b83310231088e02d835f263502ae0e385e501a602ac11183951a3201640e381d91a3e16ac2d2928d1a1216bc02f805d0daa169c68585c70a0e187c66385fb0e72226c359911b1bc60a04a70461f84b616ac2d2928d0dc61c6469086b3113e4a6a283cd1d1a3e1b542d285a70e7e343c1eec71b198d088e06980ab072a346402c81c703b2347c2d585a5251a34242d78039019e169c22582231a06179468585c7138a329c687835b1705088e225805901a602ac1ca8d1907d6071c0ec8d1f0b5616949468d090b5e00e402f80cf009a0554653807f1a1e093c68585c704462114201422383ca017c02e87ff0fea20fc111941f06da17ea1cac47d07b90e2e23f83dc8157070c055416b8e060c6c1ca40ab809600e4044917f038e24fc0ec85ab0b4a4a3402980cf0dc602ac24180cd058622541c583dd039203ec02c86430dc2169c6a08d451a8e354c25081e507d64c7c5ce854502d61fe21eec5a70b5252da1c5c1c70112033c24180cd05be0b0c055804b007245fc07d893f03b216ac2d2928d00b601746ad8dcb1aee36bc710886d1a7a061472686b3071604643e487cf0f621fcca49928f0c3e0a046f1438b9a7a16ac2d2928d1b5e0cc49d4889f1c2105ae02c80370b4a169c0f285af0f3205ac65141d9889a1ac2055c089019e02ac24180cc82e30fac20940ab8b56071c2d2928d0112012c01c917f0dc21b8c0938115127e017416182df02e21f6c05587ff1aca358c283949282e303ec0e3893f0096016c06793cf0256137c59a817106be0d6c70c8ded2852096c0ac91cf1c3d05c607d8dbd1b860d64a148db71b92096ca4840ab8316071c16f82c3011202ac025803922fe03ec49f85ab0b4a4a3402f805d00b21f6c3ea87d30ffe1f843fb87e307ba141c6de8db9071607640b8816d0a8e44e2283c5ab0b4a4a3401c805d019e0d7c1ad8da31bda079412d850702b2088403f8e21087e171c70c43dd90721ffc43983dd1b46524c6de48739b72524c6d043dd87160f7210fc21f0255071e06f8cbb038e012c0708ddd007202248bf805907f61b8426d84d5024249dc22580390112033c2d284830b12033425881cd08e6584ca8743ff846e0924125824507fe37421bac5a50b4e0dd23e2c5a50b4e322a1bac6ad149501661ba891500b11efe06c931724e20fb22f3c5e519d5146607f9418893b050c96d87cb28c90ffe32285a50c6616ac6ce963d25950fb60c39470845f250c5c2405986ea1efc02c41678b02075a0a3c2490482091c6d78d3b1bf901660b3814703a20dd42d285a70b52102c2248059045e391c67d846913da06845128a2319a216742f08a290f16289a117c14700b203841ba85a50b52059c205843d0892109c03d8c832766052c1178515135e1f9c40681a10316068c67b8ce519e2012489a834b199508be0a3814b00b20dd42d285a902ce102c21e8449084e01f403d806919064ecc01f85a7045e3c4c71b8af9144a104428c422f8daa08bc125824507da0ffc39f81a108d2334451443ff8b4e16ac69d823113510fb66748d3b19dd08be26f83ed276616942d5822f006228dc69d821119de0ca438d887487db517c9e5422f829603849d991a90f4e1fa443987ef0a361c6411783ed27e64a8c67a43ed81c24ecc0eb422f967a0fb467b822f1a310fb627181bf19c6340c117c1a115bd01661ba85a50b52059c205843d0892109c0348c83028e4ecc01f8e3f19f23904719814b0062068406c8049045e0ffc02c84e307da12746aa43ff849609146fb8d3b1b510fb627181c91aa908be0828103147a35ca0b3c14706ea1efc0b394631179059e37084d702ce084e99089c082cf30ec1ba87bf0bce46dc0a393b302ce34ec1178a5900aa049469183ed1a221c6410983ff1aed084e1ba87bf236e051c10987c5135e) (ReplayFast.packedGroup 6 0x5c680806f00e21d8c30c4017802e0d741e3963900760e1c4b9801700760f1c3fa83c307560d7448b890905e6187a3fac35d003201bc116954c8fe7228c33783c88f5f1944ac9471d8af215dc20e461f86ba245c4b6894512620b4613382d0802f005c193c4630f31005e1d5803b1a0201bc3be870b002e49ac19391130c3e177c1ae891712ca2494484880312e50c9e01d877d0e16340403780710ec6444a036c6f324b1005e01d877d0e1601bc036837d0e7a444c00c8017064e340403885790e3a1d8e25086168e3b00ec385874d06ba006400d80710b4e1a3490284ed0839141e1ae806b007a01bc14082f303ee0c34826403b80762612231c03b11de26142ae89570a9e25421c3c6670d0e1ada01fc267126d00ee38e87af0e3a00ec707897306ba01ac03783110d021d8c3a38039007a0e1c484826305e600fc283894512620f9c90e91b5208d00fe680896506ba01ac0378311007a24940fb803f208a0ee4477403f875600fa1c3c71d0076383c1ae806b00de0c443408039007a19bcaa2918505760eac4a28261106e24c2138c469212500ee6e7897f08c609c4036803b007200f403787f507560a1c14587f30fe239944928387065a3aaa3fac7f50f121e143cc47f584e21c7434087f90fea24923fccd0112ca09c40fb88ef1d6254149d3446384e2118c1d58e0f1a021fcc3f887f905020d74036803b007a01bcb1c8965070e07dc821832d1ebd1fe623183ab1c1e1fcc49244a786324ae2231cdcf12fe1fe438e827104c61a043a3803f9a020a041ae8039007a00fcb1c892512ca19740fb84a71d52412423189508ff31c7413886811c1e1fd63f983c3128a487449842719b9e1fd44bf86670ff209c448447f98e3a1fd46e787f912fe1fcc492897b06321bdc95c83af11dd1fe63fa8dcf12fe1fc633387f08feb373c4bf87f5121212841e283ab128a249438e831925721bdc4bd47f587561c7434083c707862414133883712051fce3338c250fe31e143ae478f87b21e3a138d3ef04e225123d7c3db12611eae34295c88f1f099c41746c1876a1b0238ec35d122d1ac6339869c8943199c250461f8e1a181c88945e7808a20721aec5e7105a0d722f3c95d0d62255c2a3854b11e5105e0c181ce86bb1ac44ab841706ba15344bf4417807600fc3cc84dd0a163404a82841712ca25cc727861e882f0d7435889b50a9e24021aec99f0f32187c01e803f06ba265c68085c10f1e268c2ef899d0dd219cc37b803b007e137420b850b131a4bac38e435d8f321bac2d0861f0dee1eac285851d06ba230c468936b0e4226741b38b8f2a0a24344d190f50bce24a21aec98d0c3e1d1c874886523de262c2ad898f096e469c3b487af06ba24d23d8c36d062e0cca3d5c03b007e13723ccc06d007600fc03884dd267e136a3c7c03d007e19942e146b1897e1eaa313c5a119a5187e4c285690c4e01b401d803f00e215dc30f46278e1615cca5d85690efa255c4ae854912fd187e29a84dc8bfb3fcc198900e8bcf00ec01f95310b9b1b9426d45b38dae136a2cdc245086a4c62294cff7206e16bc81745078786384a050c08301a2028493c44a78b42463c40091da89431e144514417807600fc28e84dc87bb013c025864b0c7e0bba1cad49708e2217a1c5c43d2bfd0b7e0ba83252a410b4e049864c838f456c92e822c821704f49d140b7928e0752029c74d0ea60f32009c4cf0dcd004600880ab002602dc6a140118156004c6a180110b22355406b94631a05004e00980530b22004c05bc0cf2281014e02981b480b70aa41e840538026004402d80cf27a6055c37185a50b56017c09287f100a5016e00981570022033c02c83fb0dc2042c02f805304b64bfc26a8529002a02b2029d3eb1a1a035c6ee4013802202ac0098d9101ae518c68340138156004402d8d610202004c06793d2802702ac6b080110b4a16ac02f8d0701aa021c6c1928d03b235f42f2839500b202ac6c783eb1b2a014c02e80371afe36c40f280130f3221443fc9433016e088202dc011015601641fd85a50b4e16ac02d8d91038e189c02f804f00a2341c06a8d83251a07644d88db11389071e08281b580b20fec419405b802202ac02d85a50b56035c0718d071b06017c59e928d03822b6a085c023019e02b4008405f807216ac2d485b28023042c00880db01a2343405581b71b0500462e6838b038e2cd408580d10156033c02c83fb0b4a169c0ec81b5002217941ee8d431a0e364c6ca8d7f1b62363c1af84e31b16324c9e281c11a76349451f4011836a0b7c08580d10156033c008893f25fe341a008c1b50b9a07641c581c7166a02ac02d805f00ba033c02c82d307ba364c6bf8db11b1e0fac27184172906213c008942487bb07640ae83dd23c234aa1eec25b0c76191435993e506210b4e08580d10156350c0db8d02836b17340ec838b038e2cd416f810b01a202ac2f281b507ba1b5439f82d31b0d0f765ad8efa85a7169c6c98d951b621c6c5c441b58bca1b540ec873f038e2cd416981b507ba59340b2859b1aba0d6c6e643dd8daa1cfc2d285a7094e35646ad84a10a0e0f72253c6d50e7e17f42f341b58bca343c0da84a68bfb01641fd85a506b6370c6e5962d09c61c6c64a41c78daa1b840e385088bcf37ec1ad8dc88b9b042c06880dd015636440db8d1a8717042c06e838b1c86)) (q (ReplayFast.packedGroup 6 0x4fc07e832d0239324612a82a30625322e21b81b099071b9426a44158c8618ec244409788e250dc3e384148123024404b82ea928303c422284aa90a3052c4a040a588520fac23880a5082a21443dd4a2b85b6537a501c695268919de34a867683df07bc11849f193e228ac1eb8a0298af14bc29691352bf13136817846b1d4130ee7858ffd0592401a613c75b0c6e51ba612c52b26b12d8e1ea83d916c5146e21b851a977f03a403f4bb581b6037c06a8ea1036e39725d6c13f06b24c125d3d019216a16148594b839cee53ac7c34add809e094c03f4677819646ba143c287170519c633b86750ce22b725c7caef091e2b625c4c57b036e227a51ac497091a28d244eca511442123c517481b87b6276a3d2c7a5113901b6036881b21ed2e1e1ae8bad17850d761ae8bab09222e9a5c2cfd71fda1a647f74b45968a42fa5c1d05705123b425bdc0cb00ad2d165a28b7b08222db41eb8c9096f72d9c1eb8c7c968b2dec1eb8cbe85ef18e431882f6968700dc01a80311d592ade55b8bc717020f545794ab7968a2adc1ed8b42968b0f641eb8aac86c31c0c1b04b418592371a59ac01528b6060a444c31711112cb618e83c32045129e1d784a690f3237c25b845710f12c9e61581ce95f3117422f802e95c30c7c107439184ce0f641c849b988ba26e256dc6e709aa0fec02c4ab9a95e4d82558c78926f12abe039837c955717849334a61864a05d41d14a5986da1bf4390480784c6201a525c07b246925f612c825f06a125e6af184d684d309b41344971869a0c7c116495b81e254d2097c045025e10b4885494786b207744a3892e90bf2484626885f0ab221b2440c0dd28f118861d88620875b2d041d68aaa82df04040b7487d97b60bcc55e421f8f0e442205cc87d1102470c366400d84764b043e080b90016003410f413186b204c223fc43f08fe52f24aac74d0d0a199c3264953861e1b9a4a7c44d096500a6092802904190fe618783f891db0d6c08548558ab6256c4a7855511d9156e2ad88550aa223b2448c60b249521562af89548b6f1114256455b92d625f44bc87872a0a25c44a7910912c616dc44888551496254c2ad88ed0a9e25522dbc6510b6d293e38594ba949700c401b84530caa123c2364a3f919e46048f74a3dabc2537210ec3db043916de01a80370bc216da51cd35b21ed28de09f8359125e506c89949ed86b649fa42bc233046a01f4016841e8cf71c14208867b08ae12dc42b847490db248448a8c9e802f005c43649d9802e473a239c01708e5248e00b89229393005caf249b9802e4ada4dac0172675268e00b9254849b005c126499f802e55924cec0172971265e00b94c2931f005c9b6498d802e3c4a0bdc01702f5262e00b9328930b005c911497f802e48824bdc01724f5131600b84c4898f005c2634973802e47924b6c01723c514c600b853092cb005c5584961802e43924aec01721cd116600b8458861f005c1874957802e45fa4a8c017226d0a2e00b912a805f005c017407f802e01fa138c28b08d609c2145cebf08ca3af210ec21d126d0a1e14582871d5d252676a828920b1251655783db07b22d1204cc09908c124fe3a795a0926f458c8c09448926b0bb4a1749319572273a497c13f0255042e080810a925311a44f649258e8a463248bc651177d0cde32e83368a33061428c4763891e1d8a48ac54b18ad20d61eb8834801304ec004486f81fe21ba0b8c42902e1141e18e85068193116c0644071888201c211cc2392925243e0699414921b19cc570490981a249e244ac4bd11291b363a586cc920b09b4a9444938cea124a481c7472a7d2406376926491e71bac9a04119806e5132035c04f2811002607e8118800b119c00487b701460014007806a854b0a94a6a43ed88ce0fb2424c849077e0ef453846218f4243f418c93370c420e32477c70f26e9237632283a882ff005c0bf91b09187155c47f48bd897a148426b489f8c6218dc244489b878652d244ac051009a1484387850890eb442439891f490e70c0493b486f831e4ffa0b3c14b0316059a432c28b032624ba42fc92128de290a053c0d90342029a28cc0d30a31213e069890e909b05140cc88dd229921268ec89e288271f0c42680bb001e104a422c0fd285120e63288653170d20ce0a2832f06e5100e1f58429080520be0ac91fc905b00c4068879e903b032c34a83df23f1200e2258a4e87db03641f647f9886210e486a47f5806600c473147998ca21bec2878b2c83b719d44468859091e076a3b1c4530cea11d2315c62b198a1554535471d8e1e5802148c65704c60bcc148466582d20e4a30fc0270056060a283c3c10699118e94789c9286910860cd93fe870f0c841a9412d828204b2064c2790192026a1aec497091e2ed2193c01700fe329c12e873a8623199430585be851b035c23880be80e313dc437802b084101be1ac93fc80d700dc233843123f500f68df888480773c7c84782cf20c500e617995128033194c1ea9260802f383c00c801706ba01ac03783270fe21d74337830d122e24244b982f30032005c01c803d00374224761828d209d006600b803b1a020d740358039007a01bc3be877f184a0c4415b806f00e218741ae891712ca2494484897b12e617bc28340178076118c00b877d0f31005e01d835d0032006c03880170d1a1c4438e9204802f) (q (ReplayFast.packedGroup 6 0x41741978f8496572cac7ac432d86620cb41958f60999f3dbc83f832f20952cee6678cd719912cae809832f1fed2ca65ef849718352c965928b3b165619ec5944e2b8de2273a198d0511eea0cc48524df18092011c0218f149bb347d42278df09adb00cc01b80311cdd3246a3b92d91bb124d62ca8934909b0fec02c874f19220a8c12a80e927160834185921504ea1a4c970877105dd1fe66b6884c8bef17dc3fc90db0852435a714c1c31ad534a60248d289b27364c79c813f1ea1389e591902d206640bc75090131f2e0fac2358247027e47ea591c049008a3eda58dc6971646124458d4e1f889e1874a668079198d295e52b93db184535be9078d6e9c2718547094dd3846e08cc11d4dc18492374a6b8c96f19d11ede3db8ebc8fdb39fc75787ed1dc135b606f8d6c909b35b407180db1d411fd66b587f51ae240dc809824b1b811fd63fa8f588b37166c7c28ee1109a417270cc033006a00c47324e1385da46e429a4e11936258fc54440199c22123c5a48bf1161600645c94e11957a2f7c5a38b9100322c22707c491092e2f3a663c44121d91fe621587f88bef17c42fb85eb198d38361ab90a91f620d6c83743579c1a3e9c1ab8f9e9c1b0d641af90669c130d641af8ffa9c0f0d640854e038af230aa6fdc13d02923e9a0a7c087029d34fe2d48d3e94af17bc52b4df981ca022406683e529f137ce9c584ff22a536d60228db49be3186c30982592b0937a6070843926dd36e60228db89ab3037c6ac4dcf9b9e3d62699cd331ab1359e0a18d669bc70fec02c82af056a0a842df8ddda8a219326edc241048e3fca699c0e31a6509261248241048e140482947b79dba1a6476d400f806e14cc3db846b28ae003c8fd4dd38a02374a6ecc5ab0dcd140611b85010475374e121824b2099373e7a786991eb537268008699202d166e7d38f75216242bc828859b1d910fd61fa841c9b870164235896e8fdb052476d8e8b1d6a5384080835b26361fb24b7c0350b5e10d44b7482d905a253495f4dc1a062179c7cb4db98092011c7ce4db5808e010c77a4daf88ca31626cec0451b3924f6027824f00fd17f62fe832d065e3fd23facdaf0fea3b9c79c8e631ea224f47ad4daf81ae03847734d71891635ac68892db0f9e1ee46d78d711d2e2b7c7834daf9e1e2b7c7524d11891635ac6888ef29b5b51ac9508e829b4f06fc7eb4da5837e1422002c46728e600143db85f3108210126d1c63904ea09b4a714d9d80863bca6cdc245047e41026abc6971aae32ce6598c18858310c41604d93828a050c09d8f9493db27b47b74bbf80962efa6c6c0cf1ad6012c03f43ed9fae3b0c1f690949afb013c03f4d7786be4fea1a9c35306aa1b940b084db12f2532c03f4d758af21e4a4f6d07f1f4627b48304d7381a2037478e4d718872092c2f34d6f9a4a468a6b6cd6d01b2038475f4d6d9d2a03748034d4b9a963c140688e949ad735ac6b680dd01ae394a6b6cea101a23c2a6b5c0d901c2034c72e4d69a3ce1222688c043006639e47cd8f9529320514688493d95be10e4022813f049624f26b3c149027a3cea6b2c04b01ca01fa6b1c58321993566952929f1e3932ce2f48cb29aaf31042f78c3e823f050c08f81d49aab160484c4d4b81b2034c72b49c39eca3dac7b68d4b1385354e22785349aa3160c84e4d4b9eca0b3c77545199e4240347b885191fad351e5ea854d1809107e22483ef0716180c20f493b9c961bbc49d4d4590fa29fa564c2f315913506a37857a92332464179890a840b1b5cae88205061d34f636c84492ada265c1f7840724161772049c04b012634de0f4830e9a6b123c5f34d1d848e494c17a4b8f9eea347479e4acf8d2e2b3c5c78ad29a6703547854d319a6229fc2478a809a631a5c179887d091e2afa697c051087a01fa24ac49509322f52695c14303a934a60218ef89a4f035406d8e529a4b484c20e83f787ee136a0a7c0bb129a053a691c74f291204da68fca8705e62b12266c4cd2b3934767a38a371f01346e16382cb1dd1345e0aa8136946f040451b4acd875a2b32688c8250f6d343e29a84df079649f496d44f7888213dc686c1550a69342e01b91fa9a131d3c31e86350e9a1e443c987310d711f1ea0e86b888e30d04009417188e250dc3e38170891b03743cf8533129a1edca35848d014534161a186e6847734146848249047641a2684cd0520be08fc8404d05847a092c12390629a0741ac11d9082904b092cabc482384860d64a108823104a1f4c88d93f90255340609d835900de506c1b94a6194c206bc921802e988330c424b849118810036164800c99f7395c775818d1dfd33d6451866f0625118e7b48f6f1ec239cc7778f470512118a670cce108d2119476f4ced8efa1c2c45186311999338686c846b1dc533360dc877a94d33c842389096898b07c426249498486091c827401b803647ac4a449fd913a28d450349fb863a2804666857313ef15a44faca69141927ce2b989e1941e28642a48a0c93bf27cc4fc89fd13ea27dc4fd84910cf527764ef89e10a8e277266fca1919bb283c669c553140d33364f783d71435332e09b81ce99770c7450046cf83061b3c01748cf867a44ba3abc1ab1d4d12ee0c88f5c871b0ed413286610eae0e3223cc411119e12ec23c4ca78aa2153451146c184ca1b0264ad2492331276602589d89927) (ReplayFast.packedGroup 6 0x47c14e82b11bb9047e8d1840b004e00ac2b982db06520f040c18297023e373c8a4901305fe3e5a08fc29706521fe417e89fb023e3e0217ecf41033a2e3a16dc2db079a0e7414b82fd1b9e45248098f9716560bfe680902485fb2c8c70c8be91c5a335c66785f30be217849c68c2d0a923022162c2690e6214b469291a3036a0eac3b9877500d61df429787270e6a14ac3a7850b0b9a136c6b688c7096a1304261813705fa070c14b8d71058a0a741588eaa85fb468c1d5874f2b1a026417e8e27058b0d4416242fd85b635b43fc8dcf229236743fa913f1ae234448d48e6d1b921f6403742c5858a30fc58d86f315fe2ca44e783170e8a235c31392470e122fea162c59b17d217845ec8c2d0aa63052159c3511b350ab615b8edf1db90a7e0da82b3053e1934a1e94511c5d0a9e61f835d159e099c4928b28852f28747a086991d61084643685571a8d01ae134877d0a5e1c9c39a852d0a561cc438c82810e9e1a5ca0e84190eea1dcc10884cf09a6328c15682a704aa3b74a59829719220fd45df8d8d0b562cdc9e8806b06520484912807f1bf60bfc59f8db9014a33cc76d8059006e3b4c9f8824b0292455a156c2690e621cd4393877d283a1dd43b98211194614bc296874f0d2e0b14077829b055a01ac03f82fd082e4f048c18109133e193220bcc2b0ee61dd439a84170dc627041a68eea882f1c9c3a79183021250f46919225082d0b1613487310e6a1c9c3be941d0eea1dcc1088ca3193615cc134852b0e621cd4393877d283a1dd43b982111946552426986970a5a106429782810e9e460c00981091a46489418f87ed2a9a0b1431c82d71d6a073a3f6c24f127a0bfc4b842c58ee61dd434b806b283a0bc4285842307f23bd459d8ed31c52563406386711df231a44f3869f1fba22d43f687a3058938a67698e2913ce3be661f85e1182a125c5ec4ef5849e07ba651c4d30d2e14ac29684190a5e1d3c28582a305560a64154847107ea01ac3718b370a9a04846fd85e50ae6328a6d4cda91b862872651c9a927962cec6e18ca29bf706fc0e4896c8a9b44d46cd42118ee61dd4134852b0a5a50743be87270e6a1cc43a7850b036a37ec2a682552bae51442e688c70b9a136c1a784c108c20094108454d9a4a468c3b9869708321d3c77a85730a993bd60da829b055a50f4a09454d9d5a15326fdc1b50a5a0a8c15582990c9a51442e688c70b9a136c1a884c10132366e7b183cc993718cc32282be8fdb03643f649e79b723b4c6cd8c9b13ce2d0e80d81ab1d41279e5a18dfb0a661f9c48a81dc8a9b0d5450e832d164a27942a689e69b5336a47204dc38d2e12a4008898d1b5230fc9cc81491a0d36a60088cf91b5237ec6e1447188e2460a779d3470b992cee34b8b3a84d31a5c134858b25d21e5a777cfeb032e430a775c12500aa008c066958c9dd3395c4ef4283943a2774141909a9aaf5754a374c77aa9a1074016822c9677287470689de91732cec6ab8e0d117130fe61f8c77187e123c62c4edf8c66191415e4edd82b6042496b80129da73b740d081a31da53b7675281ab203d3b6e4ed8a0107aa27ba764cec9034606747be4ec9a03e06a47ad4ebd8c6e4902757c6312b4d39761878e5c9d5b3abc75681a90356398a757c1a3033a06847354ead9d32069c7a94c638bde17a463142698e9e1a5c2c5876f04d2056c7568125021205943cb4eada8561e5a134c58b05da1dcc3a781b504d2364e15a953492eb1a5c4ba4d6794ae28d651a819d03163d2251acdcf03223f221fad20f07e90b6e6b38d9284d306d434b858b05da1dcc3b78eaf111e19bc49c8a351d6a3af490785351a4a01e48d1920d0bba0b6c75692d304d10b6e75e876f0ee63abc9078d250bba1a5c2c581b5111e19bc75a8a3505da24e465382db2b193af63b78773036a3abc447866f1d6a28d42c582ed12721a5c3a786c91d7a47d48b8829d1d7f193404ad58d0ae60252756c66f036a1dcc3a784db098212fcac68ead0cde1ff415d925b04e6033275eceaf111e19bc34b858b0d921dbc3b981b51d6a0bb449c857314ae3ac44fa4e09a05238247cd4eb58e9e4b742b995b2946b06d43b7874f02aa043a50ec697113a28d42488a1c9d633a9c7ad8ea5031a3f224bac97527353abe2c5911e84d319b413482ba9d5b0a74755d55d0c99108e22084229c4f0a749184d718ff2389c8034cc982b6460a653d26f25da14d2651cdb1136233246538ca29a0f01640d084651ae1029602c8db11a0e36446c780a519cd3aa6045944087eb1d3caa691a307ea174a753c19d034239d273bc6991e8138b67168b089cdf069c74a4e65834e3a92564cac9151931fe3398c7e9cbb48ec0174e57a19642c41ac8fb8988300941184b03968e2d3c2a98b5896032d1c5a7854716992bfe5a38497169d20e61d583970b9a43ac70683fb10722c0c5808c4115fd39265f5848f17b1391ea468fa09c7f0acca4a4e359e36422ca1b8fd28ffb18dc3fe4e2f88c2130426d4e2d962e1534586401980322b3a620c5e112752e6e5ce85e11735307e6208c1897d3307c5fc8be90cf6301a1fcc3f9005d326e21a842f21a52cee6598b3b0bde17a42a48ca28a531cc46a942c58a52161c64d4283a1960b1c83b40a185060b1405045fd8bfa3d347a8832b1ea50cc6695914f262d0cb619683311ef60cbc82b4cd7a162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29120f5c06300ea14bc296870b0e9e50c4666896519da06e431886410c7e1a3415d809b03d6185c2dd820b0b9a366a0f5c73b052e0d140f58d9a85630844158432d833a068c0c58f4485a70cfc90a42b19242287c42f42a7a44e332200bc579002d0a0e96a8350805304fc19640178b16167c01480170eea0bb488e8023294e49dc49c8d17039d08ee0d182b08133065c0d58e808053162c0144095834606847684093813240da014c093012a00a2102c13d001d00a60ad859f05da0acc4da8529234600a409084d30d2e24d431387971bb24e4c4e3877514ae3b4c50e8e5713dd02660d08ee0812b00a4049815b0a52134c1a585c1068e167c1768939068214d403482b3136a04842678697126a005c3a78e13012a1dc41f281370dce2734a0093cb1b51025634b80170b3e384c014809302b614a4269834b0b820d1c2cf82ed12720d0429a8069056626d48d18121099e1a5c49a874f0a161dbc2b986e70b5637eca00823127962cec11d8dc28127162c049405f80be06840ce8e66812715cc04987730ede1dd42cf802925f61a5c49a80170f2e1a5c70982b305da3ab43b094b50c72387c1a99523228a17644ba8282812715cc0da87730ede167c01492fb0d2e24d400b87971c261d641e18eb501321b242948e1f02aa06d43b987750e9e073c04a84db0b86024c8f48204812b1dd40e787730ede1d3c04a92e105a634f204cc74f1ade06d434b80991ace27d204ccdd9099a45c2014c6970b3e24d404c84cf02b60494083912509a6005c3a7858b0ede0acc2948cc90052170415389bd143a25d472046278b324bea04cc58b01310a9e2cf92fa8133167c176893901021a5c3cb82b3126a005c04c8ead296a287410a82a681331a5c2cf8797036a0bb449c87730ede1dd400b874f07921d6404c844725c214d41ce839b02aa3afa04cc1b50b9a136c26084bf013217f613d83a92b8a09f41874099873e026432645f18be20d3a2fdcf410d3228d22f9ca13141a282433d8a0a8be32b841aa45ad8ae608422cfc52b0b3d168e4dc946e8b3f1df42cdc5730a8708444f044178c8a167a20ac9d305e6276a1d7c2f313a50dae0c88fc486670d3c1aa86e31c7d0cb61ad800c85ff33cc6c542fd808a34a216dc03700621eda166c22d29350b169078c77234509266e082492086091484042b380fa4c2a158c1a103163a1a156c01306823322153c32d13c50a7e50b8f3513c50a760d38ea0852f06d492584ff040639741e6832525c109a69f98d89032e3582040c161166214d2035c30f09b5005e2bc801680772cdc20a4019834239ca00bc74f0d2e142c13487190e6214ac39a87270efa005c2d685a509fe4c74336924b09a6484c20392e1040612a48d1831500d61dd43b98297127206bc0d98063019e039c076857324ba464c59d829f163600ec5308018807749745678df1047607cc1d5829d0c9a11441f88081092a21545948aff0e8a194c3788e2b11b2235c46891c110320ccc1b585330f521f0441f803b0d3238ec724403b99f600ec71a80bb0bf60b342d1429f8d2e12a40d98e0d16050a5e3b9806b04d21c9c00b85a50e9e1cc427f92e1080e134c925877d0a5a14ac14f8a1d052e3ab416292c30a86026214bcde3079a0e7414b429f8ee61dd41348731002e13fc90991a30a561a5c25487270b4a1d3c97084d30cda1df4297852d19be0a7c75692c3287a15cc1f8429f8e6213fc925866d0b4a1df439a874f1bc60f346918e6d11660d5c5814207875e0ef45d1411f9ede063c7ea406b84d214ac34b8731002e13fc269924b263a1df4a0e884d2966047a01eccd31431005e134877d0a5e1c9c39a852d0a561cc43a7806b0eea1dcc00b8939035e296c0d9807500c6039c0768573007a0ab4238892b011304844b6403da4ba1d3c28581b51a4a468c119808907f64b8401e82b725b248cc6348b3b053e30fc1ae8b2915fe0edc49d86991c8d00f60da92e107f608cc28583ab040e0f0414f8c3f06ba2b3c594803d15fd0a7e7068b59169e15245a6420798d20eac1e68207163630fc5948e2b1276236434c85e1111a2fac37c8bd8840f4b641198e0d1072081c66b4089836a497428585cd09b62cec044897f069e00647068eef040f2fa42f08b528113022492e867107560a7415883a90c9a11441538e0d1601022615982b6802f09a400b852b2915017e7378f4e802f01ac134852f0e4e14b43a7805f01120ab414f86330c8a0ae499094631382563402a8017040e02a400a429f8e9e1c9c156852f2306004c084831d1a4615cca31955b2b19022602f806b04d21df439387350a5a14ac398874f036a047c04492e105b615cc69291a30ee61d3c14f87730eea0d54a318a1d1636497476485fd22de1a640ce89c285b709a43a7850b0a561cd43be805f023e1cc42968d2523461dcc2b9829f06aa0cb45928b0f0a922c32044c2690a561df4035877500be047c29687730a5e173426d84c1098604dc9148ea92b8a56347018d65011237e4113802e858b39dc764411f9d5a337a02fc77500d609a43be852f0e4e1d3c08f84710c661b8c322854d02420d2c15d805f1de204dcac6411f8ee609a4393852d0e621d3c0da811f056a0a846f1864d287a173426d88c70982118208fc2690a5a34940da87730eea01ac3be852f0e4e1cd429587310e9e142c16292e11a46) (ReplayFast.packedGroup 6 0x5e2bc85730d2e1fd400b80810b4a2cdc2cd85a50b4e295c72640818d2e1fd400a80170d920b4438887770102005c2b4836a810302042698015020a056c092834b0b8215a400a87f5010206bc0ad8105024a50fc34b8471037e005c285859f078e150a168c081099e1d3c37382ad0ad2020426784d30d2e1fd4238801502b6005c3a782ed056614d46a9920f038a06bca5d877b0c6219048818343057e0c3416882711aa232cc85043438686324245ac46908ca3a72459c3b3076e2a3a453cfbb20f20d6c85946c9838a15a48bb86c890db111c42fc38b28a21222040c7f50ad2005417692c90101166e22794cc810315a400a81c5002e0054040859b0ae6187c88488a30c621dec36b8a650b6502062b487f5002a005c0e2857310be02049bb854290bf005c00a81c522ee06fc3fa85790d2e15cc0d784710d2e1b242858543221249ac2cfce13099a0b440d0859e90ab068c7bf41a9835240823fac52b0fe921368488fa520ca35dc7b8449989221264931483f83323b0a41cc16525b91fe681c8ee303323e1a3fac70b002e00540e2877b0c62228c2cd477183520cb40c88fc289771dc425d818b1e951fb60f6822c828b04ec0a28fa88d1b1a3485047bf9b2e062c6bc47b7833a062c0d08e608ef3037c6934771833a12ee25d8fca8e8b069c0d48e868d2706340c78ed4834b3d240d28e8e8d1b41942e390968cf71a6486846719ab234ca336d09d20f242cc7dd8f3301aa04fc006462786be0d6c85646179a6a2f52306c547153d1826168818b170900562b48573002a005c1b5c75f0a850c9e0778326852f062c0d08e8e82ab0494083854c802b0a5c00a869708e20dac2bc85730ad205522fdc1a11d1516ee9ca81ce82ab056c29a920f084e354c15982ed09a6005c3a786971c26329c95182a9055613fca5d869307ca228c36a93951272055451588b920f63fbc7de8ee521c242dc81f823d28a50a5e2b4859b06d6005400b88a30cde4424613815b0a6a483c34b84710af20a5c0db81cd24ee056c6a98b8505a2062c26693950566142c951859f8d2e24a44ba8ee8852f0dac00a8017272a1a5c23882b305da0a5a266cec31dca1a647714297852e1d3c15689390eee073a1fac06900ca14d20aac2b31c26329c15582990d260f9417783f5039e08c40aa94e686632e14168833108c311847b8436b8ad2005415982ed0d2e005c1b5857319ea150a1b5c569002e0dac6138697002a11c44518631099a442470f8b8505a2062c4fa44cd899a111c2d98ccc86d715a400a869708e20dac36b8979099a1c4400b86c9170a0b440c589f2899b163497b447188961624231ca4b0a6911867c486991f0d0dae2b48573002a0bb400b836b0ef206d43a781b907c60f3c6c983afaafa27821b5c0170ef618fc1584353868e1cea00ac01502b61c2c3a7836b002a14ac38580170e9e0d4a1b5d1b108e10d4e0ad84710c66190c2f941eb83d60dac7ac433faabe4282162c6e70e760ce488942978d2e169c2d2960d18e90a0e31f854484e31a5c68f8ff90a8e3512074c0e9064d07ae0ce818b1e8d030e81c8f87030a3fb204ec63f28dd00562b985790a5e14b4295870b002a027405981eb0e6e2b7406181b9039a072c1f18779079e0f241948697002e52ec18584a91a4a44242ee861704b209c423182830d2e52ec18584a913ba0ebc4f64283833a0daa138c697061627f46988f408187005406141eb816614ac34b80170af212a438594bb0a5e14b43a7850b0e76254449c954d01860f8c18583c9170a0b4463a833906f24b8403f891903d609c43df8f708187005c385877b0c6219044518020813b005438580170d2e01d404e81cd0ef645dc32080c32c42442401040c38e161dec31880c3021f228c1e740c38e161dec32083a524ea444a04ec075002a14ac34b80170af212a438594bb0a5a1d3c04e9623018606e41f1877906160f3c07c80b1004e0094a1e9467285a19ac92640c38a5e1c2c3a7877b0c82030c19f409d80ea00542958697002e15e425485730e1652ec285810f03720c2c16280f9013a07ae34b94bb061612a41a982d1170a17ec0c28b82821f1c2c3bd86410506030e6768021874a0f3a00ac70b002e52ec2bc852f0a5a00540258c2b039a1dec3188641004201fc193898b0576096439d4021802e15e48bb870b0ef6190431894bb1856012c34b852f00ea03a406182bb004258842dd820300d50086890873a802b167c0f5852f0a5a15cc14b852b002e15e40878779002a1834010897d29f61734a2882b08043005c1f184cc802b2b7434b89b500fe005492680210cda11842f9c8a30561043e29780170e16043a2eccf71030a3f5a2cfc1eb0a5624e214bc52b002e1c2c39d89390af214bc296828307c60a5c1bc84cda4be0f321a9ca1d0be50b46894900c852f01fc00a9113004253ec23082b085071c2c297810f8e9e1dec0e7863b021d07ae34b82972c46005c0f585730e1652ec2bc874f06a60f8c3bc925f0e6e01d429683ab0d2e0f3469282d12c424934304828285a314ac34b962300c612a42858603245e4b842038997015203e4178821113be277465d82d11242291a1a9c52f0e161d3c19fc10f039d0a5e00b870b0e7601d429585790ae652ec297874f0a16229ca2a9113058a4c74a7d8671036a1b9c25a8211124228ec5168a4711aa)) (q (ReplayFast.packedGroup 6 0x262a459c84914322a3c1dc8b16876b0ed44598a79077e2e8a1daca0113a60ed450c4b8baba61c5a5bac07b271d2b2e5ba85810b0643024aec17d12b92ad655a933915952e168678581205500f601e8b838aae57b25c0d0df207a15fc81c4975875a25d478485810b0643225bbcc1b150e0efc507414f81a6053a5bad01d0afe406a44bc89702d62d625b1cd3919412d8660292b118352d0e59d8c188763306c5cc83b1161d0c961928bc4967f18dc31f86ba957f152c2ab8abe96772d3c0c08b9896632ddc0c08bc0965730c45e5818117152ca65cf816918152c96602855118352c8e6188b5506da2c4a583cac5161e3074ad68b9896072f1c0c08b809603280450b81fb13dd2bfe2528b97169a07ec6064afb8aae152c6554325864a331257ccc610a9e328257acc61013e2a8a502ccc3178607ec5be49f994aa27e40fd8a0495cf152c2aa8c52901b2b9c163c80d058e0b2c72a480d901a396a573cae1031a2b9657282c705963bf2572cf0305923f32570cd1b1ece0b247764ad195ae2d8c5d84acf80b211ac2328cf890bb18ec319885d0d691da6343951c8c431da446f90fd0f422b3c5688621071a29ca568cb2f26962a82567cb0717892b36227844b0d712afe6568b751961089e172868b0456089c8d74a9f889652fa53ec44f08961af253bc059086a10a471b4a658c76169431985ab2c3656ec35c4a61973e06045aa439b96920db4585432583f62dfa074c0e913b21aea191c323064a0e6c4d14a5f87be0c2a523c3cf148b0c14183807e94772f545078be7158a2c3c5438c1308a65442515cbc515e252845bf498b86f201fa4bacb49157e52845c94779973e0f6456346c986360c6457d451f93162bc2138c69704e2147c2d385a500b20fec51593830a421b243d687791b2a22d43fa47798b4a169c52b87788a470d6c5b0451f8aea15dc27884f30a461d3451582710d2e142c28f8521055a4e0c3ca9109114653b431887ad1476175c4ba4a3b8d2e307c2488e4f187d273e4e78f76946b33845ea49fda80e30724bad0e11dc640e47c3819912e903a602580e88a4715b42a1449193fa148c2488c44945b14843ca4a2b8d2e09c422585750831287e197904e93fb125c29149f38fae0f2a4f6c6172139279e8418fa51ee2340484840978856025a4f0cf831db206347f449df9fce3b5c0c68f8092230eb44888acc93bb091c68149cf83323b3241fc83f1ee126460c68b8488270f2c20987d8931f04049e7498b998a2f145978991197925562eb89749263120c4c548398ce624c206ec42b01b920ce0718bb4826304f4098482f820e20ba121c2431065200e09d9322882f18ec20b46018cce180233dc5a712a916562ca8802872b195452f40dd81ba0e5231ac753131d148e63e848f18c10cc633d90cc84e313cc13888390ada150c3a6892d055909c629192f10a46518c1388839066212ec2b689e0866318d4290851f097a20e429182710d2e442445184db056a53cc03a9269066124a61e392768c6b1a5c291844b0aea4c0a291c56d0a86148c41c874d125a18d23bcce41125233f2291c9cf107209c434b851f298a148c2b681e100ea039c2a185210a3e148c25e86972212228c26d92690c620e2c436877908c2287468784f309ea175c4ba8fb8939f15dc138852110720a742b6850b0a86442450b8a1b138f393c5084945928a2b4c2a78ae4928b15542a58ad0924303d425843af89ea073a138c1c30ada20e4138854311460ad4a8f42718aea20e41d788a30c661d34138863589e60ab2138c51f10720ebc88484bd09b6102c34b84a9114619bc31889450c3e0e648b58270875f148429184bd10721a5c27983af226a18d42d385a5124252a21d7c1af075d251684e89451439270e8488fa506b2420a42bc5d110ad262e075960a8a031d341e28500907314844c545019072060a124c5010491262e34b898a933f1d4c92b498b8aee1e52491c753073a248c373497d9ca6069c77349719cf20a247c8400380064f3a0b7c08702dd20361648eb28ce3160c40646098116529c1e281828663182433883308c6b0d2c15692270c6a1924b1849658dbe1b8c15649459d86069c7b848ad8d2a56aca6e424dab5609322dac8ad0b6924f66ed8ff10486400230ec61d0c2601d4129932701990f564a2893d179a0f545c6493d928a2bd23dbc19d0f6d24ee53e818114ed1fd663187f48d6345d48bc86b08c0b0e2c30289a6926b18c431c82e6916b22d4626420984124c72495cdc920251dc62ab854b15cd0cb64958771065a065c79f492b8ee20cb47a94095812a2d0a30bce0f0c2d085612a8214924b2be4a37492191b250342a38c070bc2302246ccbd70bc22f6246bc98d1b29235602a81ce8f6f0684738429d8f6e0a7474081a71e7d0a760ca81911cc5006600c829d1eb1116e22d94a28033067400c48d18356065c74148b9950e2e64aec8b4e8d3f4cd434f48a78ca2195c54442158be208523a2c1910e89215601280ac8feb31b463347f3820a060a3bcc4cd032a2e12388c0f50b2e582a364c44f179117662ec900c8cdb0f3c1e682af06a106a60d488551eb906a60ce81a88b3f035c0718f208b37229c33644719d4e39947ad44638896118a1b5c0db01ba42721a1c0db1ae50b463f983cc81031de46a54017891e282200ac0150fea005c964856905d9) (ReplayFast.packedGroup 6 0x19dc1198ab7084742447da8f2d215a00a483943f792720bb49789383013a06bc0db815f0ae615c41fb852908462cfca374485a0da42148518fab00523c92230c05711a5108e395893900c64bc49c1815f2c46108c22cc4bf0ea2168c8c1442390ca0fe630b8c1687ef13841fb8793188a51ba1fbc4e1097e1cec35e86d90e1a0e8c21183f709a651bc141863708a23af431585d087ef0e8c432834f113a2e1c1d88b4513c10cc622c83f885a732e465f424d8dae151204eca5b0139080e1989090821f11844c884cc813b15349c181af036e4bc410182d3013a3424087857b097e0a0a087c1b705ca013c0d7916d0d2a22b4064925d05d60fdc1e481ed08360c3c4cb930e813b4e0c0db82e5009e015c0d7810f0af61d4404e824c821f4e0c0db805722da1a5492e810e85a706dc0d7854d0bae4e0c0af84cf050615ec16988ad0cb6331a141c2e5009e015c3a8828304990b4e02b857b115a12142f94203836e06bc2a685d72706080c169961905da196e68487270559175e8d885d3807615ea169d2f10406134c2a69383075606bc0af850b05a615ec3a891b1055a133c36c85450c6e11443258b3f0752174460c8d53220633846308c5d1c9e31622e8c8a30dea1cac881857f156e31e48b988e30cb62e34377883914a216ce2ac8c5c85a715c4101854312720bb40db803b035e15c42a693830e9a442425088a3055a283c31c866f0db21c3439583a9156e327468f940d211d080e978854d270606bc0db815f04065864294807700ea0bb439381b50b6615ec692946f097e231c228863f08ba311426d85d708161e4c507823322e20b4c1e28ab72a8220345718ad915e62bb4577940515a516ce3938d090ae216cc6ba868929ae2e7c01045b38eb216cc1198a0f194e251457c85cd87b62d3a1fbd517134e0fda2d9d4450d1e55c424287ed0ba5080e978854d035e06cc2d9857b270624e403b807500c60bb4a3784bf184e18dc325845f08ba136c01093470576080c105943b005e446408a45b3a5e215349c181af036e15c449c806305da328c2a19109114612844368b8909b617346108a0f0b661cecb1085d1156e329e4a2880d2a81328e31888a30a851b5e3a886370c7e54d22a6d2f1270606bc0db86d719461d3c0af96190ede018c17682ad12ca33b44b681210a99328e2b9801519561c2c97b8a7d194d1b5e2b980150dae328c655c871194f294464ecc9d0a9e317236bc6d70e1648aa651c0152c320bb4676878319822944650c55119390346068930490cb21948594c7d8c2e4a12289c5130a1a2ffa63bc30f09ad30864c283a894af295c61095af186131b676f8d05056d31a637186e115b508261c582091a5d319e03d807309612196771909d1f0e43144328fec98c71b5439f486f810e203a432c86f24e22192626c6890c0e35a2622c6370c7e1ae261fc68928d24eb261dc44915b930b63b08792983f194c928472d8e5a1b9a604ceaf29ad2e7e31c86410d7125ae0188b9f12d524be07f949d2ad11aae35584a8877b0d6449743bb98360ef41dd47f381161fca539c5ef23ed0efe63c8764877b306c1de83bf14e518ae3158a7b98120efc1db8a7a98132a841d98bc494eb2a8c53a83d714f52eee11d8bcc96e727e460c4b63993e323c5e28b7f02d705a40b549f993f20c945b18551177607ec5b94bcd9d3206547e1465b978a317c578865b196d2a4e0d0902093af2eac63081fb16bd22c64fc8c188c57294ca5589d68aff18ac63043bb93d20eec4eb4215abae085212ac1410afd07a612a95d72c1e451418681e92a050fce1f993ac8aff05347ca42c997962f342c1857f1e1a0b247ff460d952618344584b9f9d262e7c75246d38da61cfa5fdc6d709a91386270946e97d712fc0474be9824224924aac5df12a91d5e0d18756979735545e59006979b30ec6aa858120ea0b247984bcb8afe4022392c7250dcd2f2625f84d6974b03c49644b9b973615fc2c09024973f171c74f4817902e4e225cdd0c90b06409a5cac22b05d123369aa93ad0d71093e380870316d900f6127803d180a2f542a78a0e895f19cc257853c914b2fdc6028b99183a304c5438bd5182e11542d08265114900f64ae824f007a1d8425f92e90c6e199c2a281631732307460b8a870ce609944668b4e849f093c4ae897495972cb4553c1c528f50ee654483b91421093e01e824f12eb25d42a38555141925d65e9854b140d093e1278ba525d22a448d687f115960ecc50d424fa5d22a9c3af91ad0f0a2b2c1278b9515060ecc505424f8ebe1e143b0864f0c6252d41278b91173e56d4471888d269a2e6c38681db22d1093e380875f0f0a2b2c3b0864f0c7218dc31894b50e9a15c425f946f243612a40b181c503862f241c5897505d60bbc178824f062601dc205802d04621c342eb92e30bbe155450a89fb0d612f2653f83b3140d2a9e9748aa7160a2f0c9448aca954f4ba45e18aa70ec12b2e2b884a915952a9e31b8571097e51bc25484d702ee07140e181250c2a015c5e48a7113c62c245898b1b154e4a2c4034bc9a5122b2a5e3d621129d2f0e3338760978315c42544bbf87ae27ba5dac4a917012ec632c86be945f306c50783bd161d1b065d886610d8219fc61e8559145d2ec654a855913ad2e36526855918b12a3e0c59020807b00f460d8a0f14f315645ea498b86f6))) (q (q (ReplayFast.packedGroup 6 0xfd4159809d09461de43a686670af6118c1e2830908e60c8ca904463813a00fc1df84850152128c3bc87ad0af61d3417683f5056621941e483090192032c14e876d09a6056c267834b0682048401d89b50dce118c19848658756306418083c7160d1de63d68778907312145b047bf8d0a1c5a251c485077e02a401f809d0946199c3df857b0d122b3429a815b05391efe17680b309461d3417681650e4f523c2ebc6890af5128e3c88a7d0a6a056c2eb4485877e00fc04e848509c21e4426682a70c4912161df803f05da0acc04e84850f5a128c3bc83c507861c9c184815b0f1b0b7c09244a3877e00fc24287ad0ae21d4405482ed07ea0acc04e8779184e1c9c35291b1055a128c18083e70f19128e36c946f0c960f24184834b0242249425181f08f1b199c18083c729be23523bcc7911d21121604e803f05da0efc0548571252a1214393cd570539175e3c884ba890b056c242946e8a5309dcae644a384561c5a1dfc3bf02fa0e8a231d5470e2d0efe01f8b4285a7449c3ed42bf82b62b3429a40a9941e00fc05482ed013a0afc169803f0f290b4e74888a30cde02ca15fc03f01520bb404e82bf0f2a118c964857b0386228cabe889f059b056c66342bf807e0bb404e85712c161e5415f40a9807e30640548a5514a2294c3398653059a5294153817d250e290a166c0a9007e22c2153ca2f2a722dda054c09d007e0fd4176878d01522c940be817f054d02a6054803f16e502a601f878d05da02742b8960b015200fc176809d057f4b242eb40a99d221efc05442a79d2202a636b946e807f02a400a870b054e1df4a5d8c171c8a1fc41e983e30756283c2b9857917ce30145fb8b99158a115c25b803e854f02a42b98b608153283c60e83bf09420afc05483bf05a602741538e9117d649dca7580b3296202c42bd84a30d7a009c294889e854f14b429787310e4e0b3414e84cf054e1cae32186ffa3620ac2153c753054d0b365f5927729d602cca5880b10af601d48b68485004e009416695fa857f084415f852d0152145c1df86690ea60b4c2b884bf236251bc31f95830e56182c9978cc91de50afe2a182d3013a0afa054c0a909420efa294c6072a2d02a60548542830b3dfc81081851fc9116638086ff191902a61df82d301520c1e3c28c26815315c41df82d3013a02a453d8beb079e2eea054d46f08ba46c425f852d0ea20afc748877901521b5a15fd46f0c7e192c31b91b1097e14b429787510e621c9c1838459055a460c6829321057d0c1e14e832d1bc6136a054c30700c64b44054951d0d7a265c294477987620f34266476b9a3e305a391d1cd2019168e1e2928289d322e460b43bf874614b4169809d0ea212fc1df8c2709c21cc439391b128de0ab431f829d09b6378c5f543bf85a615c43c983bf09d22ddc51785170c4913a62b88c7907a61dac46f87a10f26027426684e91836198428b8beb1d2113a61e783cd1836392c5c684bb09a648ba1dfc4e918360efc1d5928316ed0efe04e850b077e2fda274c09d0a162fdc60d85a3077f307c63c8701077e1afc47086c310d213a409395511d211be6339926c8cc316cc7158559163d124646f90fd032e1c8a169ca0f183a0b4c2508b6102fa1244312cc1b0b470edc5cc449182fa2e642b8816309222f9c5fb8c1b150e198413287010cfe47bc35f88df0d8a5582248c17d0ae20b4c0e181c502c6472c5f38bf7158a2adc20cc5a328910b4e16983a28727328466042d3982e05f45cc86250ae21d44296809d07260bc420c862b0df202f424880950032134c9c382ad10ea50ac386872b15ea0b4c77046f9849e0efc471888d0deb2f9c37c8bd48727189430b8c1d07262fda30bc3ab07664ba454343938e0215c43a8852d038607140b183bf220e237c87e8ac500ae0b943ad8761009e1cc4393817b118e0ab418a8d250726485c3168617182a4c345f3465b95263b52312c17d1732306c0be8163183a27f4312462b81de4b222f9c3cd079e0c7c10083508baf55f42698a348ba3022c28094a68b4743fc1c845298c764cba266ca8f1fc90cee8ba937f0e022db2141ca2b1989043e99089b8813b4bec04e87350e6e296c9c186bd0a9a06e449c80e725e24e0c52d809d0e6e1cbc39a81af050615ec01d810e858b1b94610410f8d7a150c60b874d0ebe0ab40878a0e850706bc39b87352706296c49c807525e21cbc25f8283058a0cec37188dc8677489c88942c58e6e1cd435e82c5017a388c63a8778858b1cdc39a8c27097e1d4439782c4850712fc9c1893901ce0a0a162c8c722260b1455b833b217a0adc5bb409d83720272242cb3f0a523112211ced92122036c211402981aa00a21fbc24710dd0e968ad80c4874730142a78bd4813b296c04e41ff9fc23de40c68ece813b02740d781b70366057c49c938300ee01d406782ed07ee0e8c294872b099a1fc44388b3f03fe11842bd8c4d0946474c31c83a50c561212266c4cd0a9b005460b44cd92720e8c0af852907ee033c9789383013a06bc0db81b30af61d7c23784cd16ee3af415844cda17a429c7f28faf175a3ca21d1c93905da0e8c00a8e45182d0e8e1fb893905da4e0c04e81af07461fc462282b0874706cc0db81af013a4e0c49c8075019e0bb41fb857b074635d4880876125d252d432788a4890b2adc900848487471cec36c870d0746) (ReplayFast.packedGroup 6 0x237c87e83b7079a1b24188838f217a06e4547436587ae2d32188c78b15fd0a9e22b84b72892237c8c4853d0622058c0c881951eaa0a9c74d436187b21062094c24f0ad204a46008129049e157c2a88bf4825304a461c824f06e204a60948c33049e0d840948ba318fe157c380845e82530d840948365074630c42a88bbd18e20edc33f94a50cbe314a1d1cc7f08b2194c1db8551074647bca5288e319522164208876318a90e8e380848518e504a61b08129173a0d941d1855117790e8e33c917d11c621641d184110aa21d8c5d443a38aa22eca1b2c55f049d04a61b0824f0e32156c2af83bf076e1c0463f86530aa20e8c35f86c30d8a15648f788e110d2172447188590e022d741eb8365106e18b46288411147e139c27584930bda17ac09443a38aa22f921b0c24f0776157c6018c0106c21544643436186c215445dc436186c2154464481fb83f62daa1b0c3b70ce615445b5915f243a0d843778a9b074632121ddc24f07760dc461c4463990206045b443bb849e0eec5d1855f2666225c607445f8eca237c8c48bf10152303a22cc551172d0efe2a88c0a8777093c2af8551076315645e943a38416580a1b0c3b722be1bc42ac8b1c864b1954acd416b896e05a40b580a8854f0154593424f941e00fe01f8573074504a609491dc843b1b6439e403f941e307410e803f074605f41b083c309c108761d1824f06c2199c01f817d043a0a5623982df07be0c948cf421d807e093c1b08571054e0a541d5821c852b05f4270421d97ee1c04ae188e3100a2b1454382632b2a1d1c5a78bd517ce28ec10e8295182a07cc30042a7807e05f4153836194f2306a192c27b06750c8e06b85bc849f2fdc1d18c17007e1c04127832306490cee22f845d06750c96339817d0ae251bc22f845d0eca238c446832505be0f7c13d833b87ba00ba192c76b0de90c8e0be82a7878a1382127cc17007e0a9c1278b25063a188c2b8879306161dac25489ec849f150c1278571054e0eec19142a7964a00fc0be82a70ae254e4127832398f2306c5878c1f2959076e32a81da8623062c29e403f97320c4401f84a2862300fc60c81fb169d05ae18c86ed0e9621ea054c1692a6d00fe0548617007e128405440cb85a21d7a01fcc1d015200fca1584e8807f27f401f8bf7169e05ac602403f8152032c4fe824f0e9a00fc2b88c7924362f248b983fb2426238c02c88590506305c5fb8be7182a10443b18bd485071c3434888c702123c442ee40cb93fa093c37c917311be43f40658ac4842f1b5463440cb910a230457e40a99732032c6628c8f015200fc1928b7f18320f5c5b1832305060c4465e919711c6237c42c91c121fa570455085710602331433c868b042e323a141c68b097e0c9460c8b7f063633141eb8c8f0e0200fc1d88283106a565c65e885b22ce19e490e8aa1060215c410bcc7b08f224dc05a82172bb50c8e5bf831b198a1c0457886252571032e0658c1c86231eac303870d06761cfa141c7510f56181c386873f1a7e15c45db841c81970c8c0658459076e0a0c18885430ab212441df428387a60edc141432381960f4c1db80a9007e093c1918c1903f61ba44fc89d70cbe486433f857116cd0c8e12783d306c1032e12783b7019627f41918c190e2e1e4437489f91c4a388ca7b84bf11b50c8e4fe83230152150c1db8311077e22442b886c0877f1bbc60940cb849e032c1db80a9007e169c4fe83bf18321e4437489f91c4a42f4a7b84bf079e0c5443f8f2f0b9e1b9a1dfc24f06c30edc70086070e1a085c39f8367169e0c6c264836086771c342d384bf118e15c419e921309b10c8e12783b713fa0a0e141915f2b1e53da188d15f169d0a0e3788b0e81970edc054824f156e032c1418c1903f62ab43c7865f13ad0a0e1db828306222ab4576915f0cf21bbc90e8aeb112229ba188c3b70f1e4ae432f831b16bd0a0e70092d506222b143c792b90cb22de2065c0cb06320c6c57e40cba57253dc3788aa8815330741418c1b182e0edc06583d30ce6194c12792190dd2306405483230ae2150a191c3d3076e0cec46f87a10ab20c8c231866081970efc06584a396063062242c6530dd219cc35f439187b256c41c843bf8196306450280cb18320efc5e2855913ad0efe0658c19064a19cc0658c190ca60edca5240cb8afe0a0c06585b31981032e1df84590ce61d9446f90fd0946323c65e80cb16fe0f5cae08b63154215c463d8a3f0bbe1784afe40cb877e128c65e8c8f08b219cc3b288e3111a47043a183b1165e147c18c80cb196e15342ef8b7f07ae2d8c310857109fe31ec90984848a9b1d9446f90fd11c6470451f85cb18f6085c2b89503193e098433240cb8bc2553c3288aab0d3a31ec55082f1019657a2251c4590ce61d9446f87a1076e156433083230a8612462b88462890b10443c990c688c7311c62d8c3d16be28fc1eb85df24961b021dfc0a905072f142ac8baa815300fc0548cc116fa0edc8af86ef077e32d2054c24f0e1a00fc339876511c60efc2318b7f196e0f5c18d865116c615c463d80a90506124457840a98d2202a2231c24f0ce61d94191c55906450efe38686030f261ce2191c3b711be1e847258c588153076c62f409d8e1a4d4201fc09d0152567c01f40a98a9a00fa04ecb610ae600fe50780a9007e2f0c41c403f890a0efc054803f05da)) (q (ReplayFast.packedGroup 6 0xa9a17ec50f0dda2962179c57d14b90b8e2ab854b19590b8694082db849212ea103c207160a0edc58b429786ca07ee2b8897483d7287c841416b8ca216d2097c4b7095d027e153824f2a0a0a9c097910906ca02a4127855f111e0eec451864f013e05ac88484190a9e2f6c5848bdd17ae22dc5a3416b97ca2c346058c0d2a3605ac60382e10cfe1bb42da409f854e093c451864f2212157c61283fb013e10642a7874716122f445eb8b470e0212dc2d086f3111243da04fcbe5150a2c346058bd302d6301c04f8453147211b20b5cbe5091e2f4a097c24f01520a9c1b2812f03d6157c3c38789094a52d40b181fb0ce605ac3b288e111be220c8c482db161a30345a6951b2be507ae2c9888f2aea157c3c4830b03d6117c253412f849e164c09742498162260c05941fb97fa302c5f6887923dd04be054812f054e223ca8f8325054e093c3c3816b06fe02a4097816306ca157c3c4888f03f6092414b82e3043d09263c3816b06fe058c3c482e308c5087e75b81a1200107ee19282a7049e1e1c0b580a9025e0e7c1ce839902c60d942af87590f12223c3a9821f00aa44d49c3807b00f201cc09c81fb04920b8e59183d90ce61d9446f918905b7581429e854f096e2f42124c759043e1e242568423042e0bc43c3837f0f12070c13182e50e2e0ec430d938b09a20bf4495824905b645c42fb938c83f70b8c5fe8c0b158e2d540fd8bec85c711241c8421f85e21e1c1bf81630f12118c591821f0b1e070c00c826305ca1a649c5847121e6184a10fc78706fe118c1ec878916460efc56488df0736462422b853d0b1612420f5c459072104be192824f01520a9c1b2855f0eb21e1c3c4888f06fe07ac02a84a309260a5c10f812f094d0a5e18586150f1904be591858f0b160f641bf824710660bc402a81cf2b8a09ec3a9841905e60e44239827705be5484063802f024a471c03d80790272320c10683f1080e193430e82e30d22295c14b8e091f9240d44b8903b12d604ba10fc3d9164605ac1d583d307be297c10f44a7894e06840c58e82894f3efc0ca8e94843f45d447188050722581420c84490cae43c410f81a11b01128e02a8789111e0a4c249d277039e0f7c22fc39108b21ef2149c2930342062c742429388be3f020f5c29d05260a9c127878706fe12143c48b23053a02a41ef8a5f1e8202cc0788d3103d5124625a84d6890b12140ce818b1e8512167e081911ea10c961278325054d11e676381a12021118e3a4819d034239a222fc1951d2d067ea998189033e3a0a22cc42308933fe417984188847302c2a78bda8833153c53f43bfab6a0efa1eccb0d169a0db4606416b8e0205aa1dfcb4b23322b021d8d1c708490a9e12783b1054e153c5ef43b1849e1544153c2a70abe303a1b0c6912ae10a9e2af83b0852702c40599277004601cc66542638d220baa0fdc3db054d02a6127856701510336abe93871d2102a612780a903f6033210fc65705e6098c14941fb8a9e2e42066c55f172d02a61278569015102e69cf94488153093c09480cd2a0a02e405480bd03f6087c59541fbaa0a02a40fd8b2a8153541406683bf28560d84884892d043e157c61886f717da02a4ad24361aa0a1e1c1b040a98cfe238c46f918907b202a42a78c4887b3314c54e8ca50b4256f21dfd50503f60d865308c3083f71e1c06540b9849e04a406681fb017a0efca15821f0abe118c05c83d8843f54143a695f70f0e087c3af86310c720d8205cc1810cea50ac598816908ae24ec05c80a916e10f6633a8caf192e2a940b48457017202a21dfc0cb064b1e1c25241fb8252093c19281fa86c314ac9a9935709ae0d04091834709a21d0438696210b6e30ec9f2859c864b03342af83610ebe228c31c8631125a4424a1595050e9a0c94295935326ae135c1a08123068e13443a0870d26aa588430f80b318764f947484361a8561e1c192c36117c62fd40b484570ce62ffc54195b711c6237c87e86cc83f704a4065824f0252157c339878703f60d841928bf517c61d940b4845711c6237c87e86cd150507ee1df8bff03f6153c5e843bfa5d20eac3398701077e0f643b2436186c247bc1ecc8df231202a457f43bf8ce62fbc5b28169096e45f446f918921fa14f4585862d24590d865f2854f179d0c9637b8c890a9e312a0b5c6f70e062dba066d505019a157c61a8ac702d60eac1d992e9151505ae5f68bfd16520d82066c0cd0abe0f641928c3702d62b5c2a78ae882d72f840b5942b077d05ae5f98c0318222c6437d816a87b30eac1d994b525d229fc5408a8d14da1ebc5444325921a0c941c8cabd0a9e2b0a192c26707b20c9420c839102d21b2c4008bd30caa566cae78a98864b0f64133942b08321bdc1c884a702d22c841928b1c8833441c0b48c0c877f2fcc548848f100d0e8e13383d925750336a82874d2bee1e1c2af852b043e032c3af86330cde4d4c18583e726ae135c9ca834102460d1c26887410e1a1124b108add26aa53cc01380cd07460eee5f0854f18210e8e1d68422871f3b3c0ca8fe0871b09d45ca43719db2069c7c143658ace093a094c24f0ace04a2188c2650f4a198a094c24f0ad204a4127855f062230e45d18c0f18022fc49b980a88623157c22c85510da215442af8be517ea0c4457f83652892237c3d090fd076e0e347258a851122301a188c3652892) (q (ReplayFast.packedGroup 6 0xf341e8817502f20e741cf91cb05460ec212dc13300f6027c2b18099035e118c2b6825b0a420f6212dc13300f6027c2b18099035e118c2b6809d04921abca8a83d880f70274124809f0ac602642ba856d0d521a941dd854d226a04149c38791241201ec3a687612286531cad983f10925055680a81a11d950266099809f0ac6092404c829d270648e204cc13300b6027c2ba8563013a092435783bb00aa4f9c04c81cf052605540ac825a85270b5c02980550d521abc3528293079209ec1d494ef0db21b944b291710a120e2c26a429386020594a6f425b8f220f34290956f1ec506960d2818f032639d2099c05b013e15d42b1809d04920eec07782930536096c09992ff039e44bc1cb878506fd0e5e2b183968537027c124856305364e0c07781e102ae48e21cbc8bd0f210a6e124862b013a0a6c3c28249013e15d4149805b0ac615b40e7805509090a6e04e8249013e15d4149805b0ac615b41dd87910a4e027412486a90d5e1a9404f83af039e1b4c631805529fa0cb2149c8731855016e0e282490372016c14991c502b20a72149c09d0372016c0e2809f0ac615b41498099053a0a6c3c283d88537158cae583cd0a420e5a02dc1c5049206e404e829b06fe47143c2815900b60cb214dc2490f5a072c0e282490372027c2ba8563013a1aa41dd87612b96148407786a90d5e1a9463186d32ade205ca1e829b06020e9c9e642c7848a25ba124c09f0ada092404e84ff0f0a0dfc3c48501035e0b1c1ec841e858f13fc1dd809d0cce1e1412485010f1223a40d781b703721d841bf8157024a0f642ac849103de4dc44a282c7032a2b947e744918792472c24845599d8e06547ed45018492027427f878506fe1e2428083d908c5140604e8501038a070c27f866704921d841dd809f0aea15641e4839f23920e743c2837f0f121d3489a9387097a01e456d871504660f6423c8b75094a161c2e68ac48ab3199c3b087850f120f148e5837f07b2124423c45018492027427f878506fe1e241ec8292849313fc04e8789049203b40f08157013e4bc491c424989fe15643a6809f0492156c04592df0a020f24a5381752b0215fa280d2df01161d340b2850109da4bf22adc24909fe02743c287890ab515fe27692388ab70dfc242c3d90909136e25e84da8493156427f8249226a041403986088493027c2ba84ff013a0eec2bf855b0491161e2a582c915850f661ec854b09d115fe02a95508ab7199c3a6888f02ca0f9c345950d287a13cc1f8920889e713cc6644559813a2f0c27fc09f0ada13fa2a6c70f270e44bc25e8da509aa1cfc30391548a4f22f408293870fe612f41df84d48a3f06840ce8e5089f73aec0d090048763255c1d884fb0f550e5e3a983970e1e12f426a821709a113fe04f8563042113ae55f8b7289d330649eb8b0e899323a49f680ed0ece523a262cab303022aea163c2c71d6d114648890a308a24212253c0d501c63c9a15ac0430569124e3a99566856b0b2c6e3409d813e15b404e42a1876e0632083c2a1056a193204ec3bb013e027426281070ac61e4c3ca8c2d0e9a1c3c3198364820f131404e8157024a041c04f84bd0776014c24987950e1e148456d449187aa0eb4598854f15a107bea90827705ca098c0f7441f883e06540c88e68883f3a140d38f4284771bdcaab413382660df204ec493013e124404e8ead00aa02649c3912f226a129c25e85270e1e15d420f84d4813308ec04c8bcc883f107c39f449189260eec04e8491065a1e4c9748248813b124c1dd809f145a124c1dd809f00a61e5438784c500aa12f410b84d50a1215d48c1843d07de45540ac809d081513161dd84930f2a12d645e809e8923124c1dd84910f2630b4257c66f2a3d124604f84af0e1e022c24983bb0f2612442e88063097a248a257c493094f0eec3ca44a3836a13b2249c563013d124628083c8800701143f187e70fa6000c299448fa4ba4564172425582960952239cfe703263b5a22fcb9317de06045a44459808a010c77b44519e4a3eac014906c831b3f8c7bd818d1da1112658d8b12884709448ad44198b0a322a1fcc91103fd0efe29084bd0e1e36940bc8634877715dc04f43b798fa0fe21d8d23d098a4e121cdcae719390e665ad815722a21aea192c3251fc90e4603a8aae86cb055c8c143258d263dfa18ccb7529a10c1e345952685fb06bc0dc85a2852f018c621429582fa0a5205cca4b29a1027e05c809e81870a5c06192812bb90a5e0d7951f0ff102e605c855517a102e605c8975013d02e62b98297017257ac04f4297813e57ac17e84a5013e15549488bdc8507152c57f40b9813e15f414b857b05fa0c1c1c8832523de23943d18297013e12841b283ab0afa31f41418587031615545c8831901720f5c5a34283813e15f414b8325094212a463e870106ca0f240b283ab097e0e443a6850b24362f242aa858124262e4418c92b9157a0a0c5ec8411261a40cc228949e860f20c404f42fd8722027c18384a523de2384441855517ba0bf45a343078722027c2be8325052e15ec2be817d097e0c1c447946f011e31f42548451106219fc8f788e311ca21643d184750732161c0c585fa8733142c2718bc900aa39fc0ca8f8e85a3309c3af817d05a10e4614b809f0aaa2f3a1b2c57d09c24ba40d78c7d0952547c04a409f813e15a412743259706) (ReplayFast.packedGroup 6 0x19a43a7876f020e4fb40db85730aee15e48e582990c9a44f415186690e9e1a1c32688e927da0a5c1e083c70552256cacc943105b631140ab922f0c3217cca7842a3878e1e5c334879105460d2c9f382ba85474bec8e588e927da0c6416982a31c2a46741a842d38ffa3114100820b29e2186214cd2fb052e09bc1398c77021f0d044a94107801a0f1c09487910f2e1a1c3b7874f05a6041c14c853f021d0b4e00683c702521e443cb86870cd20f043b78eb50e9e0a741a086e705a6193429f821085a700341e381290f221d3c3b787970d0e19a41e08eb5053a0d0437395cb04de09ccae2830e825300341e385ad001a0f1c09483c105a603b4acc81e102ae19b437284eb0dae527a169c00d078e0f04169856d09d50b4e00683c702520c041698543007e15c41268b811282486a126c4cf05da0932169c00d060204a41e082d30fe50c0600683c7078213ac25d812905a715b401f92c9174a0aae1768b80825300341e385ad02510a662bb8915007d04a616982a3025200341e383c1053206bc97991511c2a06e40ab85f306a21b94190833b09d50a661698299055604a400683c707823a441f8863d0c7e0c041cc821108f715c41db430189021aaa169c129001a0c04169441f876e3fb4859909d146e3eea169c3c1078e0b4c1a587fd06e351bc10842d39d2206e40db93ed06e24974af482d3076e5772180c00d035e058c09483c707820eac0e18301038a0e641db85752bd2107c01f4399a07206847714301825200341e38bc1042104a600683c1078e0e64180812908f5121648889e088f73a448a881b902ae0dc2088c6df022256ca094c00d035e058c1cc8299060219a41e383c107560fc4353841f025211262b68210883f55f45c084d319c2155c5d78c6f220e2b521fbc13d10450fc627583d98ea244c21ccc00d078e0f041ec81b70372472c1b8866906961fac1cc437186e22adc2ab8555124e2eba1ecce91001a19a40d781c3038a472c1e0957d0696041415d86490c820264ad9856d0eda00fc1e8c91117090f36a8e951e86770cec2a2419f833e400a0a6c13f029a3e621ddcacd1a190ec6344864d08f61aea1d0c5a50b4e184c3ca8a571c990e7e3c8839d8eae196a1cbc9bd042d0e4e9d0891a862303d489642fd877a397a17dc51f12f90bd6012801d004609cc4d142db820e50f41f842d78ede1dcc75a41858d7a4c5435d40e381c60614705803315c10b4e24089208537009410642938e8a39ac0ca8f44834f1edc7ab81a71d3d06760ce8e5e8477128c91c4207a212481a0fac07500f24f0a0f7c2710029066e0cd8e8d03423f1a0cdc18b032a3a8a0ccc855038d061648f8dc6828b375c68a8def1b7e00a46a741338dee4d74390409f897a56fc099405ba5ba556a006c05b013e003489784b4813f0dfc006405b813e158c0068cd5013e003402d84bb06fe056478b871c82633f6c7b9818f2145032e11d84a4801b027c2b1805b001a15b48b08131037206cc0db81af0aea032c17e88e904f605140f7822d22c225d42748b4f1f5242b41af906a828b09ec9f688e901e64e0ca8383090a52199c345952105de560c36c86e527ba1422098c05b001a032c935809f0262158c2b6897509d22a1c4658bd48263003402d813124d6547c02d800d026249ac16d4131813e158c2b6857701bf2bfc2a58b428197003402d80ca81ab4df41d0400d813e158c02d809f22c2051406a81b9035e00349c180df233a3d8a06fc09f00b615b409840d5813e016c2b6800d07b2035416980df232a429a0a2c00d27ce027c02d856d001a05141e883d9055240640d08ecc828b027c02d856d07b240640d190a682630f34103400d813e158c00640df939e406206ad01903363dda029c2e51221003602d809f22c2037c9f688e90262016c04f856d0aea06bc0db81b3037224840c28053079a0f4413d8f6307b2071c36c86e321063ea4791906b06ca03543138f77028a00320c2c05b05363f947d78f29214e422485e84a702020b2c1de90fb2829037e098805b013e137c2bb856d0aea06140e281bf038607d41e88281094a0f6480c9083215a3ea479180df05960a4c7bb819907963b343ed82af102a415412082f485274e1c89a8c6721662e9c2248c1718321bb434c92ac83eb016c04f856d052607d2103c20703eb0f64853413185ae23a409883d10502027c1e6805b0d2e15b40d781b703720f648e5827b1fbe420c8568f23045a035416589dd03ea505216bc131079a016c0c2860f02fa0f440e183d923963c8c84190ad05961dc456242d3a34240620c2c09f00b615b41ec901903163f7a098c6970262016c0d781b70372061414dc207250622ca0c2d0a721123f9479483f7217904c602d809f0d2e137c0c288b32042429c844829b048e037c0e281bf038642f47d78f2902620b2c169429b80b622cc26641858502027c34b856d030a0a4e48a8a2e830b016c04f84df2042429c84482fb10261f5c14990bd02623ebc02a81bf03090a4e0e581c51f5e263c7f2425b87161362124cafb0725027604e909c83d73dc40ce900c82f33ecc79590ab20e200a4846417187660c42099c6670d7a1adc34492950956111426c409da12e3c8484a81711fad026631c8af680f7279c0f58f7080b70274124809f00b604cc04c81af00f63ab412d805303860dfc8e2878500ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0dc85750ada0a0c04f40218016041c940800d020e002c0d780770aee15b4474802101e60c24ab980de8043002c03b856d0aea15dc0dc81b7035e041c006802106822d6c04c83a901bd008604d8461013200841e18484813f027c60c879107862cea04fc8e9013e03cc18495731685027e04f834116b602641d48b42813f026c04c802107862d0a04dc29701ea296c04f92fd021901de01f80770ae625d203bc00b00ee06bc3ca80fb0af6309c00581b9020e06bc14b83cf12c20082040c975007d01de00588e9035e041c006808101e6454418481572ae60f3c04d877f00ed026e00581af020e020407988e906120034ab99481079d020600581b9036e23a49f68297035e041c006811106822d6c04d810f0ede1dfc04086e6821f0034083800b035e0a5c9f688e9036e06e40888b5b0136055c0f0834b06821e443ac81130d160b9411391af018a4c042e7810e82270a5c4748b5b25f606bc00680fb0af60b4c08981f117d1044e119822d0d0a132c01688cd243503ee0fd803e8137055ca18834b0682118404c86bd167e008433d809b2b7203ec38b81f1021d044600588e9246e06e414b81af020e0034088857902261dbc3bf83cf00420c7413e82a8822723a49f69177063203ea088c00b00ef00fc0fd80770af503ee3438184811b3b6482d8289212101de25f922b1791002e083800b00331d348ea400b820e0034046800b003249dc03b80fb0ede0f1c14e410d879e008418e84c681f701dc046800d0f220f0c07cc56d01bd01de04680770eea1dbc083801924ee002c006829d06820d2c156803f039215cc2bc82e30eb21dfc26885c30a962f946038c0d18161e645fa408198420f3a03bc107003249dc005808d001a0a741a0834b001a1e5493b829d007e04844ba9277009651bc49282d303e2555415f819b0aaa2f742878bd080330064046800d097a01dc18e83c3127e1e4203bc00d0032002c0468107079e1d6403b80810f2a03ec1a093750a0a03e40e740fba4720ebc07cc3e70d1655fa040c7732afd01de0068019097a002c14e8341127e15b44ba8b428033002c046800d00320c741e195cb0f221dbc2fe92268033023408383cf0eb2002c00c87730ede56340868077287a0fc488e4077811a0064005958d272a0a7200cc08d020e0f3c3ac879500322fac2bd86892afd0066005829d0b76002c0468107079e003414e812102460d2c1a08795007e1d6400c80810d5e16fc4ba946f24360b4ca28806900ee01f4492954b061102063ca803f12ea12fca37921b0dce18fc22e82f3119900663ca82b305da0ab429a80190d4a0c2416c82db0e2d006656682bf0d123502005c1c30032023400684bd01f20f0c3ac82d70f2a07140df856d29fe002c1a0810509da4decad986a30d4a1a2c11a80811685002e34b8759078608ec19c92df02221a9400540198386006207cc107079e1e443b7899e8033041ca8f801881032e6c1d683d50592131200cc00d06760f0c046875905ae1e54089810707560ca400c84d509ae0d1c1a0834b020a1344091803f010203e43df83d92b6503e60e282d70c8256cc2b8921301f21abc16a8b8a81f319045cd80f90d7230ec17283ad0aaa2b42040c1bf038a1a5c16b86a30d661ab4a6395b307b216fc2b88261025209fc161811d01f60202094c445005a102a08ec25503a605340aa40fb88be129433f8837017f15545c84081810202fc07d893d023a405410f8f071fe6144c01a82b4823b0a8c1b990091f263fc414c900a81f7020407d858102a903ee151858103423b0205fc4fb025211e200cc00d06760f0c046875905ae1e54089810705660bb41fa8019068204141568123059a134c17c8d5301f6531cad980bf0d9d03ee3df8794817f4c041ec8275061100660e283f505da0acc0df800d05ae1e54089869706520bec736804312f214d409c816108c6002c35786b30d4a0c242388d6b0032531c161824b087205dc0c1857b01f611bc05f882d0f821f343eb811d05f905de161804302ee15c41ec8d2504ea069c72e828d041e1f0470c88248227044c2a085d72b65002e00584628677023408383cf001a1e443b792270a820842046c107011a49dc1e0408d8676003404681cb07760ebc28284fd0dce0d048ce43bb877602321f8c073026d0eee19d93950975023619d81cf020e02342bc857707c61ddc01f83cf07e20eea046c33b039e041c00684490aea15b410883c309760d1c1a08e9101621eb405994eb004a023403a937b04620f9c2cd82e90d160eda224c107078202cca7582aa87e30ab4acf8bb4878f0d049ba43c186763a421ddc4bb0677003419d85770ada0eec1e180de8777112419dc33b0ae615e41dd803f2b3e12a45c081ef07350eee2d6833b820e0ceca8f803f1146199c0fd857b095211ec1cc433b820e0f3c0be82108127184c25483b714ae024a061c3b701850c8617285d511590bce300871685c7073c93b819b05e6143c17142bf8c7e18dc15f4301890612a2155c2ab007d0be6276876c85b7056c6638d530bb50a66939882882530a64151400b85f639b402f82cb0252091c005880e85a7192ca3742a98c920d4469b86e68547091c17c87b506e50a660a4814c833b13d41dd412980be091c736808105f60be4407881301061f5c1de819d1cf1041e00683c702521e5cae587910d0e) (ReplayFast.packedGroup 6 0x2b3c5ed8bd5280223649de414da36223dc0bd413780ee4c844e091b113e904a604585a7044618ec2d286330e62228c35d960d12d209640da8129159e04dc6cb85831c8504de32286330576589454a41298c86270437f4123802a285207dc6450c660aec02c83fb0b4a03ea08ec05907f61b5437086db0b4a095c1a28c90823324644bb40db8156360c06d8ce6822734b4371834f13c504462b19394821b326c32286e3226a037c1d383b481bf326c02c83fb0b4a590c6d08a2313ca07dc4ea4095821a58cc1208d9e811b01240218d1880ef01dc04581b516b606d4046807704460254b0c806301ce003409081af12d902563198223011601dc9c186d50c761aec04a873b2c4624e204ac63b00ee18cc111808b27061aec29085a70b52545c2d58737272e31d4089408d80ee088c04592f080ef088c045805907f61b5431d86e10c8a1b8c36d85a50c6616ac046844b036a037c04a89bd04d22cf408887350e6216541a68c6d29c6451403a82e909661a5c3c181bf017a23148a580768223037c04a839c81bf088c0da815b0a4202544de8121026e01642d385a904461484a8b81b5011a025406f8429137a0d2c1a383fb0c6600dc32285a500224f2c04d81110e62165415d8e11023a0ffc08c87a70fee100a08ec1a119f9046602c85af034233a2088c1b5044602544de83470136169c2d4808b0a42545c9e5801100b2023406f842906960ca438c86d50b4a0d4c0ec8bc70d2e027c49e9633034233ba06fcd8f034233da04fc059006e1ea441583771ba258d47054095811a03c4964808d01e202540b280b2812b022c395408d844614842d385a90446545c0da805907f604449e8808b0e321914371811d0e6a003401f8123011a03541a68269037e2cf40e293cb0076025420b911705fe027c00a8e452509027e1d680bc811b01641fd800d0652088c39a81b502224f4438c80370b4e16ac1a5809f01be2cf40e280112796026c20b8235139a02343d4962f105604641bb93d48247022c01f81b50c66084c091876123622452091c6330c76044411187ad0d72022c006811d024600542b9877d0491048e370879302ca24a404785d2823b169c2d482232a2e06d4088808b0daa18ec31985ab0d6a1cec69d822f007e4e549cb89a90c8e004402c80370b4e30a46ae8e391c86365c09e83eb0931044e3238c288223088c398808b0daa18ec31981b5022600fc088809f11462cf40e2803b0ef615ec0bd8acf0aae2692089c2230e621cdc8b041118116003411181b50e62190c319812111463bc41b8410f869a44d2086d6331ba1027e04f8c2e815f15f42b180a881171b6c295821681131a5451e405b80d2018c259403d801600f402d81bf0aee4e54196405b811200f402d85770d0e1d3ca31948f2b1a03c4155405b801a002c02d8ba501161dbc3ba9227244a452ca5380631309022e18e8687079a535415283052536141a02dc08b0d0e1d3c2b987f32ab6016c1c3876f054a0f34057895a807b0224005800d021a00f407cc31d2a72261a01ec10d001600f43a687911b32385c0c48d7a807b022408680f900160cb4990803d049a0bb4393410d8112002c006810d038a145c9b4410d811218ac08687f30ada00fc00681230116002c8d68791021e29f429a410fa56a2e02086c00b235a1e440d441078cce4d9a049c47d0955022600580890ae6567c1084089a35a0e7a00ccc191376178c4df400b803206cc00c809302ae4f8c0058019001a024c0d78297036e022207dcb332c4a2a22049c00b0b4a006437185ab001a024cacc80fa81271b5437086e30db606bc04940fb86a20abc474820e81270a5c0db89728033002c00c80930b4a169c309804d14ae235a049c0190016024c3d680df809a0e4c0818dfa812700640058223004318ec319819c8033003400580190042059449693b701be002c00c83a10b4a169c2bc809281bf24a4a8f81ce804316942d3879714ae52a200cc01900421dfc2d640c380d2019c3b34021801624b400586d5003221c40e291b104210066005800d004200641a387ad0725006600580212c3602f4008863b0c8a1b8c006809b06a2179400c87910d661abc1e189a90f5a023404f8b3d038a313c17783ad1c42341c70e409f83160684672408d80b20fec2d28d871a8626c445a85231afd006600580210bca0eac00c402180160034010834703690086006800b00421e441e18165017a016401b863b0c8a026c0468a6526020da404f82e7075a37b46ea8d8b1a9a3874b1980450862160c9c6409f8c7619140e68362811b003400580210f220f0c05e86970db61f14046800b001a00843c883c30c76191436d85a70b5607341f382e90462085c03a82b30aea4a5204dc09b1b0e04fc6a1409b827a05246a4408d842e01de0088059006e18ec32285a70b562cdc9e58a77153e0bac6e983ad046a37b46ea8d8b1a2636f40a48b40804318ec31983ab0d6e1aec0d69651003324b406580bd0b4a169c6ae8dff1b9a0d6c5ab8b5316b22d4437486791761002e08380190016041c00681af052e4fb447481b3037201dc2bb85750ada0084a838921246e026c0ab943106960d043ca832926f6186c04683c30421023620f82031fd2433404695e7170d026e00580770aea00842bb8795020e4fb449080c28043002c03b857700421e4400683c3020e)) (q (ReplayFast.packedGroup 6 0x88c00780771271006600780590c7618cc11185990b2e006435a80230135006600885a70b4a184c00785990b2e113c42e400f802201641fd85a50b4e16ac04a800f00ce013c02880c3003236c46ca89bf138a4f1410781651186272a00cc00f0022025401085a70b4a00640318051009e007402c85a7013e02b42aa846b19d633dc2e388fe8043003c00880950186018c00e8059015a33f4053846b11ed003e04a800f036a004402c808b011e0084673846b017a0292010c0110446025400781b50116023c02c8435006e02ac053939d014a11ac67f8595166e2a7c01083ff011a338c09e91aa814f00440d181a1001633c2045c00f04460254008808b159e036c05280a719ce02f60d5800b1b11029e2c181a119f1022e0da85df002218ec31989c12362150c0b28761016652c417686b904e20e6c9ce400f844602540da800f01163654055898d00221db402c808f19fa11ac47a8e4d0b2a2cdc27a8ddf14ee356c0a38204811f2704a7591b102ca150a045c011044606d404a800f0eda01dc1ba95bf125a15ac2a1400f844606d404a800f1b2a088c05382590b4a00442d3844f288e01646c884651c62025432286e30db618cc045963f057627541cb800b0699003e02c800f131a390423285831441003e0538259046e169400885a7089e511c3098697036a056c03b8add1c6202ac02c808b011e160c6e28df719f22cdc0238149034202f4007408f8c8a18cc15d8acf0156016401b899314422a540d0963519f205242188303011d022e03b80110b4e169430986431382022c05981650561036e0088c190b4a169c62c85e318b5029e008963a814b33440088a28813f00442d285a71342266c2f189988137004404f94a8812b02542c48222812b088c2d385a9012a1474a8b4095812a0164111863b0c66026c6ca8d9108ca027c2c586b4813f00442d385a50fea319409a8c6a813702ac04a80590446162c011857d0c7618cc35a805907f64f4400885a50b4e393472187f5002201642d285a708ca023c6328c6b10c204d442093111c6d025611180110c76169431985a71c625214309408f88ca127a045d1b10c761b8404792c901de535c03bc0112c6d01062b98790807700344f1402388ca390a008c2230a56008c31987610022007e32186e1003d008e00888bf0446008c02080110daa1cec2cc92f10b4e16a4290951700ee18ec3199619270623a407386b9277600ec5678a25144e28748ae40418046088c39a811d0022022c978938301f5008e11187310c66228c00886430dc2022c00fd49f0a85004611180db003e165406d809f0dc60254011834d2c9a0a042d285ab251a01dc111801f0e62037402780df00a229dc02c803700820134008809b0f4e14cc3f387ef0096029407b8acf014e26542c18cf881ef15f40ef40dd81b6027c04a8023044618cc3b0808b003e01dc290852d01ee048c3c940238446007c06d859501b602543198761044603740ad80772566049408680232821037e06f824b047e36da06fcdfd047a372a06ec09f01b6025403b87070225007e04f80db044601dc36a85a70e76177c0ec80df009600ec00f852111ee23f447d88ff0dba23e200fc09501b616942d5809f0dc6007c1a6928d0daa1cec0ec80df00a2012c03b857d00b20fec7218e3919fe338406e8d20803f037c032801f024a036c959809f01be025403b88ea81bf036c36a809f0e76088c227888b012a037c07bc6e3069e0d340ad91d681bf088c29780db25661b5404f873b03b2088c227888b012a18cc3ae8077148a0c9c0868d2d13d6212406f409f844606d469d87350e6e01dc02c83fb0b4a027a06dc095044601dc31980db0b161d8466f40e98aa6283a06dc0e9012a06d436a80db0e7634ec319875d0c8a0ae407d80f70e5503a60da86d501b61cec111807700b200dc2d385a90afa1494a8b8a77045e250c59c8d9701564dbc09e93951ab9036e0da80950c661d7411185a50b4e16ac39b808b01b62f1c3088543236203a4add93e926423b7a074d1b102b61b8c08740db8116088c04a86330eba06d439b815b0c761b8c2d285a70d76583412c834d110e150a04ac5a70b52088c2909517012a190c3d680db0b2a03a4567813702520594250877d0616280c2bd413780ee0532094c54301d3088c2c580db812a06d4111815b0daa036c0ec80e881b702540da822302b61b5406d80e98e760d4c8e240db8b4e088c0458633114602540da87ad02b601dc2d2844f21c62b3c2a188f702fe291a05ec059085210c471940958b4e088c29083ab00ee169404a80db0f061e1405e8a111426282c50c86590dde1c1454b40db812a04a424580770b4a169c06d81650efa28445098a1513a602f432e85e10cf2204206dc223012a022c09484a90a4201dc5078793002a15bc53385491491025603b805907f61b542d280950e76047404fcb33142102560da8a310446056c39b8633114604a4225808b0b4e16a4290951700b21b5431d86450b4a2f1c09b86970c2203a415d808d02aa38e421480952c4a183204ac08b026e036c04a82230e321b842d285a92362315c0df83290136027a0aac5a70b52088c2909517011a022c2a1808b026e036c04a822300ee1c6402c86e10b4a16a48d88c57037e2884526832901360ff404f4129811618ec2d286330b4e04a435c81b5026e) (q (ReplayFast.packedGroup 6 0x14e05c93ed00a64e0c70a915125e6055ca258355069e082ca5986df0db21b9404082dd034e04a2040c47305de0d5c3488b5121c62d4c39f81350349014e14b88e927da49141948081013203b4a188157023e06645c7805301a3063c7f34099a48a0adc2398201038e014a040c29711d24fb4922815d28623abc239925d12210046020803d001a06e40d79245015e02e414b88e927da06cc0db809901a200440ae9431056e0d241504011810209b4008805704c6487c11840d1817238548a8815706aa52cc1504099808200340dc81af248a02bc14b81b3036e00f404c80c99c2a454497980f302ae1a541aa834f04161b7c4ce814681330a5c47493ed248a57a4040815d28620adc1a483f88103066c18f956280e700f400681b9035e491405780b911d206cc0db83292a0e01cc04c808101ae0d0c06183b708de032483e8e471e323f447d0813f01a1032622c80c9032a3e2a064c031032a3f64780824706b204fc041880f092a509a061d0a51fc6421c51b8fac810306e40db800d035e4914020803d015e23a4a83809901020ed204cc03d001a06e40d79245015e23a4a839281036e0e3c1da84e10ec20e6c2a588d100ae3fe2040c76100ae2442039c03d001a06e40d79245015e23a4a839281008202e40d981b700e602040618911076e015c06483b502ca138439a87330e5202642bd40c99fc6065476840c3a48a030c19e80c9021a15ec27083b50f2642f2064c74d076a3812061c3b713bd02663a684bd021a037c284833d22e2096a040c1b9001a06cc03981af248a02bc01e88e92a0e4a0402080b9052e06dc23780810f261ca43a680c3122203740ff8099067a03da061c74d001a0b9445686770456032420d802f132e130c061811481bb065c0d58e88813342e47678fe11e4a421443e92cc810300349228081217a385c192891106920cf445686772a8e0324190841b01ba00ba040c3b502ca015c4888ed903263fa2039c00d037206bc92280af2b11010600681b9035e491405785730aee020201ec00d030a00f40dc81af036e06cc0398041020e02642bb857925f60c640898e1522a2055c8ce834e82274bec343874f0cd2487c3b494d70ede132415e827318ee0c3c6364099833a19a4089921f11d24fb41839245246e24441168145005203b49788109015a50c4320802702ae4d0c205834f0dca1362014c099026e064c7e98f8d1e0600a47e64113a7da0c1c92293831c2a45440ab8355069e082c100928d0dbe1b9448889e10d4a044c0d3d45109b106761839245033a38548a8815706aa082c100928d07f1067647483070cd2491490f9237033708b422841819eda063c7e94107807a061414b4041807a0614020815d00e6562a020c03d250201cc00681b9035e49140d981850652041c1da818102ae454410880411fca42f47d790a7146e42220c0c03d035e0a4a06bc8e925023b3c73d8e591d0e3b140808a37010e0ef475c87d922a203cc18487c302ae0b0ca0a80c101ae11bc18c818c820f06140398107235904de75d8e7d1cb600a475940999d8e064c7ed4073807a06dc0d781b9030a00349f688e9052e0604334819b00e60dec4c5943101ea0af46048733013101ce0068185007a066c0dc81af036e06040398137069e55bc52d92f1181104de14b88e927da2d6c0ab9431181101ce01e81b91c8a00340d79245036606140db8181060e2444474819b0cd2487c0e38145052e4fb4039834f16b6055ca1882bd04e60264187813680e700f40dc8e45001a06bc92281b3030a06dc0c08307122223a40cd8669243e071c0a2829727da1b64372807302ae50c46364073830a00f4474800d033606e40d781b703660604334921f038e3914922830708a22444140829727da1fc40988073286255044068ab480e706e40db81b3028a1c640d7800d065201cc09c815f043a1ab435081092a8220cc4068d1c83374e0c70a915102ae0d3cab786af043906064748181270638548a881570be20d3c305956e830349143f883b5250239140c08911071d0606474868b239246bc30387ab173e11f418c403d830a00f40c087f10421061600680af1562026a0c0c55f0ada00fc01e87f11705048e2ab881e819b048c2c5875f03020f0c45181850b1a03320c2c66f095e0b820c0c1230a3a15f40544123aa0a14740918a1b0a56162c88495050a1628544e38a1682ff07cc6af417b801a2cb40544177801a276a0b2c3ab0eb9003e00782f4807b003c01e4159801e0ec20aac00f09e505360078364828f003c0f44137801e1c92094c00f042904760078cc88227003caeb410f801e24fa009c00f0025043600788ee8213003ca4740fb801e564207bc00f09a103be007922681cf003c8c140df801e516206ec00f26c5036e00792e08187003c08440bd801e13b2055c00f0dcd029e37b870313fd029650b809f940206044f7409b8afa158c1534095801e05648ff872c804b02cca58807528c602c405982e5004a0e92047cb47157a32545ec408d82ea0efa045c681074501de61f86bc80b304f44a34023830e4b12010c6910719007e2c489308033010c246400588620012008c9351209003e111800f14b600440108223001e18ec31987c70d6900461118019001e004432186e10c66007c3b092f114b64bec567949f04e20e6c513401f8032007c00740218032) (ReplayFast.packedGroup 6 0x2840ea401ba09e00d402384d3212a10d48d487a70fb2446c04c94e11fae50fc00d407181b2419402390a101060b3ca1c87c10ff64cb4110835f0b8a1a347d28071213e052c91f40b9800a23a2051cfd703223dc2042c32900190026004900c800b00147d2808502223dc2042c0051f4a15f408b8085201a07ac06b941901fe369a042c00503663e92030c0d901a63b0c93b8f20800b001405c40078692413a002c57d0b2206bc2c6909f000e3dc4002909d086e06c47eb4005a13a10dc0a08fd709be138c84b80611d860dac0ca808508d2028c3d987bb129a218c06d849b093e425423782c1000a0fa4a8590a080c3138c84b84df02ae3f5c07681b71e42167c0308465016602f484a406189c6425c27284df086e05040ab8045064611bc909909501920a2c85082c7209e0184125823f210641941a48df280c301140a082c7006e10dca72806123ba218441d871b093e23cc20240c980fa08dc20e83e91a15001e0d78fd7032204ec0808591213a15f408d87c90f9e25343dc858d213e10dc6d584df09c6425c06d909508ca220476180ed036e167c00380c881b7505c9098f210b3e11bc95040bd9a5e181410440b9a01a02e42c480bd213e42542b180da817302e42ce40bd806e403409e80df008a15f42c4909f0866038c79080d3093a075c428936f1ee21f943f384e3046e02f44d790971d86336c028843f01e200248a38fd721060dbca1140e38b12427c80681c31fae038ca318ec281ef4b6c7b840b9a01a03dc806813d01be4274070857d02c602e4a1181071d8614ec29c810f02123c82087c0e11b76508c38484df020204f433887e50fee1f8c3ef894d0a1637946f09437010e213c950909709ce05b4341826708de1104909841d10d6219c18d909507d2228445d8465086216c42004109824e012c07281cd2122270c1af816120ca09442988384820f403409e80df0b12427433887e30fbe15f47eb80b91d8605bca318f2081b716040048fd701b6425c21684e3036103de0048fd681c7052c2c080df01b2075c3f280bd212a1f2c3f187d329b63dc40888fa5020236eca1484df212e036e23e9212817b10cca2e40a18fca1f2c96d4009837e3e9400481c501ed00260048d5103863c840698107037e3e942be80f302c2037c6f381c5212227ec05e869b06f21cbc39b80130156036c8508f71109a130484a84350bce4af412280a1209d002608380e301e6037c084855f037e07142c481c31f4a4274790813d0ce21f943f787cb15be00247618f710fe650fc4679229130d04266f389e9049e137c0848f710f3a3e940de84ef09f242444fd80aa8213379c45488cf26f6134c97a85c1067e2932083c1bf1f4a427c2c0814b01c603cc06f81c31e42034c0eb87e50f9600247b8943f0ebe283c50c855f0811038e19481c501c603de84880f3225e3dc406f80fd01ee0f2c9fe84df06be0e441bf8bb720ca1c644a88161213e21142c08db3212e42549c889a681ef3dc40a180df0fa61f8c0e1932b1e4103ce0e281bf01be270c4f740df83163f5c06f80e3837e3e9206fc1d103d6062c7eb81a3211250fc841800d06962524827832903423b0c06f8f2101a6071409390830292270c848837307ee209c14087e72a5a35440ee40df8cfa49dc00681bb0382413c14083291f4a0fdc84840dd886e10ac218909f212e425424384f12425035e06980d183923c82019cde701e20422003c0070b224272003c0790afa05440af815702ba04e4076909f1ee210dc2cf803321063e9400380d1209e035c3e487cf0fa21f4c8d488770a360dbc9fe40d79006324c194908922460abc14d40d181fa4b9c1978f36819304ec07e85e7023608dc3e787d1051634bc42188772142425420285f519b5003e0c5816304ba097c841814904b2413c01a825320ca011c11b807503a202d406980d1001e02cc064400f8316097412f908302920964827825320ca07946f3807900ea019c14080d70afa1604007894f213e04844e481551aa5035e11b895f03ae3b0c3f281f522360ca40fc400f84ba379c03a80670afa1604adf894f213e19a400784d302b211f4137833081a33c847eb80871ee214641978547125d0326761846b212a134c84f858102ce33643f19097129a0fbc1c58dad08de4b1a061c00d143502e623481728143445c0f3915b2ae10266080835f02550066041804301b200c400c936e802b149400a408f897a043a040c577049d01ce450846d014211da035c5630aee0e2459d405382f60a9a020ca73070500f6005803c805316842f7862e802300f400681b9035e06cc92280af11d202e40208029049e15d400892812a0e014c1db9245065242ec843818d01860d241438a7480a749141db806a802300340dc81af248a02bc014824f0aea010401e80b9036606dc00883b700a638548a8815706aa52cc035c9fd08e5014e14b88e927da4914194805301da50c497f815706aa047c247891101a22e3a029ceaf08e6497455b4029808200f400681b9035e491405780b9052e23a49f681b3036e01cc0088053076e0204014815d28620adc757845b041608041a4885f00d500a6af49245011e50c415b92d5122200a2047d5e90502491409c815702be0d541a786df133a4b544888db502f206040988029086e091c19980e30d1e1a6424b808f17c1020614b80c90019)))) (q (q (ReplayFast.packedGroup 6 0x403409e802707a6008c06980430fc61f943f387e9129a1f4c88d88270176263c00386830e1212dc18d80450e121a0c84188210692006c01a904e808b000c806813d058600046f28de111da41948b2822d25aa202c0f1904f129232640fe86eb06ed00de001900d005a3e94006813d01a600c4000802300064034013802d1f4a00349019083001e00dc341810107a6021c069816f02da115c133800d0586000c80680011bca378408588ed20ca45943f692d51012413c87e8381110a193c14783ab06560ae45384037800640340168fa5001a04f40a740318fc2533a016c1cb004f000c0118163016a073c0079091059e41941618001272a15dc116827b1221008e0b18003201a034c7b885d900461f2c3f28d2a80473dc400193172019006e26f846f0432086c8d4879b084e103c1f4841d212d003e001900d01be000c806890f129a1f8c0078fa5027a4caa00cc003201a00340c483472111003e0078003201a243c4a687e301a60064841814901be075200cc103000640340a984f502ce427a007c003201a243c4a687e302c6034c7b885d91a55001e09e92a6800706cc7d281af036e06e47eb8f2121220404003906505ca0b3c1af80030f821f5c3fd83bd27fa08e48418f71209e0d240bb400383663e940db81af1fae06e48488003000e4194007909f02be3c8416782e509be021c0008005282a242406080cf0b3e3b0c23789b5213a425c22584b10d361044a3f8e011239003e1af8f21059e137c0a084e30132425c3ed87d90ffe1f0ca0a805d0b3e089484e85c529d1001e00184df03663e940dc81b7000200140078007005a00840f691c90cee109484b84e3213e1c441db909c800f003c161804f0006137c0d98fa5035e3f5c08081b9212206dc7908001000a379c00c8007213e057c29a947f12723b0c48487c10f9a1f5c1de90830e5e456c1be80c506520c3c40180ab105e3dc2003c00303663e942719097000a137c000824f0a1a05040dc81b7001e015c1618f21035e3f5c0228231038e456c9ee82630d6e428413c831128ea4274761859f006224243e087cd29b253949679083048a3dc40ae800728d9006600782c3000606cc7d281af1fae06dc79081b9008a00042138019213e138c84b843f088610f484e90a1212a167c01b94150f825364a729083048a108c8278da305d500660db8001035e3f5c790844b088e110484e9095212e0faca3e8096801f000411681af037209ec0dc9091000208cc8bb8910800706bc7eb81b71e42021c0d98fa5020206e4848800f213e04b43ec87c3000642742cf94372872505405d909720ca0b0c2378857035e3f5c0d98fa50202003c84f812d0fb21f0c0db8f21000642742cf81b92122021ca1c9065282a0b0c850927325aa413a001c1af1fae003c001909e801f06cc7d281af037242440db8f210002057c00c801b01ea003a00dc1af036e00647eb81b31f4a000484e801b00a213c4a3f8ec3004642542338bd0804713c406d84d30f8227cc7b8401b836e42742cf81b31f4a06bc7909097013a011c215841300c10066225844708820272007cd7d00fe419417282cf1125000e0d98fa5020204b43ea87cb02c600145ad80a301ed000603c8075000a07840008fd700360d9c079900c8003000400d807500fa00140078f210172024c80680d30292058c11b807500fa42740118019000611bc950894d0fc601da00cd00d1d861c8c00c4003a01a02cc0568027083a137c00185031f49000e069814902024f3c00187d9269e4b9c84482af209d008e21c8431086e428484a909f09e21812007c07900ea001400781e12019003e000800508fe4274a318ec3046e07247d280dd28a5000600080b9201900060008ec301b200c4004801b02923f5c84b823700ea01f400280bd1e4201c484e84ab08de008c95087c125de003c85040bd80023b0c06c80091fae473400d81c91f4a381c024c1cd21210006000804880e301dc4d59436809301d400280b324be150a000c0df003605240048fd7212e012411b807d000a14dc2b892d1213a354421580e100ee4dbc3f187df000100260d7800880c3134c7b84047836e29a200dd0830172403400d8061213a038412f807104ae413c01a807500fa01e44a89065008e08dc00280df1aa24dbc0a58143213e3dc42699095067e17046d7407781be19c2030c01b00fa00149689083003600cc05c900d00ea01f400284b308de095c12f833f212a01c4827803500ea01f403c895120ca011c8508237000a1a5c3448ba1294e018493b8fd71e424a843e0883d109614cca1985ff027a052c84b87191f4a13dc84f4033800a25044ac8689006501c68508005087210d4217909d212a425c4a0895907de01da00dd0830172403412b904f006a01d403e807912a24194023825f21423b0c00d8071039607140e68fa51fae3c8405e8439087610d4217909d213e4254a609096817b036411b807500fa00143cf9453129a4274a35846f095501c6806813d03963e9200dc0b9201a3b0c12b904f006a01d403e807912a241940f2825f046e42440388f21003607247d2401b846e01d403e807912a2097c12b904f20ca079401a80b9201a3b0c84880711e420364850813d0036427c93987d9013202860e18fd6803704f48488ec301b2097c850807500fa01e44a8906504ae08dc00d8f71107e) (ReplayFast.packedGroup 6 0x43a401340398756114c32a856d14161c04aef803300460d845094023882a276c447808b1401005633789d3141219ac50885a1002a286c011803904ca28043a680430af60434290801b011a320a021c66f13a628243358a110b42005450d803904ca280431b817d28dd00e6481803191c6009e8cd89ee8047009c3c380150cd628442d0866f13a6282433a85630a5601342ce81570045009e00a866b0cde274c50486750d2e241c2958787009a158c50885a10047157c50d8a0b0ebe283425b80232892009c5df8a00804f0f0c89a801a8047283422988e311be56f48c48a010a7a058c00d40158cd61a5c3be8ced006200540248023004e1674226825f120e010a018c6970952283c3be8ced009207bc5c0402d8f02286a00ec3c32a31006e00d801d2a0a0f0c00689f4803b2f0c00dc01b003a2cb4006401d805a0074880402d87c6286a00ec3c3001a286c1e1800d13ed006e596800d00620f144e98b2d001a013c01c82df07be0074a9086d9062a09ec1d5874d13c627bc5068051135a283c06687870096135400d8055029a0fec03681cf1422031c0164051801a0b7c36c831513ea278c06688a32212012c26a86311422045c8c5838b066e1cf44aa4039809e0f14596800d13b60c2c20a89d313c627bc32b8673075600048cc88e3100a223401c829102fe2842027cb2d003100c6596800d142a55d4596800d13b62cb4006803107b627ba018d575165a00344fa80310ebe4ba40668787082a281c26a80a70ec252d48118655071618c436c89550d61013626b935709b9012e06684d680931df43af40478efa293a016c40700590116387871d097a458404a88bc808723249fa401d803a0b1201fc01d12b900c600e897e805f00744bd402d805e0076025802d038a007447893211d2100b6018801d11e200b4022803f00860194031806700d2571459a8573006e244417b875b024500de6b1902a806323c4006851700ce00dc0318031061a00740238000806323c4006831d008a00b4027803100a10076478800d008a00b40278049009a0c74025801d00a32074311857a8097011414b401d91e20034026851700ce00dc031830d003a44740248045009607143c980470786067a025c8f1001a013418e8049008a00b4021803700a2012cae2817d0af61e4c1e180d50c82192c244404d809223c4022803700c60074033804d223a0a5c1898053008e0f9c48884fa80a701240228037009a018c0338313005a010c028804f00960224172857b038a12fc16995c70a89013602488f1001a011401b942b0f250126022806500c607843b7877511e200342b9802d008a00fc01b806500c60074025804d00ce01a4ac68b35006203bc912911d061a011c02188f100be133c5e54047806e0462022c8f1008a003404d8aa7015d01162be802d00a623c2016c563112a15dc01680370f2900b6478800b0ebe00b447885570a9615b44db402d808a00b460c4045808a23c414b839d00ca018c03380690a2e244a021c03700b6010c01b806300d215842564043808e010c01b88f100ca018c03480490962015c0f0806500c6012c026806700d2073c2b88b3480af23c4021804728f60032024c00d0afa51ec0544047808e026c4784047806e016a021c043006e23c4057805a808b0034478404391e20f8c00683df0a2e00dc245898912ee24cc48589190e06195c019403791e2010c01b85570aa226cc0c288f0808723c401b87550ada0a9c4788557006f2604478866709421d84a82800a806b0f0c5e140338ce61a7a018c3e107ba0bdc07d402d80d6252a013c70b0efa1cf2011c70b0efa1ce200dca1706da278a00cc00d1429003e00689ee80133eec27190dc800f308c588836d16a1001600580a4800711540974001800e3c8405080071e42002484e8003201a003c76180d90002427c00d8fa5027a0014080818708fe425c05b94288013003c00c87ef0002427c00d8fa5000e3c84001900d00123f5c1f6841909be138ca0b9096801f000484f8003201a008c84e8585001d008e0038f210046000484f801b1f4a138c84b800508fd003e002800f0047008c3ee88770002427c001900d00363e9409e80091fae106484e8033212a10cc2c085148047001c79080e500363e94001900d131e4b247eb401980363e940038f21000640343ea8019131e028200cc01b1f4a1f94000909f0006403409e80071e42001426f84e3212e11fc84e80e10b0a00fc0eb40018032000c8068d510006403400d8fa5000e3c8400089d902b605847b8908301fa008c84889c300de1f6c3ea87d310561f2c3f182430842581c82790890cfa3b0a011c007039a3c8200cc01b1f4a001c7908001003242744ec815b02c23dc4841802300de0122011c01b1f4a3dc407e9083000e3c840758003201a1f543e987cb0fc61084844802300ba03647618027262e3f5a013c01b000e3c840e091ed00f5008e00d8fa501fa001c7908003201a0164a43909103823f5a00cc01b1f4a00647b880fd0006403407080071e42070c2ec94188033000c80680e100363e940038f21000a070c0e68fd72122040402c90830032003c6dd401b81a2001e00380091fad003e26f824e800f000c80680df005a3e94001900d027a034c0188003005a3e94806813d01a60754007802d1f4a0404043816d04ce05bc01b83290006)) (q (ReplayFast.packedGroup 6 0xec0048b91003e001400e80f92a720c2c6a28011033d001e003800d0e02469446f90fd0ae2002c00995c10aaa2d1a005c571001e004c006942b2bdd002625080090cce1d8400583891602001a005c0010015003e001803a801300340018009017e2802004c0350075001e000800701020022006c001004d00260008c1d000f001c2b98a1a800f15cc418400580060f0c01d400380060014003857100121e1404280131429001e04280068013002419482d1000f00044fa40058652003450b40038652000c00680052b3e2852002c329001a004c2bc8003800e1bdc0018329001a1bb438c8001141e0a7c04f89ef003605d4002874d2a0256dc8cc91b3141228544ed8a13103a199c13b822b005d001e19480c2800715b4194800d0e3202940018329001a0004505850f0e32286c376817d0ae251bc6138a090c6e1e5433f829f13de0a5440d813280070ca40068002800b238440c88830e42142c28791ad0756282c91c89ef022e54ea001ca0f0003000c451866f0ebe00041e48005001e14dc00180cd220a006a002c007019a001400a84d6800b03340019505000a159c483400f8abe00040068a0c8003000c0004007a212000e3c48023000600641e18bdb142a00fc2a78c0a8007003c3c38569019612943398003000e19aca5a83ab0eca238401d800d142e220c40c95f32a5e00b2003c78700060dfc0078563004615a406584a50056238c47088df00521d0c40c88832312258c6118967000e2c445fc80210e3e1c842fc850b111e00cc603921b17920fec08b80248067220c39085110e3e1d1c2be84b7120218a49c085930b1e36146fa818b1bd100ae2b48787094a19cc06587648053000c007878711c2220c00689e32a12285a001c56300461e1c2b480cb094a50ac1e18b2d28f60c7444d88a702c60f4c8ba802914e62f745ff8003007e3032014c16317f22f5c001803f180d003e01187870ad2032c252878916aa2d5c007942b078651ec18e889b114e0f4c0208b50804b0094588933d162900960128c2321ee2a32012c31700420db499e83b90669008e2b187870ad215f405480a480431bac3768b10803f05f45c8401587e61372009c015140d0016000874d01ce00142228bfa8013000400640058002049401584c3040d000600280010ebe0f0c0574005940e00143af802328560eac1e189d3140209940048a1b0ce620dc4f740098aca0002002c8a30cce2852000c00911461d7c1e1942b0e9a0014000801f006601141f386390c6206e40e281cd002612ec7488b810682056c26787ad016602c429692e505d201d4620401f849e00143a68044802753ac0e28e908003001445186672856000402388a30cce28543af83c3075650ac50d89d313de576450040058ebe0f0c002875f00160024a1588a30cce0f94000c30b00420002004c8a30cce1d7c1d583c3285600cc004801f05e218548dd87ad22a20e64748957d02c6004c67084d31702305c5a7802502e200c4551402586ba15d41274013a856228c333801f0c2a00248a8875f0f5a3a440b1803307560f0c0098b5f18ba31840188baa8027004c004401f8012228c333942b0002007c3b585551a89007e00488a30c7218c43af83c328560094175801f036e3a44abe8091020a009c0c1401f801200e40e18e9080130024a15875f0786228c31886390cce00cc507803900520294884874d061646ec3d69523006e27c44fd8ce126ae134c055872f06a10026a15875f0786228c31886390cce00cc5078039005202943aa800100420bac00f803713e228545bd800880532e048dd830105d60f42009c8a30cce15f401c801300862e02009c74d28561d7c45186370cce15f4019803900520f0c024803712220094748957d0732070c1a08013076e14b42b894dd0c3e513a024c8a30cce15f4021c1fb095100e6451863712ea12fca4f40338ae625d4040403187ae2ae2016c6ed0f6100a62be800a804f15b41274021882a285200ac015004209ac50c4021802a28642af80e8802f157c5064009804e005c00a80210d2e12a42a18bc9243600a42b68a4124264e543c980088053005c504801500421a5c254802724360fec5358e3d005215b452040298e8e114c33a86550e0256d401988e310a621640394027802e282400a80210d2e12a4535874708a619d432a852114821c04ada95df0066238c46f8a630a862164446870d03b612fc23b863f0d2215144ed88990596071470d83808043005450c8553141e15741354015804e282400b8023002a0084507802d0b7222bc44188470cea28cc1fd874d08a6195497480310e26023c25e920909b657c408e86c70dfa32ec4e88265005100c60118015004e28240108a0f005a1e64505402d8ec219ac50840218f021d7a00ac015142e008c00a8a09002e00c40168747296a4ba422986750caa284401089d30dd617bc014828502d500b6016875e8063005401191ac804f005450b4023802a282400b8023075627dc0104023802e282400a83ab0ae6008650b8a1b0dee114c33a86552a0200cc47182f10046214c42c888d058611dc23a89172aee02d42068a110bbe17a42fc866b22e20e54509808329ea00849b28229014a0a046f5820c802b282433a8017002a228c3b095f70efa283c50d80312692103401389748063216401840278caa00e42ef88e71156) (q (ReplayFast.packedGroup 2 0x25d2000c009000e0014001800101022a1c5cc8c17180a30741d9816900622d3a004c0090e32001c000803c801312840008c19000630342a580078002000c4fa4005a856003a001c56d000a000c5054005800615b45e885550019000e0048003142a000c004800d0aaa2f6a001c00d000e15c400985550006) (ReplayFast.packedGroup 1 0xc00080070ada093c2ab85550009000e00480170972000a004ccdd00050006000809a800f0004108400580022f7a001ca190003003c56580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33286 : (runProg 6 (evenMask 217) (s33286,get4 s33286 0) p33286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h102 h106 h110 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33286 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7423,(R u1 Z4 1)⟩,⟨Z895,(R (R (R Z4813 u32 32) u78 78) u96 96),Z895,Z895⟩,⟨Z1735,(R (R Z5623 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2693,(R Z6532 u64 64),Z2693,Z2693⟩⟩,⟨⟨Z175,Z3741,Z7641,Z175⟩,⟨Z1076,(R (R Z5116 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u111 Z2011 111),Z5751,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2821 53),Z6764,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4038 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5322 u91 91),Z1212,Z1212⟩,⟨(R u111 Z2232 111),(R Z6028 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3011 57),Z6922,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z645,(R (R Z4464 u32 32) u96 96),Z645,Z645⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5493 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u46 Z2467 46),Z6301,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3293,Z7139,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7452 u64 64),(R u65 Z27 65)⟩,⟨Z940,(R (R Z4842 u78 78) u102 102),Z940,Z940⟩,⟨Z1815,(R (R Z5639 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6594,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3799,(R Z7687 u64 64),Z249⟩,⟨Z1110,Z5176,Z1110,Z1110⟩,⟨Z2064,Z5822,Z2064,Z2064⟩,⟨Z2890,Z6787,Z2890,Z2890⟩⟩,⟨⟨(R u106 Z476 106),Z4248,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1271 121),Z5365,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),(R Z6098 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3075 u64 64),(R Z6981 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4504 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1495,(R (R Z5518 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6362,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z7228,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7495,Z88⟩,⟨(R u4 Z982 4),(R Z4874 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5660 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6666,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3854,Z7754,(R Z307 u15 15)⟩,⟨Z1128,(R (R Z5238 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5848,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z6824,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4364 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1320,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1320,Z1320⟩,⟨(R u111 Z2334 111),Z6170,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3104 u122 122),Z7056,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u79 Z745 79),Z4658,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1531,Z5565,Z1531,Z1531⟩,⟨(R Z2610 u122 122),Z6418,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3385,Z7296,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,Z7572,(R u4 Z158 4)⟩,⟨Z1023,(R Z4895 u78 78),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5692 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2762 53),Z6732,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,(R Z7842 u64 64),(R u4 Z352 4)⟩,⟨Z1172,Z5267,Z1172,Z1172⟩,⟨Z2193,Z5958,Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6872,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4444 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R (R Z5448 u91 91) u102 102),Z1363,Z1363⟩,⟨(R u111 Z2432 111),Z6234,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7089,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4777 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1594,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1594,Z1594⟩,⟨Z2667,(R Z6489 u64 64),Z2667,Z2667⟩,⟨Z3443,Z7353,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,Z7429,(R u1 Z11 1)⟩,⟨Z903,(R (R (R Z4827 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R u106 Z1752 106),(R (R Z5627 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2701,Z6542,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z202 65),Z3775,(R Z7651 u64 64),(R u65 Z202 65)⟩,⟨Z1088,(R (R Z5121 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2026,Z5793,Z2026,Z2026⟩,⟨(R u117 Z2835 117),Z6770,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4138 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5340 u32 32) u96 96) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6937,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z655,(R (R Z4468 u32 32) u96 96),Z655,Z655⟩,⟨Z1447,(R Z5500 u91 91),Z1447,Z1447⟩,⟨(R u111 Z2485 111),Z6310,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3304,(R Z7172 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7459,(R u65 Z31 65)⟩,⟨Z950,(R (R Z4846 u78 78) u102 102),Z950,Z950⟩,⟨(R u4 Z1822 4),(R (R Z5643 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z6606,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z257,Z3823,Z7699,Z257⟩,⟨Z1116,Z5201,Z1116,Z1116⟩,⟨(R Z2077 u102 102),Z5829,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2900,Z6794,Z2900,Z2900⟩⟩,⟨⟨Z503,(R Z4266 u102 102),Z503,Z503⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨(R u106 Z2279 106),Z6114,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3085,(R Z7000 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u46 Z671 46),Z4532,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1499,(R Z5524 u102 102),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R Z7247 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z7504,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z4879 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5676 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z6686 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z323,Z3861,Z7782,Z323⟩,⟨Z1135,(R (R Z5244 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z6833,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4377,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1328,Z1328⟩,⟨(R u46 Z2351 46),Z6190,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7066,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4692,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5575,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2634,Z6430,Z2634,Z2634⟩,⟨Z3412,Z7305,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,Z7586,(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z4901 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1939 46),(R Z5696 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2783 117),Z6737,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3963,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,Z5291,Z1178,Z1178⟩,⟨(R Z2212 u47 47),Z5974,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R (R Z4448 u32 32) u96 96),Z609,Z609⟩,⟨Z1396,(R Z5463 u91 91),Z1396,Z1396⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6250,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7101,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4792 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5602 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2671,Z6494,Z2671,Z2671⟩,⟨Z3472,(R Z7369 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7435,(R u1 Z15 1)⟩,⟨Z914,(R (R (R Z4832 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨Z1782,(R (R Z5631 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2710,Z6562,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3782,(R Z7659 u64 64),(R u65 Z212 65)⟩,⟨Z1098,(R (R Z5126 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2038,Z5801,Z2038,Z2038⟩,⟨(R u117 Z2845 117),(R Z6778 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4186,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2252,Z6062,Z2252,Z2252⟩,⟨(R u121 Z3036 121),(R Z6945 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4486 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1471,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1471,Z1471⟩,⟨(R u111 Z2489 111),Z6326,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R Z3313 u96 96),Z7188,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,Z7466,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R Z4853 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R (R Z5647 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R Z6628 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3829,Z7721,(R (R Z279 u78 78) u102 102)⟩,⟨Z1120,(R Z5220 u91 91),Z1120,Z1120⟩,⟨Z2081,Z5837,Z2081,Z2081⟩,⟨Z2904,(R Z6805 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1305,Z5404,Z1305,Z1305⟩,⟨Z2285,Z6134,Z2285,Z2285⟩,⟨Z3095,Z7022,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z737 79),Z4620,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1507,(R Z5531 u102 102),Z1507,Z1507⟩,⟨Z2577,(R Z6398 u64 64),Z2577,Z2577⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,Z7516,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4885 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z5682 u102 102),Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6713,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R Z7796 u64 64),(R u4 Z335 4)⟩,⟨Z1151,(R Z5250 u102 102),Z1151,Z1151⟩,⟨(R u106 Z2171 106),Z5861,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2929 57),Z6842,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1338 u122 122),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2358 46),Z6202,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7071,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,(R (R Z4753 u78 78) u91 91),Z758,Z758⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5589 u32 32) u96 96) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2649,Z6450,Z2649,Z2649⟩,⟨Z3420,Z7333,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,Z7600,(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z5728,Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z6741,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R u111 Z2220 111),Z5990,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2953 57),(R Z6900 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4453 u32 32) u96 96),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1404,(R Z5480 u91 91),Z1404,Z1404⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6266,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3244,(R Z7117 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z859,(R (R (R Z4801 u78 78) u91 91) u102 102),Z859,Z859⟩,⟨(R u65 Z1692 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z6502,Z2678,Z2678⟩,⟨Z3491,Z7399,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7443 u64 64),(R u65 Z22 65)⟩,⟨Z922,(R (R (R Z4836 u32 32) u78 78) u96 96),Z922,Z922⟩,⟨Z1799,(R (R Z5635 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2716,Z6574,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z219 65),Z3793,Z7673,(R u65 Z219 65)⟩,⟨Z1104,Z5140,Z1104,Z1104⟩,⟨Z2047,Z5816,Z2047,Z2047⟩,⟨Z2878,Z6783,Z2878,Z2878⟩⟩,⟨⟨Z461,(R (R Z4204 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1242 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,Z6074,Z2267,Z2267⟩,⟨Z3052,Z6972,Z3052,Z3052⟩⟩,⟨⟨Z663,(R Z4492 u102 102),Z663,Z663⟩,⟨Z1476,(R (R Z5514 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2499,(R Z6348 u64 64),Z2499,Z2499⟩,⟨Z3319,Z7197,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3611,(R Z7478 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6650 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3833,Z7733,(R Z302 u15 15)⟩,⟨Z1124,Z5232,Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,Z6819,Z2908,Z2908⟩⟩,⟨⟨Z546,(R Z4336 u91 91),Z546,Z546⟩,⟨Z1315,Z5409,Z1315,Z1315⟩,⟨(R u46 Z2302 46),Z6148,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3099 u122 122),Z7038,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4650,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1517,Z5551,Z1517,Z1517⟩,⟨Z2585,Z6410,Z2585,Z2585⟩,⟨Z3376,Z7281,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3684,(R Z7530 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R Z4890 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),(R Z5687 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6721,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R Z7807 u64 64),(R u4 Z345 4)⟩,⟨Z1160,Z5261,Z1160,Z1160⟩,⟨(R (R u106 Z2186 106) u122 122),Z5867,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z2938 121),(R Z6855 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4439 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨(R u46 Z2368 46),Z6214,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3199,Z7076,Z3199,Z3199⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4764 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1568,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1568,Z1568⟩,⟨Z2661,Z6462,Z2661,Z2661⟩,⟨Z3427,Z7343,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R Z7622 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2002 u47 47),Z5734,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2817 53),Z6749,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R Z4008 u78 78),Z384,Z384⟩,⟨(R Z1207 u32 32),(R Z5313 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z6910,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4457 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1435,(R Z5488 u91 91),Z1435,Z1435⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6290 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R u111 Z3257 111),Z7128,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z885,(R (R Z4806 u78 78) u91 91),Z885,Z885⟩,⟨Z1706,(R (R Z5619 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2684,Z6512,Z2684,Z2684⟩,⟨Z3500,(R Z7410 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7424,(R u1 Z5 1)⟩,⟨Z897,(R (R Z4814 u78 78) u102 102),Z897,Z897⟩,⟨(R Z1736 u42 42),(R (R Z5624 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2694,Z6534,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R Z7642 u64 64),(R u1 Z176 1)⟩,⟨Z1079,(R (R Z5118 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u111 Z2012 111),Z5789,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2822 53),Z6767,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4130 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,(R Z5325 u91 91),Z1218,Z1218⟩,⟨(R u111 Z2233 111),Z6034,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3012 57),Z6923,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4465 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1444 u91 91),(R Z5494 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u46 Z2469 46),Z6302,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3295,(R Z7144 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,Z7454,(R u65 Z28 65)⟩,⟨Z941,(R (R Z4843 u78 78) u102 102),Z941,Z941⟩,⟨Z1816,(R (R Z5640 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z6598 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,Z3801,Z7688,Z250⟩,⟨Z1113,Z5177,Z1113,Z1113⟩,⟨Z2066,Z5823,Z2066,Z2066⟩,⟨Z2893,Z6788,Z2893,Z2893⟩⟩,⟨⟨(R u106 Z482 106),Z4252,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1279 121),Z5366,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2272 106),(R Z6100 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3077 u64 64),(R Z6991 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4506 u102 102),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1496,(R (R Z5519 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6366,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,Z7501,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4876 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5661 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z6670 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z309 79),Z3858,Z7757,(R u79 Z309 79)⟩,⟨Z1129,(R (R Z5239 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5849,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2917 57),(R Z6828 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4368 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1322,(R Z5424 u91 91),Z1322,Z1322⟩,⟨(R u111 Z2336 111),Z6174,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3105,Z7057,Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4669,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1533,Z5568,Z1533,Z1533⟩,⟨(R Z2611 u122 122),Z6422,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3386,Z7297,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,Z7576,(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4896 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R Z5693 u102 102),Z1931,Z1931⟩,⟨(R u53 Z2763 53),Z6733,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1174,Z5278,Z1174,Z1174⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z6873 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R (R Z4445 u32 32) u96 96),Z599,Z599⟩,⟨Z1364,(R (R Z5453 u91 91) u102 102),Z1364,Z1364⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6238,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3211,(R Z7094 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z811,(R (R (R Z4786 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R u79 Z1595 79),(R (R Z5599 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2668,(R Z6490 u64 64),Z2668,Z2668⟩,⟨Z3469,Z7356,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z7432,(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4829 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R Z1761 u102 102),(R (R Z5628 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2703,Z6544,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z206 65),Z3776,Z7653,(R u65 Z206 65)⟩,⟨Z1090,(R (R Z5123 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6773,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4140 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R u121 Z3026 121),Z6940,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4470 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1450,(R Z5505 u91 91),Z1450,Z1450⟩,⟨(R u111 Z2486 111),Z6314,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3307,Z7178,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7460 u64 64),(R u65 Z32 65)⟩,⟨Z956,(R (R Z4848 u78 78) u102 102),Z956,Z956⟩,⟨(R u4 Z1825 4),(R (R Z5644 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z6610,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3826,Z7700,(R Z275 u78 78)⟩,⟨Z1117,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨(R Z2078 u102 102),Z5833,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2901,Z6795,Z2901,Z2901⟩⟩,⟨⟨(R Z514 u15 15),Z4303,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1299,Z5395,Z1299,Z1299⟩,⟨(R u106 Z2280 106),Z6122,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3086,Z7004,Z3086,Z3086⟩⟩,⟨⟨(R u46 Z672 46),Z4548,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1500,(R Z5525 u102 102),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6380,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,Z7248,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3645,Z7506,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z4881 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5677 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z6688 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3862,Z7785,(R u79 Z327 79)⟩,⟨Z1137,(R (R Z5245 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z5856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6834,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1331,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1331,Z1331⟩,⟨(R u46 Z2352 46),Z6194,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4704,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1548 u96 96),Z5583,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2635,Z6442,Z2635,Z2635⟩,⟨Z3413,(R Z7306 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3721,(R Z7587 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4903 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u46 Z1942 46),(R Z5698 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3988 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1179,Z5292,Z1179,Z1179⟩,⟨(R Z2215 u47 47),Z5978,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z6889,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z619,(R (R Z4449 u32 32) u96 96),Z619,Z619⟩,⟨Z1397,(R Z5473 u91 91),Z1397,Z1397⟩,⟨(R u111 Z2438 111),Z6254,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7107,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4797 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5603 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z6496,Z2672,Z2672⟩,⟨Z3475,Z7386,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7438,(R u1 Z18 1)⟩,⟨Z915,(R (R (R Z4833 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨Z1787,(R (R Z5632 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2713,Z6564,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z213 65),Z3786,Z7661,(R u65 Z213 65)⟩,⟨Z1100,(R Z5130 u102 102),Z1100,Z1100⟩,⟨Z2040,Z5802,Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6780,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4188,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2259,Z6066,Z2259,Z2259⟩,⟨(R u121 Z3037 121),(R Z6958 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z660,(R Z4487 u102 102),Z660,Z660⟩,⟨Z1472,(R (R Z5510 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u111 Z2490 111),Z6330,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R Z3314 u96 96),Z7190,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,Z7468,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R Z4854 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),Z6630,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3830,(R Z7722 u64 64),(R (R Z280 u78 78) u102 102)⟩,⟨Z1121,(R Z5221 u91 91),Z1121,Z1121⟩,⟨(R Z2082 u102 102),Z5838,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2905,Z6809,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1310,Z5405,Z1310,Z1310⟩,⟨Z2287,Z6138,Z2287,Z2287⟩,⟨Z3096,(R Z7026 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4624,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1508,Z5534,Z1508,Z1508⟩,⟨Z2581,(R Z6400 u64 64),Z2581,Z2581⟩,⟨Z3372,Z7260,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3675,Z7520,(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R Z4887 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5683 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6716,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,Z7797,(R u4 Z339 4)⟩,⟨Z1155,(R Z5251 u102 102),Z1155,Z1155⟩,⟨(R u106 Z2177 106),Z5862,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),Z6846,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4425 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1339 u122 122),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2362 46),Z6206,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7072,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z771,(R (R (R Z4755 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨Z1553,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1553,Z1553⟩,⟨Z2658,Z6454,Z2658,Z2658⟩,⟨Z3422,Z7334,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R Z7604 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z5081,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1990,Z5729,Z1990,Z1990⟩,⟨(R u53 Z2808 53),Z6742,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4002 u78 78) u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1186,Z5297,Z1186,Z1186⟩,⟨(R u111 Z2221 111),Z5994,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2955 57),Z6902,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4454 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1415 u32 32),(R Z5481 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6270,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u111 Z3245 111),Z7119,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z864,(R (R Z4802 u78 78) u91 91),Z864,Z864⟩,⟨(R u65 Z1694 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,Z6506,Z2679,Z2679⟩,⟨Z3493,Z7400,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7447,(R u65 Z23 65)⟩,⟨Z928,(R (R (R Z4837 u32 32) u78 78) u96 96),Z928,Z928⟩,⟨Z1803,(R (R Z5636 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2717,Z6577,Z2717,Z2717⟩⟩,⟨⟨Z225,Z3794,Z7676,Z225⟩,⟨Z1105,Z5157,Z1105,Z1105⟩,⟨Z2052,Z5817,Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z6784,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4220,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1248 57),(R Z5352 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u42 42),Z6078,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3072,Z6973,Z3072,Z3072⟩⟩,⟨⟨Z664,(R Z4496 u102 102),Z664,Z664⟩,⟨Z1478,(R (R Z5515 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2500,Z6350,Z2500,Z2500⟩,⟨Z3323,Z7200,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7481,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z4868 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5655 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6652 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3835,Z7735,(R Z303 u15 15)⟩,⟨Z1125,Z5234,Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z5843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2909,Z6820,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z548 4),(R Z4340 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨(R u46 Z2304 46),Z6150,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3100 u122 122),Z7042,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,Z5559,Z1518,Z1518⟩,⟨Z2602,Z6412,Z2602,Z2602⟩,⟨Z3380,(R Z7282 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,(R Z7538 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z4891 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5688 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6722,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,Z7821,(R u4 Z346 4)⟩,⟨Z1161,Z5262,Z1161,Z1161⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5868,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u121 Z2939 121),Z6857,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4441 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1349,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2429 111),Z6226,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7080,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1571,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1571,Z1571⟩,⟨Z2662,Z6466,Z2662,Z2662⟩,⟨Z3428,Z7344,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,(R Z7632 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z5108,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2005 111),Z5736,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2818 53),Z6754,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4016 u78 78),Z387,Z387⟩,⟨(R Z1208 u32 32),(R Z5319 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2226 111),Z6010,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3002 57),(R Z6916 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4458 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1436,(R Z5489 u91 91),Z1436,Z1436⟩,⟨(R u111 Z2448 111),(R Z6292 u64 64),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3259,Z7131,Z3259,Z3259⟩⟩,⟨⟨Z887,(R (R Z4808 u78 78) u91 91),Z887,Z887⟩,⟨Z1712,(R (R Z5620 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2690,Z6514,Z2690,Z2690⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,Z7425,(R u1 Z8 1)⟩,⟨Z899,(R Z4819 u78 78),Z899,Z899⟩,⟨(R Z1738 u42 42),(R (R Z5625 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2696,Z6536,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z180 1),Z3762,Z7643,(R u1 Z180 1)⟩,⟨Z1081,(R (R Z5119 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u111 Z2014 111),Z5790,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),Z6768,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R (R Z5327 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 Z2234 111),Z6038,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3013 57),Z6934,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z653,(R (R Z4466 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5496 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2472,Z6305,Z2472,Z2472⟩,⟨Z3301,Z7161,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,Z7455,(R u65 Z29 65)⟩,⟨Z942,(R (R Z4844 u78 78) u102 102),Z942,Z942⟩,⟨Z1817,(R (R Z5641 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z6600 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3803,Z7691,Z251⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨Z2073,Z5824,Z2073,Z2073⟩,⟨Z2894,Z6791,Z2894,Z2894⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4262 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),Z5371,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2274,Z6106,Z2274,Z2274⟩,⟨Z3083,Z6992,Z3083,Z3083⟩⟩,⟨⟨Z669,(R Z4508 u102 102),Z669,Z669⟩,⟨Z1497,(R (R Z5520 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,(R Z7237 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,Z7502,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z4877 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5662 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z6672 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z310,Z3859,(R Z7758 u64 64),Z310⟩,⟨Z1132,(R (R Z5240 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u121 Z2123 121),Z5852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6829,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4370 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,(R Z5428 u91 91),Z1325,Z1325⟩,⟨(R Z2346 u110 110),Z6178,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7058,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4676,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1535,Z5570,Z1535,Z1535⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3388,Z7301,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3716,(R Z7577 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z4898 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1935 46),(R Z5694 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2780 117),Z6734,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,Z5285,Z1176,Z1176⟩,⟨Z2199,Z5966,Z2199,Z2199⟩,⟨(R u121 Z2944 121),(R Z6883 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z605,(R (R Z4446 u32 32) u96 96),Z605,Z605⟩,⟨Z1367,(R Z5456 u91 91),Z1367,Z1367⟩,⟨(R u111 Z2435 111),Z6242,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7095,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4787 u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),(R (R Z5600 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2669,(R Z6491 u64 64),Z2669,Z2669⟩,⟨Z3470,(R Z7361 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R Z7433 u64 64),(R u1 Z13 1)⟩,⟨Z911,(R (R (R Z4830 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨Z1765,(R (R Z5629 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2707,Z6546,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z207 65),Z3778,Z7655,(R u65 Z207 65)⟩,⟨Z1093,(R (R Z5124 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6774,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4142 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,(R (R Z5344 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨(R u121 Z3027 121),Z6941,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,(R Z4478 u102 102),Z657,Z657⟩,⟨Z1469,(R Z5507 u91 91),Z1469,Z1469⟩,⟨(R u111 Z2487 111),Z6318,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3311,Z7179,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7461,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R Z4851 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z6622,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3827,(R Z7704 u64 64),(R (R Z276 u78 78) u102 102)⟩,⟨Z1118,(R Z5215 u91 91),Z1118,Z1118⟩,⟨(R Z2079 u102 102),Z5835,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2902,Z6798,Z2902,Z2902⟩⟩,⟨⟨(R Z515 u15 15),Z4309,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1300,Z5399,Z1300,Z1300⟩,⟨(R u106 Z2282 106),Z6126,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,(R Z7008 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z734 79),Z4552,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1505,(R Z5528 u102 102),Z1505,Z1505⟩,⟨Z2560,Z6382,Z2560,Z2560⟩,⟨Z3355,Z7251,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,Z7510,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4883 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5680 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z6710 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,Z3866,(R Z7786 u64 64),Z330⟩,⟨Z1143,(R (R Z5246 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u106 Z2164 106),Z5859,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2927 57),(R Z6838 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4416,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1336 u122 122),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 Z2356 46),Z6198,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7068,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4708,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5585,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2639,(R Z6446 u64 64),Z2639,Z2639⟩,⟨Z3415,Z7323,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,Z7588,(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,(R Z5699 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2786 117),Z6739,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1180,Z5293,Z1180,Z1180⟩,⟨(R u111 Z2216 111),Z5982,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2950 57),Z6892,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4450 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1398,(R Z5474 u91 91),Z1398,Z1398⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6258,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R Z3237 u47 47),Z7109,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4799 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R (R Z5604 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2673,Z6498,Z2673,Z2673⟩,⟨Z3488,(R Z7387 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7439,(R u65 Z20 65)⟩,⟨Z916,(R (R (R Z4834 u32 32) u78 78) u96 96),Z916,Z916⟩,⟨Z1788,(R (R Z5633 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2714,(R Z6566 u64 64),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R Z7666 u64 64),(R u65 Z214 65)⟩,⟨Z1101,(R Z5131 u102 102),Z1101,Z1101⟩,⟨Z2042,Z5804,Z2042,Z2042⟩,⟨(R u117 Z2848 117),Z6781,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z436,(R Z4196 u91 91),Z436,Z436⟩,⟨Z1235,(R (R Z5349 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2264 u42 42),Z6068,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),Z6964,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4488 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1473,(R (R Z5512 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2497,Z6342,Z2497,Z2497⟩,⟨(R Z3315 u96 96),Z7191,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,Z7472,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R Z4855 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z6634,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3831,(R Z7726 u64 64),Z281⟩,⟨Z1122,(R (R Z5222 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨Z2906,Z6812,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4322 u91 91) u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1311,Z5407,Z1311,Z1311⟩,⟨Z2293,Z6142,Z2293,Z2293⟩,⟨Z3097,(R Z7030 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z739 79),Z4638,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1509,Z5535,Z1509,Z1509⟩,⟨Z2582,Z6402,Z2582,Z2582⟩,⟨Z3373,(R Z7264 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3677,(R Z7521 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z4888 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5684 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z6718,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7801,(R u4 Z340 4)⟩,⟨Z1156,(R Z5256 u102 102),Z1156,Z1156⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5865,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u121 Z2936 121),(R Z6847 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4437 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1340 u122 122),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2363 46),Z6210,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4756 u78 78) u102 102),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1564,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1564,Z1564⟩,⟨Z2659,Z6458,Z2659,Z2659⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3730,Z7618,(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),(R Z5095 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u47 47),Z5730,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2809 53),Z6746,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4003 u78 78) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1203 u32 32),Z5311,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2222 111),Z5998,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z2999,Z6904,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4455 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1419 u32 32),(R Z5486 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6274,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u111 Z3247 111),Z7122,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z873,(R (R Z4804 u78 78) u91 91),Z873,Z873⟩,⟨(R u65 Z1698 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z6509,Z2681,Z2681⟩,⟨Z3495,Z7401,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7448,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4838 u78 78) u102 102),Z935,Z935⟩,⟨Z1813,(R (R Z5637 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2718,Z6578,Z2718,Z2718⟩⟩,⟨⟨Z228,Z3795,(R Z7677 u64 64),Z228⟩,⟨Z1107,Z5168,Z1107,Z1107⟩,⟨Z2055,Z5819,Z2055,Z2055⟩,⟨(R Z2881 u64 64),Z6785,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4236,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1268 121),(R Z5355 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2269 106),Z6082,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3073 u64 64),Z6976,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4498 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1479,(R (R Z5516 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2506 u110 110),Z6354,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R Z7482 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4869 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5656 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6653,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z304,Z3837,(R Z7740 u64 64),Z304⟩,⟨Z1126,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5845,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2910,Z6821,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z551 4),(R Z4344 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1317,Z5411,Z1317,Z1317⟩,⟨(R Z2321 u47 47),Z6162,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3101 u122 122),Z7047,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4654,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,Z5562,Z1519,Z1519⟩,⟨(R Z2607 u122 122),Z6414,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3382,(R Z7292 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,Z7555,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4892 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R Z5689 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6725,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R Z7822 u64 64),(R u4 Z347 4)⟩,⟨Z1162,Z5263,Z1162,Z1162⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5903,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u121 Z2940 121),Z6861,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4442 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1353,(R (R Z5446 u91 91) u102 102),Z1353,Z1353⟩,⟨(R u111 Z2430 111),(R Z6230 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3206 u122 122),(R Z7081 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4772 u78 78) u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5595 u32 32) u96 96) u102 102),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,Z7633,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2008 111),Z5737,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2819 53),Z6755,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,(R Z5320 u91 91),Z1209,Z1209⟩,⟨(R u111 Z2228 111),Z6022,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3003 57),Z6919,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4461 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5490 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3291,Z7135,Z3291,Z3291⟩⟩,⟨⟨Z888,(R (R Z4809 u78 78) u91 91),Z888,Z888⟩,⟨Z1724,(R (R Z5621 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2691,Z6526,Z2691,Z2691⟩,⟨Z3503,Z7417,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3534,Z7428,(R u1 Z9 1)⟩,⟨Z901,(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),Z901,Z901⟩,⟨(R u106 Z1746 106),(R (R Z5626 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2697,Z6538,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z186 1),Z3763,Z7646,(R u1 Z186 1)⟩,⟨Z1087,(R (R Z5120 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u111 Z2021 111),Z5792,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z6769,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4137 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5333,Z1224,Z1224⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z6935,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z654,(R (R Z4467 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1446 u96 96),(R Z5497 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6306,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3302,(R Z7162 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,Z7456,(R u65 Z30 65)⟩,⟨Z944,(R (R Z4845 u78 78) u102 102),Z944,Z944⟩,⟨Z1818,(R (R Z5642 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z254,Z3806,(R Z7696 u64 64),Z254⟩,⟨Z1115,(R (R Z5195 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2076,Z5826,Z2076,Z2076⟩,⟨Z2895,(R Z6792 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z493,(R (R Z4264 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1282 u91 91),Z5387,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2278,Z6110,Z2278,Z2278⟩,⟨Z3084,Z6995,Z3084,Z3084⟩⟩,⟨⟨(R u46 Z670 46),Z4520,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1498,(R Z5521 u102 102),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,Z7242,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z7503,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z4878 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5673 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z6682,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3860,(R Z7781 u64 64),(R u79 Z321 79)⟩,⟨Z1134,(R (R Z5243 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z5854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2919 57),Z6830,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4372 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1326,Z1326⟩,⟨(R u46 Z2350 46),Z6182,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7062,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4690,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1544,Z5571,Z1544,Z1544⟩,⟨Z2623,Z6428,Z2623,Z2623⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3718,Z7582,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z4899 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,(R Z5695 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z6736,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨(R Z2210 u47 47),Z5970,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6886,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z607,(R (R Z4447 u32 32) u96 96),Z607,Z607⟩,⟨Z1394,(R Z5457 u91 91),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6246,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R Z3233 u64 64),Z7098,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4791 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5601 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2670,(R Z6492 u64 64),Z2670,Z2670⟩,⟨Z3471,Z7364,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7434,(R u1 Z14 1)⟩,⟨Z913,(R (R (R Z4831 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨Z1770,(R (R Z5630 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2709,Z6548,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z208 65),Z3780,Z7658,(R u65 Z208 65)⟩,⟨Z1094,(R (R Z5125 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2033,Z5800,Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6777,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4175,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨(R u121 Z3028 121),Z6944,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z658,(R Z4482 u102 102),Z658,Z658⟩,⟨Z1470,(R Z5508 u91 91),Z1470,Z1470⟩,⟨(R u111 Z2488 111),Z6322,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R Z3312 u96 96),Z7182,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7462,(R u65 Z34 65)⟩,⟨Z966,(R Z4852 u78 78),Z966,Z966⟩,⟨(R u4 Z1828 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R Z6626 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3828,Z7706,(R Z277 u102 102)⟩,⟨Z1119,(R Z5219 u91 91),Z1119,Z1119⟩,⟨(R Z2080 u102 102),Z5836,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2903,Z6800,Z2903,Z2903⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨Z1302,Z5401,Z1302,Z1302⟩,⟨(R u106 Z2284 106),Z6130,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,(R Z7021 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4616,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1506,(R Z5530 u102 102),Z1506,Z1506⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3357,(R Z7256 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3649,(R Z7511 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4884 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5681 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6712 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z334,Z3868,(R Z7790 u64 64),Z334⟩,⟨Z1146,(R Z5247 u102 102),Z1146,Z1146⟩,⟨(R u106 Z2166 106),Z5860,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2928 57),Z6839,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1337 u122 122),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2357 46),Z6200,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7070,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5587 u32 32) u96 96) u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2648,(R Z6448 u64 64),Z2648,Z2648⟩,⟨Z3417,Z7332,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,Z7599,(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z5066,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R Z5707 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6740,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨Z2219,Z5986,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6895,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4452 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1403,(R Z5478 u91 91),Z1403,Z1403⟩,⟨(R u111 Z2441 111),Z6262,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u111 Z3243 111),Z7112,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6500,Z2677,Z2677⟩,⟨Z3489,(R Z7397 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7442,(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z4835 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1789,(R (R Z5634 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2715,(R Z6568 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R Z7672 u64 64),(R u65 Z218 65)⟩,⟨Z1103,(R Z5136 u102 102),Z1103,Z1103⟩,⟨Z2044,Z5815,Z2044,Z2044⟩,⟨Z2859,Z6782,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4202 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u42 42),Z6070,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3050 u91 91),(R Z6970 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4490 u102 102),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1474,(R (R Z5513 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2498,(R Z6346 u64 64),Z2498,Z2498⟩,⟨(R Z3316 u96 96),Z7196,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,Z7477,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4856 u78 78),Z970,Z970⟩,⟨(R u4 Z1836 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6646,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z291,Z3832,(R Z7732 u64 64),Z291⟩,⟨Z1123,Z5228,Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,Z6818,Z2907,Z2907⟩⟩,⟨⟨(R Z543 u91 91),(R Z4328 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1313,Z5408,Z1313,Z1313⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3098,(R Z7036 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4644,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1510,Z5538,Z1510,Z1510⟩,⟨Z2583,Z6406,Z2583,Z2583⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3683,Z7525,(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),(R Z4889 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z5685 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z6719,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,Z7806,(R u4 Z341 4)⟩,⟨Z1158,(R Z5257 u102 102),Z1158,Z1158⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5866,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u121 Z2937 121),Z6850,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4438 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1346,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R u46 Z2364 46),Z6212,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3180 u64 64),Z7075,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4761 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1566,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1566,Z1566⟩,⟨Z2660,Z6460,Z2660,Z2660⟩,⟨Z3425,(R Z7342 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,Z7621,(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),(R Z5101 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2001 u47 47),Z5732,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2810 53),(R Z6747 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4004 u78 78) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1205,Z5312,Z1205,Z1205⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R u57 Z3000 57),Z6907,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4456 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1420 u32 32),(R Z5487 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6286,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u111 Z3256 111),(R Z7127 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z882,(R (R Z4805 u78 78) u91 91),Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z6510,Z2683,Z2683⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7451,(R u65 Z25 65)⟩,⟨Z938,(R (R Z4841 u78 78) u102 102),Z938,Z938⟩,⟨Z1814,(R (R Z5638 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6582,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3797,(R Z7681 u64 64),Z248⟩,⟨Z1108,Z5170,Z1108,Z1108⟩,⟨Z2056,Z5821,Z2056,Z2056⟩,⟨(R Z2883 u64 64),Z6786,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),Z4237,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1270 121),(R Z5356 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2270 106),Z6094,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3074 u64 64),Z6980,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z666,(R Z4502 u102 102),Z666,Z666⟩,⟨Z1481,(R (R Z5517 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2507,Z6358,Z2507,Z2507⟩,⟨Z3327,Z7221,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,(R Z7488 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z4871 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5657 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3841,(R Z7753 u64 64),(R Z306 u15 15)⟩,⟨Z1127,(R (R Z5236 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5846,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2911,Z6823,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z554 4),(R Z4352 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1319,Z5412,Z1319,Z1319⟩,⟨(R u111 Z2332 111),(R Z6168 u64 64),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R Z3102 u122 122),Z7053,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4656,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1520,Z5564,Z1520,Z1520⟩,⟨(R Z2608 u122 122),Z6416,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,Z7567,(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z4894 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z5691 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6731,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R Z7836 u64 64),(R u4 Z351 4)⟩,⟨Z1163,Z5264,Z1163,Z1163⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R Z6862 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4443 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,(R (R Z5447 u91 91) u102 102),Z1358,Z1358⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6232 u64 64),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7083,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4776 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u79 Z1593 79),(R (R (R Z5596 u32 32) u96 96) u102 102),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2666,Z6486,Z2666,Z2666⟩,⟨Z3441,(R Z7352 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3739,Z7637,(R u68 Z174 68)⟩,⟨Z1070,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1070,Z1070⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6758,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4032 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R Z5321 u91 91),Z1211,Z1211⟩,⟨Z2230,(R Z6026 u64 64),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z6920,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z644,(R (R Z4462 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5492 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u46 Z2465 46),Z6298,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3292,(R Z7136 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z890,(R (R Z4810 u78 78) u91 91),Z890,Z890⟩,⟨(R Z1734 u42 42),(R (R Z5622 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2692,(R Z6530 u64 64),Z2692,Z2692⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33286 ok33286)
