import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248886969) (lf 7305658333195195957270) (lf 90117)) (node (lf 999903581216882830) (lf 918833289090400308) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 9224218816401005428890) (lf 112162668904506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8265118743802991411352) (lf 140752723623998) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1384601) (lf 3260681) (lf 8560027928508030550048) (lf 1384601)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858438) (lf 131956697071716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 827491) (lf 6789095450437302304780) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3277113) (lf 8560226089090658467876) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 1135026961925505114) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415751) (lf 1022421578413490188) (lf 14027415751) (lf 14027415751)) (node (lf 811051) (lf 7231799294908138962958) (lf 811051) (lf 811051))) (node (node (lf 14563877015) (lf 3424613) (lf 108864268189756) (lf 14563877015)) (node (lf 101716973625493) (lf 102266661453876) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544182333624451366932) (lf 1022424878290599968) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303419347177) (lf 87970862596116) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1204359) (lf 2072701) (lf 7674692293861860409366) (lf 1204359)) (node (lf 3422904355) (lf 981884783251111990) (lf 3422904355) (lf 3422904355)) (node (lf 34638576148527) (lf 9371909862027747311674) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 16846028880) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403045515) (lf 3195157) (lf 7674674284960909033504) (lf 10403045515)) (node (lf 12416524453) (lf 981896877879017548) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 8855446073854818779212) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 7674584201973245181964) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161207443) (lf 3260741) (lf 7674728331454972461094) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 1144039658738401380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1022425976594284558) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1663147) (lf 90169483231246) (lf 1663147) (lf 1663147))) (node (node (lf 12550627475) (lf 3408241) (lf 8560226103384309628990) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 9371864822732938641460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098997070629994644) (lf 1130507971080994852) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 958547) (lf 7674674278363839266836) (lf 958547) (lf 958547)))) (node (node (node (lf 1351813) (lf 69826975096895) (lf 118757322850326) (lf 1351813)) (node (lf 10773348927599102173188) (lf 981886982408585274) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97322144410151951708749891) (lf 125358016593996) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587355) (lf 1044959923018727518) (lf 17114587355) (lf 17114587355))) (node (node (lf 1187981) (lf 3211553) (lf 108862389141536) (lf 1187981)) (node (lf 12550791339) (lf 1026937269984591879) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 8412724221582542372950) (lf 6107521091) (lf 6107521091)) (node (lf 1044962122311188646) (lf 8191183108030599725068) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14295441557) (lf 3342673) (lf 103365904662576) (lf 14295441557)) (node (lf 1466419) (lf 8264961095818015064110) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 1022425976996937748) (lf 16174948557) (lf 16174948557)) (node (lf 2072813) (lf 107761669537806) (lf 2072813) (lf 2072813))) (node (node (lf 12684796045) (lf 3416479) (lf 8560226106682844512324) (lf 12684796045)) (node (lf 31339772813337) (lf 9298194940028278063156) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 1022435873809694758) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 7969930269934786052116) (lf 1859763) (lf 1859763)))) (node (node (node (lf 335897) (lf 17249050865) (lf 114359544709146) (lf 335897)) (node (lf 88859811084653856798556166) (lf 14362001415) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 126458199326806) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 6051198665889813790732) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2214731791) (lf 3457327) (lf 7674638258362913259556) (lf 2214731791)) (node (lf 15906349221) (lf 1035945571099918422) (lf 15906349221) (lf 15906349221)) (node (lf 12248998395249496195084) (lf 9372081016405773746266) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257865) (lf 8560262104693537964044) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429905047) (lf 3391835) (lf 8560136028093227171896) (lf 14429905047)) (node (lf 1482805) (lf 9371900848231422787630) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1022407285701640218) (lf 5839167571) (lf 5839167571)) (node (lf 2089199) (lf 7674521155976508391444) (lf 2089199) (lf 2089199))) (node (node (lf 14966841505) (lf 11677319173) (lf 1153043563685855302) (lf 14966841505)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691760790363645214744) (lf 1022424879901212728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980549813) (lf 6493974572352735019030) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 155659) (lf 140753864818872) (lf 6789194535126662774806) (lf 155659)) (node (lf 158336117121048) (lf 1026919677798285319) (lf 158336117121048) (lf 158336117121048)) (node (lf 173726931304500) (lf 123157785346106) (lf 173726931304500) (lf 173726931304500)) (node (lf 12765696389844703002698) (lf 1022435875822960708) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 1138699) (lf 3195149) (lf 7305658338692754096160) (lf 1138699)) (node (lf 7046766631) (lf 16912449541) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 138553901154406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 6125039685380314759180) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3440955) (lf 6789194543922755797030) (lf 1204243)) (node (lf 105015240155303) (lf 1026943869403299936) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730823) (lf 1022435872064864268) (lf 16040730823) (lf 16040730823)) (node (lf 1941731) (lf 6051252710184853962766) (lf 1941731) (lf 1941731))) (node (node (lf 12416458905) (lf 3408231) (lf 118759872987196) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 117659824472116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 10738229280) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419314385) (lf 6789140490831622602772) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 1711436586065756220) (lf 7305793441184017317910) (lf 1335435)) (node (lf 12013838499) (lf 1080963975053443126) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 9371927876426256826426) (lf 105015911309487) (lf 105015911309487)) (node (lf 1576329145188302934) (lf 15235481688) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 13624369291) (lf 3326229) (lf 7674692299359418548256) (lf 13624369291)) (node (lf 15637881001) (lf 1026932874287022156) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 9372026965513663807564) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 6494001588452941152268) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1220629) (lf 3227975) (lf 8560226090190170095654) (lf 1220629)) (node (lf 1369121227842846736) (lf 1144040758250029158) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62127843418185) (lf 1044959917650018318) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 91268994875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627467) (lf 3359091) (lf 1153040264614051902) (lf 12550627467)) (node (lf 105015777091735) (lf 8043744285419708792884) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317923927) (lf 1022435873675477028) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 103364025614356) (lf 974899) (lf 974899)))) (node (node (node (lf 188423) (lf 14093884496544365527102) (lf 17181098006) (lf 188423)) (node (lf 15369281699) (lf 1144016568389681159) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 139651667968076) (lf 14161600707) (lf 14161600707)) (node (lf 1827031) (lf 140753059471464) (lf 1827031) (lf 1827031))) (node (node (lf 1215980696489771014) (lf 3359011) (lf 8191291205416773091360) (lf 1215980696489771014)) (node (lf 11879669925) (lf 1135023663256404052) (lf 11879669925) (lf 11879669925)) (node (lf 14698520779) (lf 9371972927815693402198) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 104463000387596) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832447000599) (lf 3490133) (lf 107763951239216) (lf 47832447000599)) (node (lf 3959873587) (lf 8043618181331607306286) (lf 3959873587) (lf 3959873587)) (node (lf 16175079633) (lf 1044959918052671508) (lf 16175079633) (lf 16175079633)) (node (lf 8523751535) (lf 114358739402766) (lf 8523751535) (lf 8523751535))) (node (node (lf 103364831690892) (lf 3539325) (lf 127556503011396) (lf 103364831690892)) (node (lf 1405154423445192728) (lf 102266795671606) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 999917878962176198) (lf 140752723427366) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389566565) (lf 1153035863748902932) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1106053) (lf 1157564759124345056) (lf 122056126218266) (lf 1106053)) (node (lf 127004935774371) (lf 14630469639) (lf 127004935774371) (lf 127004935774371)) (node (lf 125908377215173) (lf 123159932829786) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473613) (lf 3244337) (lf 7674674287159932289060) (lf 3288473613)) (node (lf 1062952877965000868) (lf 1135024762902249558) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12249124497688531337228) (lf 9372081021903331885156) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15638241449) (lf 1153043559793541132) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214797335) (lf 3539291) (lf 107764488110136) (lf 2214797335)) (node (lf 33538930286613) (lf 9371909855430677545006) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698586323) (lf 1130507970409906202) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 1153003977911222292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819062927) (lf 981880385204600878) (lf 122059750096976) (lf 12819062927)) (node (lf 94905178124558541550665754) (lf 8486421108292781178934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 15235219512) (lf 14564384981) (lf 14564384981)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548883) (lf 1024123) (lf 7674638250666331865110) (lf 548883)) (node (lf 1319057) (lf 1144013269854748679) (lf 1319057) (lf 1319057)) (node (lf 1548475) (lf 138550948364346) (lf 1548475) (lf 1548475)) (node (lf 104576584825607806998102042) (lf 1022431477910601798) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1812062219) (lf 3326221) (lf 8560036935707285307424) (lf 1812062219)) (node (lf 3825606697) (lf 17046683653) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 139654889193596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3309885) (lf 7010591501604692099110) (lf 1812127763)) (node (lf 105015105904807) (lf 1144037459110920197) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040730767) (lf 140754333827084) (lf 16040730767) (lf 16040730767)) (node (lf 1958115) (lf 6936696425724523053070) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707987) (lf 3178857) (lf 7674728344649111994430) (lf 50031738707987)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1022439171941974048) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014928) (lf 8560027921910960783380) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597603) (lf 141304224719037) (lf 8560172038198548529174) (lf 1597603)) (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 8486529196882861523002) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 140752723837016) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797105876965343236) (lf 3277079) (lf 104464342564896) (lf 9887797105876965343236)) (node (lf 3959808043) (lf 1144026464464650316) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9298185950421209350228) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 7231916387398939181068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182981044251920580612) (lf 3375437) (lf 127554489745446) (lf 10182981044251920580612)) (node (lf 11879702697) (lf 1144052852877934716) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 1022405086275698708) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 8560081961807954444302) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805797005) (lf 3506547) (lf 1153043563148984382) (lf 10805797005)) (node (lf 100617327796375) (lf 9298140896832749518900) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1022413883576811558) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056437) (lf 1153025968144105492) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1237127) (lf 1153061709118554334) (lf 7674584209669826576410) (lf 1237127)) (node (lf 125906229469349) (lf 13690830855) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128323) (lf 125358553464916) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018385) (lf 6493893502061884063756) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187983) (lf 3227941) (lf 122056528871456) (lf 1187983)) (node (lf 11476967565) (lf 1144030862645379156) (lf 11476967565) (lf 11476967565)) (node (lf 1663115) (lf 9372026971011221946454) (lf 1663115) (lf 1663115)) (node (lf 62129454227497) (lf 8560172032700990390284) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10256777044238889312262) (lf 3490135) (lf 8560181059691454447664) (lf 10256777044238889312262)) (node (lf 12148170915) (lf 117659421818926) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1022408384944848918) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 8191327224318187470862) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805797007) (lf 3441023) (lf 8191291226307494019142) (lf 10805797007)) (node (lf 12416639157) (lf 112162400469046) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 1022431476434206768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564533) (lf 122055723565076) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1646727) (lf 3260675) (lf 6125057710773940551712) (lf 1646727)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670170696942895236) (lf 138553095848026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441441) (lf 5903633720499123699724) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5436219409) (lf 3522869) (lf 8560136017098110894116) (lf 5436219409)) (node (lf 1062952877964951692) (lf 1008926172358901850) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912724033677) (lf 1022398488668962828) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 6493920524759159963662) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 3318163) (lf 114361557975096) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 9371954891426951331886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 15234973722) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 6125039689778361270292) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14966513807) (lf 1144009971924451374) (lf 122060286967896) (lf 14966513807)) (node (lf 105016045559979) (lf 8486466144289054965814) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384921) (lf 1022425979681292348) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 1153009475603660822) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204357) (lf 2072827) (lf 7674674279463350894614) (lf 1204357)) (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 8043744288718243676218) (lf 16980091061) (lf 16980091061)) (node (lf 1126020317460381850) (lf 1044959921408114758) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 9597722763) (lf 3260687) (lf 7674638256163890004000) (lf 9597722763)) (node (lf 11879653543) (lf 954875280114745420) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 8265123241897275113548) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 8191075021639542636556) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3457347) (lf 103365233573926) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1035953267681312868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 1022407284896333838) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859787) (lf 8191075022739054264334) (lf 1859787) (lf 1859787))) (node (node (lf 1269907) (lf 3391851) (lf 1153030369009254462) (lf 1269907)) (node (lf 34638307581975) (lf 8043699249423435006004) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 1022413883442593828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464106941382832) (lf 7674638249566820237332) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 303109) (lf 1153060609606975676) (lf 7969930271034297679894) (lf 303109)) (node (lf 10773132748219717271556) (lf 918836587491065914) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 15571116136) (lf 17114603743) (lf 17114603743))) (node (node (lf 9731940491) (lf 3195163) (lf 7674728328156437577760) (lf 9731940491)) (node (lf 1400995) (lf 981901276059746388) (lf 1400995) (lf 1400995)) (node (lf 15638077641) (lf 8412697199984778100822) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268876947) (lf 3178833) (lf 7674674293757002055728) (lf 10268876947)) (node (lf 132503030849681) (lf 8412526041208705155118) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716473473078722576) (lf 1022420479438716948) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980484325) (lf 8560117990604973473806) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684845197) (lf 3187075) (lf 8560181070686570725444) (lf 12684845197)) (node (lf 855785096552431766) (lf 9371954894725486215220) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215151174) (lf 1130507971215212582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 7674737328758622568468) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335879) (lf 17249067261) (lf 1153018271965249562) (lf 335879)) (node (lf 30239724216359) (lf 14227767303) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 139652204838996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 78074720927756) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11745222795) (lf 3227943) (lf 7231871364596804927524) (lf 11745222795)) (node (lf 12685025421) (lf 1008923973335646294) (lf 12685025421) (lf 12685025421)) (node (lf 44535388921925) (lf 8486529214475047567450) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404901) (lf 8560226075896518934540) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118209782161559) (lf 3277145) (lf 127555160834096) (lf 118209782161559)) (node (lf 12282388627) (lf 126455514972206) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 1022435872735952918) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194287) (lf 1153043559927758862) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819112087) (lf 1105925) (lf 8560262136579375169606) (lf 12819112087)) (node (lf 12416622745) (lf 123157516910646) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 140752723509296) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007253) (lf 1153049057888632852) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1646725) (lf 3383707) (lf 7231862355198526914592) (lf 1646725)) (node (lf 8486285992611741450374) (lf 15301640199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 131956428636256) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564909216) (lf 7674521151578461880332) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 14026940559) (lf 3522871) (lf 7674737337554715590692) (lf 14026940559)) (node (lf 34637904994343) (lf 1035947770123173978) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1022407284762116108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 8559955861018387841038) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3490145) (lf 17181376568) (lf 5973155865)) (node (lf 103915996995733) (lf 8412535051706494795828) (lf 103915996995733) (lf 103915996995733)) (node (lf 8043744303020015894674) (lf 1022413883174158368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363561) (lf 7231844334202947633172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999887088542466190) (lf 12080685108) (lf 17181687902) (lf 999887088542466190)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1044959920737026108) (lf 14564368585) (lf 14564368585)) (node (lf 17248985273) (lf 7674584207470803320854) (lf 17248985273) (lf 17248985273)))))) (node (node (node (node (node (lf 90119) (lf 17248755897) (lf 7674593214670058078230) (lf 90119)) (node (lf 1318945) (lf 954862085975212084) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 140754334236734) (lf 1794139) (lf 1794139))) (node (node (lf 1646745) (lf 3293449) (lf 1153011675298037792) (lf 1646745)) (node (lf 2751782949) (lf 16107044869) (lf 2751782949) (lf 2751782949)) (node (lf 127007083520195) (lf 138553766936676) (lf 127007083520195) (lf 127007083520195)) (node (lf 843875) (lf 7674539165976971395084) (lf 843875) (lf 843875))) (node (node (lf 14027071633) (lf 3309881) (lf 1153035864822644772) (lf 14027071633)) (node (lf 91277957943850287122169870) (lf 1144034161046044762) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966989003) (lf 1022424876948422668) (lf 14966989003) (lf 14966989003)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443))) (node (node (lf 10805780629) (lf 3457381) (lf 114361826410556) (lf 10805780629)) (node (lf 103915996881045) (lf 7896044232040197341236) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623764) (lf 1022425977802244128) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057856721) (lf 8560009907512451268628) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335431) (lf 68727329366077) (lf 103364159832086) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 1008906381015384118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 8265123232001670463546) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1022439175163199568) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11476787339) (lf 3227925) (lf 101165807632416) (lf 11476787339)) (node (lf 15637749925) (lf 981896878013235276) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 90169349013516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013756563) (lf 3342661) (lf 107763280150566) (lf 12013756563)) (node (lf 1450033) (lf 1080990363332509798) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 1022431474152505358) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023323630321834) (lf 8560027918612425900046) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12550627467) (lf 3441009) (lf 1153035866567475262) (lf 12550627467)) (node (lf 105015777091763) (lf 8412670159695316156468) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 1022424878559035428) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 101165002326036) (lf 958515) (lf 958515)))) (node (node (node (lf 1613957) (lf 14093884496544902529118) (lf 8560262110191096102934) (lf 1613957)) (node (lf 11342749859) (lf 1035930177802911802) (lf 11342749859) (lf 11342749859)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 1827035) (lf 140752387334238) (lf 1827035) (lf 1827035))) (node (node (lf 13758505101) (lf 3244321) (lf 8560181050895361425440) (lf 13758505101)) (node (lf 11745452171) (lf 1035944471454072916) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 8486511197877514797142) (lf 6107521035) (lf 6107521035)) (node (lf 1071983720075411622) (lf 8560117989505461846028) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14295670933) (lf 3375445) (lf 104465416306736) (lf 14295670933)) (node (lf 3691421747) (lf 8486322024702932336686) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1022431474555158548) (lf 14027432081) (lf 14027432081)) (node (lf 1941709) (lf 7674737325460087685134) (lf 1941709) (lf 1941709))) (node (node (lf 846764701211852940) (lf 3441021) (lf 8191327254005001420868) (lf 846764701211852940)) (node (lf 11511025036863824265240) (lf 9371981916323250487348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881991) (lf 15235072038) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 114359142055956) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598041) (lf 17249050849) (lf 8560226083593100328986) (lf 598041)) (node (lf 88859811120682653817520134) (lf 14362402902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182403) (lf 131955757547606) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490649) (lf 6493920523659648335884) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3288473615) (lf 3522863) (lf 96768029491236) (lf 3288473615)) (node (lf 15906152589) (lf 1080981567239487574) (lf 15906152589) (lf 15906152589)) (node (lf 100344827885064449117683724) (lf 9371972933313251541088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257833) (lf 122055186694156) (lf 15638257833) (lf 15638257833))) (node (node (lf 7896026202252887867526) (lf 3440987) (lf 104465953177656) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 8412679163596036030510) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107603027) (lf 1022408385213284378) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 7969669061156398088212) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111055) (lf 11678031918) (lf 1153049061244076102) (lf 10403111055)) (node (lf 33539064422427) (lf 139650191573046) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438467608) (lf 1022425979412856888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547861) (lf 6789122477532624715798) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286731) (lf 140753864687800) (lf 6936768487716607623190) (lf 286731)) (node (lf 158336117121040) (lf 1080962875541815348) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685107381) (lf 125356808634426) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844703002650) (lf 15235317828) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 1006739467) (lf 3244301) (lf 7674593220167616217120) (lf 1006739467)) (node (lf 3288670245) (lf 16912523388) (lf 3288670245) (lf 3288670245)) (node (lf 14430036163) (lf 139653412798566) (lf 14430036163) (lf 14430036163)) (node (lf 1892579) (lf 6493974566855176880140) (lf 1892579) (lf 1892579))) (node (node (lf 1543675923) (lf 3473723) (lf 7674638259462424887334) (lf 1543675923)) (node (lf 97318524477583) (lf 1035951068658057312) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027382927) (lf 15234859020) (lf 14027382927) (lf 14027382927)) (node (lf 2056429) (lf 6125039686479826386958) (lf 2056429) (lf 2056429))) (node (node (lf 14563942553) (lf 3424615) (lf 122058407919676) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 119858847760436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530389) (lf 15235022880) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419314353) (lf 7231862348601457147924) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597579) (lf 1711436586065690684) (lf 7674728322658879438870) (lf 1597579)) (node (lf 11476983971) (lf 1135007170581987382) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 8855446063959214129210) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 16846094424) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7453250302387237781643) (lf 3162391) (lf 103364830920736) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 1035940073541779532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 7231871351402665394188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801122323) (lf 3260743) (lf 1153035864956862502) (lf 46732801122323)) (node (lf 1369155862660497448) (lf 1144046255673950320) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 62128917192781) (lf 140752723230734) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 6789194530728616263694) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111115) (lf 3391859) (lf 122058542137406) (lf 14698111115)) (node (lf 101717107859607) (lf 8265105214304626065460) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 15235055652) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 8560136008302017871892) (lf 811091) (lf 811091)))) (node (node (node (lf 319495) (lf 115457101795695841518534718) (lf 1153043560464629782) (lf 319495)) (node (lf 125906229436579) (lf 1144016568994218042) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 117661971955796) (lf 14161633475) (lf 14161633475)) (node (lf 17114587351) (lf 5460875833932270125068) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448974183116652550) (lf 3522851) (lf 8560226086891635212320) (lf 9961448974183116652550)) (node (lf 12685025451) (lf 1135023662652096519) (lf 12685025451) (lf 12685025451)) (node (lf 13758980235) (lf 8855473100950141190230) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 1153025967607234572) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10256632912558071889926) (lf 3539285) (lf 8560172052492199690288) (lf 10256632912558071889926)) (node (lf 3691405347) (lf 8264979110216524578862) (lf 3691405347) (lf 3691405347)) (node (lf 15101206673) (lf 140752723279892) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 8560226076996030562318) (lf 7584210991) (lf 7584210991))) (node (node (lf 103364428988556) (lf 3359103) (lf 17181474884) (lf 103364428988556)) (node (lf 1405154423310975000) (lf 8043618185729653817398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962176150) (lf 1022420481317765168) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389566549) (lf 118757188632596) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1187975) (lf 3162371) (lf 127553684439066) (lf 1187975)) (node (lf 100617059377319) (lf 14630838362) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 81373255860236) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5435957261) (lf 3309873) (lf 101166076067876) (lf 5435957261)) (node (lf 1062946280492531852) (lf 1144031962022789206) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724082885) (lf 9372081023002843512934) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145161) (lf 1153049057351761932) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410071) (lf 3162463) (lf 8560172056890246201400) (lf 3825410071)) (node (lf 31339638464533) (lf 8412697177994545545262) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 1022425977399590938) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 7674539170375017906196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14966546575) (lf 981880385338818606) (lf 127557308317776) (lf 14966546575)) (node (lf 94905178115550791936065562) (lf 9298077847537477845046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441764505) (lf 1044959920468590648) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800663) (lf 7969714098252183502870) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548899) (lf 1040507) (lf 96767089967126) (lf 548899)) (node (lf 1843361) (lf 1144013270459334708) (lf 1843361) (lf 1843361)) (node (lf 16980091067) (lf 139650460008506) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868874) (lf 1022435875957178438) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 2885804043) (lf 3162383) (lf 1153012774809681952) (lf 2885804043)) (node (lf 7046832169) (lf 17046741118) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 8412670172889455689804) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 7305631306099873546252) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3422773267) (lf 3350935) (lf 7674674288259443916838) (lf 3422773267)) (node (lf 105015105872015) (lf 1144037459580928096) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 1022398488803180558) (lf 13624729743) (lf 13624729743)) (node (lf 2056431) (lf 7231844330904412749838) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707979) (lf 3260777) (lf 107764890763326) (lf 50031738707979)) (node (lf 34638441930791) (lf 131953475846196) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 1044959918857977888) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445818464107210014896) (lf 7010510426915794632724) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 7158066364012550996100) (lf 141304224653501) (lf 7674737329858134196246) (lf 7158066364012550996100)) (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 8855464078357723643962) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 140754334449752) (lf 15101321431) (lf 15101321431))) (node (node (lf 1207006482449645572) (lf 3293463) (lf 8191210140623480274976) (lf 1207006482449645572)) (node (lf 3959775267) (lf 1144026464598868044) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 9371972926716181774420) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 83418980840614172431630340) (lf 3440973) (lf 17181229094) (lf 83418980840614172431630340)) (node (lf 11879702673) (lf 98967723868206) (lf 11879702673) (lf 11879702673)) (node (lf 62128917192721) (lf 1022407285298987028) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 1153018271159943182) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684894363) (lf 3539315) (lf 1153049060707205182) (lf 12684894363)) (node (lf 855785096552530086) (lf 9371927873127721943092) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65427317907527) (lf 1022418281623388198) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007267) (lf 7674728321559367811092) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1368199) (lf 1153061709118554302) (lf 8560027925209495666714) (lf 1368199)) (node (lf 15369412773) (lf 13691314252) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 126458065109076) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 6789041407241773760524) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11745239183) (lf 3260709) (lf 127554087092256) (lf 11745239183)) (node (lf 12684976269) (lf 981902375437156438) (lf 12684976269) (lf 12684976269)) (node (lf 14698504387) (lf 9372081014206750490710) (lf 14698504387) (lf 14698504387)) (node (lf 13282128667113555558440) (lf 8560181039900245147660) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118207768879251) (lf 3178841) (lf 114361021104176) (lf 118207768879251)) (node (lf 12148170899) (lf 119858445107246) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 1022420479572934678) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 122055320911886) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819112091) (lf 3473791) (lf 8560226107782356140102) (lf 12819112091)) (node (lf 12416639145) (lf 116560447045686) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1022435874480783408) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 127553281785876) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1187973) (lf 3416479) (lf 6493992592248802672672) (lf 1187973)) (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 139652607492186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 6493929530858903093260) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9731956877) (lf 3408183) (lf 1153025969217847332) (lf 9731956877)) (node (lf 1433647) (lf 1026940570734198874) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1022399588180606988) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 6789068429939049660430) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3375457) (lf 8560226100085774745656) (lf 5972893717)) (node (lf 103916265447603) (lf 9371972905825460846638) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1022439171539320858) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 6493974571253223391252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14966841495) (lf 819754097153851444) (lf 127557845188696) (lf 14966841495)) (node (lf 105016045559963) (lf 9298122883533751631926) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622493385) (lf 1022431477239513148) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986667575) (lf 6493992586751244533782) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 101165136543766) (lf 1335429)) (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (node (lf 16980091061) (lf 8265105217603160948794) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 140752723689542) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10403029131) (lf 3293455) (lf 96767761055776) (lf 10403029131)) (node (lf 12416524455) (lf 954875280248963148) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 8486484170782192386124) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 8560009903114404757516) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3490115) (lf 7231979452087373643814) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 1080989263820882020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 1022408384407977998) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859755) (lf 8560009904213916385294) (lf 1859755) (lf 1859755))) (node (node (lf 1269899) (lf 3457387) (lf 7969930293024530235454) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 8265060178308352278580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070630109332) (lf 1022418281489170468) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818463007429755056) (lf 96766955749396) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 565253) (lf 1153060609606910140) (lf 114359276273686) (lf 565253)) (node (lf 10773348921001831055364) (lf 918836587625283642) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1144019321196298414) (lf 117661435084876) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 14967070935) (lf 2097251) (lf 14967070935) (lf 14967070935))) (node (node (lf 1155211) (lf 3244315) (lf 107762877497376) (lf 1155211)) (node (lf 1532075) (lf 1008922873689800788) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 8486484176279750525014) (lf 15638143177) (lf 15638143177)) (node (lf 1071984270166999238) (lf 7231952416195958210572) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12147925139) (lf 3211601) (lf 101166881374256) (lf 12147925139)) (node (lf 16174686377) (lf 9297969756748374245422) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461164236816) (lf 1022421578950361108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676941) (lf 103363622961166) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805747853) (lf 3219847) (lf 1153030369411907652) (lf 10805747853)) (node (lf 855784546461073558) (lf 8486529193584326639668) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151126) (lf 1022424878693253158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7969885233938512265236) (lf 2056403) (lf 2056403)))) (node (node (node (lf 204817) (lf 141304359002337) (lf 103364428267546) (lf 204817)) (node (lf 56628003266595) (lf 14228185172) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681115941660810297348) (lf 119861129461846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315872) (lf 8559928838321111941132) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433743) (lf 3309863) (lf 7674593222366639472676) (lf 1433743)) (node (lf 15906349233) (lf 1026938371710943318) (lf 15906349233) (lf 15906349233)) (node (lf 59928820162629) (lf 9371972930014716657754) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257893) (lf 1153035863212032012) (lf 15638257893) (lf 15638257893))) (node (node (lf 12282159251) (lf 3293529) (lf 17181311024) (lf 12282159251)) (node (lf 12550824099) (lf 131953073193006) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 15234940950) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966595735) (lf 819750798618968110) (lf 1153040265150922822) (lf 14966595735)) (node (lf 833265998702641304) (lf 125356540198966) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348761) (lf 1022420481854636088) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007221) (lf 8559982887014198624278) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1253521) (lf 3178761) (lf 7305649331493499338784) (lf 1253521)) (node (lf 8486322021408760414342) (lf 15301927012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027664485213765386246) (lf 138553498501216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1153045214564843680) (lf 82472767504396) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10805715085) (lf 3178809) (lf 8560181053094384680996) (lf 10805715085)) (node (lf 26941189316623) (lf 1080983766262743130) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 1022408384273760268) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909387) (lf 5903633721598635327502) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 3514795) (lf 104466221613116) (lf 10268893333)) (node (lf 99517816152213) (lf 8486322028001467220020) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1022418281220735008) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 7305631310497920057364) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581619568790) (lf 12080021511) (lf 17181769832) (lf 999903581619568790)) (node (lf 9224227824150620029098) (lf 9298194941127789690934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 140752723607612) (lf 14564368537) (lf 14564368537)) (node (lf 16443580633) (lf 90170020102166) (lf 16443580633) (lf 16443580633)))))) (node (node (node (node (node (lf 155655) (lf 15638143161) (lf 91269531746326) (lf 155655)) (node (lf 158331889188880) (lf 1008905279020367879) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 52232909840411) (lf 1022425980218163268) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1646761) (lf 3326217) (lf 6789149504627947126816) (lf 1646761)) (node (lf 3288670247) (lf 16107217008) (lf 3288670247) (lf 3288670247)) (node (lf 14430052551) (lf 139653278580836) (lf 14430052551) (lf 14430052551)) (node (lf 811075) (lf 8559982881516640485388) (lf 811075) (lf 811075))) (node (node (lf 14027202705) (lf 3359035) (lf 127554355527716) (lf 14027202705)) (node (lf 91277957943849737030778894) (lf 1144034161180262490) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027415695) (lf 1022425976460066828) (lf 14027415695) (lf 14027415695)) (node (lf 109412288176133264657432618) (lf 7674521152677973508110) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393365) (lf 3506533) (lf 8560226102284798001212) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 1022431475360464928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347153) (lf 1153009475469443092) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1597575) (lf 1711436586065756268) (lf 104463671476246) (lf 1597575)) (node (lf 11208532131) (lf 1035927978779656246) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 8855419042361449857082) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624270987) (lf 3277077) (lf 8560118000500578123808) (lf 13624270987)) (node (lf 12416589993) (lf 1008918475643289676) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9298185946023162839116) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 8191093036038052151308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161240211) (lf 3162439) (lf 8560181054193896308774) (lf 14161240211)) (node (lf 62125695688745) (lf 1135033558995271782) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 1022435872199081998) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 6494001589552452780046) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698373275) (lf 3457393) (lf 118760007204926) (lf 14698373275)) (node (lf 101717107957911) (lf 9298113875234985246772) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721043) (lf 1022425978070679588) (lf 52232775721043) (lf 52232775721043)) (node (lf 974947) (lf 8560117993903508357140) (lf 974947) (lf 974947)))) (node (node (node (lf 1105927) (lf 14093884496544902529086) (lf 122055857782806) (lf 1105927)) (node (lf 99517145063587) (lf 1135009369605242938) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 131955086458956) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 140752723886174) (lf 17114587355) (lf 17114587355))) (node (node (lf 1679501) (lf 3277089) (lf 7969930276531855818784) (lf 1679501)) (node (lf 12550758563) (lf 1035944471588290644) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 8855446079352376918102) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 7305793455477668479024) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 8855256906177794457646) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 1022435872601735188) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 108861181181966) (lf 1957999) (lf 1957999))) (node (node (lf 87971266199692) (lf 3473789) (lf 1153040265016705092) (lf 87971266199692)) (node (lf 1405154423445291048) (lf 9372026952319524274228) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 122610110881943) (lf 1022439172344627238) (lf 122610110881943) (lf 122610110881943)) (node (lf 1126034062429536434) (lf 8191291198819703324692) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 598057) (lf 141304224686305) (lf 1153035864151556122) (lf 598057)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (node (lf 117111747322053) (lf 138552827412566) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179297) (lf 6789068428839538032652) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5435957263) (lf 3178801) (lf 8560081973902582349860) (lf 5435957263)) (node (lf 15906349197) (lf 1135024762768031830) (lf 15906349197) (lf 15906349197)) (node (lf 12249124497688531386380) (lf 8855473108646722584676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175145189) (lf 127552744914956) (lf 16175145189) (lf 16175145189))) (node (node (lf 1253401) (lf 3473755) (lf 1153025970560024632) (lf 1253401)) (node (lf 29140480991253) (lf 8855401021365870575662) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 1022420479841370138) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 82473304375316) (lf 1958063) (lf 1958063))) (node (node (lf 12819062935) (lf 11678048302) (lf 118761215164496) (lf 12819062935)) (node (lf 32439015923739) (lf 8265060179407863906358) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691792317210304249880) (lf 1022431476971077688) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443547829) (lf 7231844335302459260950) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548875) (lf 134155989614776) (lf 7231916392896497319958) (lf 548875)) (node (lf 1297089471455625232) (lf 1144013269854748677) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 126456320278586) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844702937114) (lf 1044959921273897028) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 1812045835) (lf 3260685) (lf 91270202834976) (lf 1812045835)) (node (lf 3825541157) (lf 16912449543) (lf 3825541157) (lf 3825541157)) (node (lf 15503777987) (lf 138554572243056) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 6789122472035066576908) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 3506491) (lf 96768163708966) (lf 1812111379)) (node (lf 105015240155279) (lf 1080987064797626464) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845521) (lf 1022439170599796748) (lf 16040845521) (lf 16040845521)) (node (lf 1941707) (lf 6493974567954688507918) (lf 1941707) (lf 1941707))) (node (node (lf 14564139161) (lf 3457383) (lf 127555966140476) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 16845635616) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 7674584206371291693076) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 14020088513050675347516) (lf 7969876227838769135638) (lf 1335443)) (node (lf 12013854883) (lf 1144014369836744758) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 9298167921729048674362) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 1022439175700070488) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155085) (lf 3211543) (lf 7674701306558673305632) (lf 1155085)) (node (lf 1400875) (lf 1135019265209892940) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9371909876321398472788) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 7674593209172499939340) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3293511) (lf 8560262118987189125158) (lf 46732801155093)) (node (lf 11216124826914795094032) (lf 1144052852743716988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750395921) (lf 140754333843470) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315693645) (lf 7674638246268285353998) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698373275) (lf 3424627) (lf 127556100358206) (lf 14698373275)) (node (lf 105015642841255) (lf 9371909858729212428340) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 1022439172210409508) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 7674701299961603538964) (lf 811059) (lf 811059)))) (node (node (node (lf 581639) (lf 141304358887615) (lf 7674566195271317061658) (lf 581639)) (node (lf 12148088997) (lf 13690830853) (lf 12148088997) (lf 12148088997)) (node (lf 8338874188302428700867) (lf 119860995244116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2089183) (lf 5534662810227242549260) (lf 2089183) (lf 2089183))) (node (node (lf 1215997189231337478) (lf 3178789) (lf 118757993938976) (lf 1215997189231337478)) (node (lf 11879669901) (lf 1135023663390621780) (lf 11879669901) (lf 11879669901)) (node (lf 1663171) (lf 9298194958719975735382) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 7674728317161321299980) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10256777027746147745798) (lf 3408215) (lf 7674737344151785357360) (lf 10256777027746147745798)) (node (lf 12282405043) (lf 112161863598126) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 1022401787874983958) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 1153035863346249742) (lf 8523735143) (lf 8523735143))) (node (node (lf 103364831641740) (lf 3383707) (lf 7969930297422576746566) (lf 103364831641740)) (node (lf 101717107974313) (lf 8264979114614571089974) (lf 101717107974313) (lf 101717107974313)) (node (lf 972895731106496662) (lf 1022424879364341808) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 8560262109091584475156) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1253511) (lf 3195139) (lf 17181130778) (lf 1253511)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 126458467762266) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 8191020978444014092300) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3288604689) (lf 3375413) (lf 8560118002699601379364) (lf 3288604689)) (node (lf 1062952877965000844) (lf 1144031962157006934) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082829) (lf 9372081028500401651824) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145129) (lf 5534689832924518449166) (lf 16175145129) (lf 16175145129))) (node (node (lf 5972893719) (lf 3244383) (lf 7674737348549831868472) (lf 5972893719)) (node (lf 33538661720085) (lf 9298140893534214635566) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 1022431474957811738) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 84672327663636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966841499) (lf 1080959577006932014) (lf 17181573200) (lf 14966841499)) (node (lf 94905178124557991190806554) (lf 9298113876334496874550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272279) (lf 1022421581634715708) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 87970996813846) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007707) (lf 1153018271696814102) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 837769595174993974) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868826) (lf 15235334214) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 2885902347) (lf 3211535) (lf 6789194540624220913696) (lf 2885902347)) (node (lf 7046897705) (lf 17046683655) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9371900864724097204300) (lf 4899528773) (lf 4899528773)) (node (lf 64328477483045) (lf 7674566187574735667212) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 10134659219) (lf 3547567) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 131404458746023) (lf 1144037459110920199) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966907023) (lf 1022399588314824718) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091))) (node (node (lf 1270046982567772170) (lf 3309929) (lf 1153029269497610302) (lf 1270046982567772170)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470204565) (lf 140752723378208) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 7674593213570546450452) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 106501) (lf 1153060609606975724) (lf 108861718052886) (lf 106501)) (node (lf 55528894275619) (lf 12482723847) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551833775) (lf 9372026955618059157562) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 15235530846) (lf 17114603743) (lf 17114603743))) (node (node (lf 1207006482650996740) (lf 3326231) (lf 1153025968949411872) (lf 1207006482650996740)) (node (lf 3959775243) (lf 963886877550231636) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 9371981933915436531796) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 96766418878476) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182981059645083369476) (lf 3457357) (lf 1153043561538371622) (lf 10182981059645083369476)) (node (lf 16174686383) (lf 7527082325669036064814) (lf 16174686383) (lf 16174686383)) (node (lf 12396644407632368042000) (lf 1022408384810631188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177933) (lf 7231952417295469838350) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 3252619) (lf 7674737355146901635140) (lf 10403094669)) (node (lf 855785096552530070) (lf 8486511179185817124916) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232641372183) (lf 1022420480646676518) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 107762072190996) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1630343) (lf 1153061709118423230) (lf 7674638252865355120666) (lf 1630343)) (node (lf 8412526037914533249156) (lf 14227767301) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 131955623329876) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 7231763265011608305676) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11745222795) (lf 3309861) (lf 17181179936) (lf 11745222795)) (node (lf 12685025445) (lf 981902375571374166) (lf 12685025445) (lf 12685025445)) (node (lf 14698504331) (lf 8412724223781565628506) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960348811304) (lf 7969930265536739541004) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12282175639) (lf 3211609) (lf 8560226095687728234544) (lf 12282175639)) (node (lf 12550856883) (lf 123156980039726) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1022425977131155478) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 127552879132686) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966595739) (lf 3506559) (lf 1153035867104346182) (lf 14966595739)) (node (lf 12416639129) (lf 117659958689846) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 15235153968) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072821) (lf 17181081620) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1253509) (lf 3514795) (lf 6789140497428692369440) (lf 1253509)) (node (lf 127005875364007) (lf 15301640197) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 125359358771296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564909264) (lf 6789077436038792790028) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10805715087) (lf 3424567) (lf 7674728330355460833316) (lf 10805715087)) (node (lf 26941189349415) (lf 1026940570868416602) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697860) (lf 1022401787203895308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893003) (lf 7674512145478718750734) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3408225) (lf 122058139484216) (lf 3825475609)) (node (lf 101716973740197) (lf 9298194936729743179822) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1022407286104293408) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488242360368) (lf 6789122476433113088020) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14966841487) (lf 837768495663366196) (lf 17181638744) (lf 14966841487)) (node (lf 103916399648923) (lf 9371909859828724056118) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272277) (lf 1022435875286089788) (lf 15101272277) (lf 15101272277)) (node (lf 17248985321) (lf 6789140491931134230550) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1597573) (lf 2056411) (lf 8560117995003019984918) (lf 1597573)) (node (lf 2885984291) (lf 918834388467810358) (lf 2885984291) (lf 2885984291)) (node (lf 2072765) (lf 8855401027962940342330) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 1022435876628267088) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3326223) (lf 8560081971703559094304) (lf 11476770955)) (node (lf 15637749927) (lf 963882479369502796) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 8412724216084984234060) (lf 5436416069) (lf 5436416069)) (node (lf 107598382910851810972958756) (lf 1153009474932572172) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403111059) (lf 3195205) (lf 104464745218086) (lf 10403111059)) (node (lf 8781505959783715651726) (lf 1135032459483644004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1022413881966198798) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056395) (lf 1153009475066789902) (lf 2056395) (lf 2056395))) (node (node (lf 1532059) (lf 3285391) (lf 114361960628286) (lf 1532059)) (node (lf 93696104730989123407855638) (lf 8412634130898297126964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1022420480512458788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974965) (lf 8560081965106489327636) (lf 974965) (lf 974965)))) (node (node (node (lf 1155205) (lf 1139548161054703804) (lf 8560226081394077073430) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 954865384510095418) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 2097379) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13758472331) (lf 3277083) (lf 8560172043696106668064) (lf 13758472331)) (node (lf 1400971) (lf 1008922873824018516) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 1071984270166999206) (lf 7674674273965792755724) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14295408787) (lf 3244369) (lf 8560118009296671146032) (lf 14295408787)) (node (lf 16174686353) (lf 100067235512366) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1130507970007253012) (lf 14027432137) (lf 14027432137)) (node (lf 1941733) (lf 104463134605326) (lf 1941733) (lf 1941733))) (node (node (lf 12684894357) (lf 3375485) (lf 7969930296323065118788) (lf 12684894357)) (node (lf 1515577) (lf 9298185932829023305780) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 1022425978204897318) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 108861583835156) (lf 2056371) (lf 2056371)))) (node (node (node (lf 335889) (lf 17249067249) (lf 104463939911706) (lf 335889)) (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 123159664394326) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 5534689831825006821388) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187857) (lf 3408175) (lf 6789194542823244169252) (lf 1187857)) (node (lf 15906250893) (lf 1026938371845161046) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 9298194960918998990938) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 118756651761676) (lf 16175145191) (lf 16175145191))) (node (node (lf 14429642899) (lf 3342681) (lf 7674692312553558081592) (lf 14429642899)) (node (lf 12550824083) (lf 138550143057966) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 1022439171270885398) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958119) (lf 6493929535256949604372) (lf 1958119) (lf 1958119))) (node (node (lf 12819112079) (lf 837765197128482862) (lf 122059079008326) (lf 12819112079)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 1022421581366280248) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 6051252714582900473878) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1384593) (lf 3211529) (lf 7674584212968361459744) (lf 1384593)) (node (lf 8486322024707362447494) (lf 15435874309) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12027736542807803314182) (lf 139653010145376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214162190496) (lf 8559964867118130970636) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11879456909) (lf 3211577) (lf 7969930278730879074340) (lf 11879456909)) (node (lf 34637904994319) (lf 1080983766396960858) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 1022413881831981068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 6124994650483552600078) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 3375461) (lf 7674728343549600366652) (lf 10805780631)) (node (lf 103916265447589) (lf 9297978767246163886132) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1022420480244023328) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363537) (lf 7674566191972782178324) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581619568782) (lf 12080701492) (lf 1153049062854688862) (lf 999903581619568782)) (node (lf 9224227824150620029082) (lf 9372026953419035902006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 1022431477373730878) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 8560027923010472411158) (lf 16443449529) (lf 16443449529)))))) (node (node (node (node (node (lf 548871) (lf 140753864818904) (lf 1153012774138593302) (lf 548871)) (node (lf 1297089471455625232) (lf 1008905281637974068) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (node (lf 50033349713947) (lf 1022431477776384068) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7379454317793767374980) (lf 3178765) (lf 7231871362397781671968) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 16107233392) (lf 3825541159) (lf 3825541159)) (node (lf 15503794375) (lf 131956831289446) (lf 15503794375) (lf 15503794375)) (node (lf 811043) (lf 6051252709085342334988) (lf 811043) (lf 811043))) (node (node (lf 7674638256168252850316) (lf 3391803) (lf 17181212708) (lf 7674638256168252850316)) (node (lf 105015240155307) (lf 1026943867054456839) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966988999) (lf 1022431474018287628) (lf 14966988999) (lf 14966988999)) (node (lf 1958125) (lf 82472901722126) (lf 1958125) (lf 1958125))) (node (node (lf 14563877013) (lf 3359079) (lf 1153035866433257532) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486509076) (lf 1022435873407041568) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303419347121) (lf 6493992585651732906004) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1204363) (lf 14020088513050675347516) (lf 1153025968278323222) (lf 1204363)) (node (lf 11476967587) (lf 1035927978913873974) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 9298140900131284402234) (lf 69823216672815) (lf 69823216672815)) (node (lf 1576329145255452758) (lf 140752723771472) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 11476885643) (lf 3293461) (lf 1153022670414479392) (lf 11476885643)) (node (lf 15637815465) (lf 1008918475777507404) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 9298239989218691383372) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 8560027917512914272268) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 114360350015526) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 1144040758115811430) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750395977) (lf 15234875406) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389533805) (lf 7010510423617259749390) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698111123) (lf 3482023) (lf 8191327250706466537534) (lf 14698111123)) (node (lf 105015777091751) (lf 9371900851529957670964) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1022431475628900388) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1153022669609173012) (lf 974931) (lf 974931)))) (node (node (node (lf 122887) (lf 14093884496544902398014) (lf 127553416003606) (lf 122887)) (node (lf 12148056227) (lf 1144016568860000314) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 138552156323916) (lf 14161584323) (lf 14161584323)) (node (lf 17114587351) (lf 140754334498910) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3326241) (lf 114359947362336) (lf 1171471)) (node (lf 12550758539) (lf 1080980467727859796) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 8560136003903971360780) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3473749) (lf 7674728336952530599984) (lf 1237015)) (node (lf 3557187619) (lf 102266258800686) (lf 3557187619) (lf 3557187619)) (node (lf 16174948553) (lf 15234924564) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 7969930266636251168782) (lf 7584211047) (lf 7584211047))) (node (node (lf 103364831690900) (lf 3506557) (lf 122058944790596) (lf 103364831690900)) (node (lf 11511025036863824265240) (lf 9372080995515052818484) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 8560226080294565445652) (lf 2007157) (lf 2007157)))) (node (node (node (lf 79791760605869320014184452) (lf 17248952545) (lf 8560262112390119358490) (lf 79791760605869320014184452)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (node (lf 125907840344261) (lf 139652339056726) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 7231790286609372577804) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 2214731789) (lf 3211569) (lf 7231952429390097743908) (lf 2214731789)) (node (lf 846773498378748044) (lf 1135024762163740679) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12249124496039062568972) (lf 9298194966416557129828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638241481) (lf 17181016076) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3490139) (lf 7674728341350577111096) (lf 1677910037)) (node (lf 33538930286629) (lf 9298122879135705120814) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 1022421579353014298) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 8559964871516177481748) (lf 1974385) (lf 1974385))) (node (node (lf 14966546583) (lf 954858787440328750) (lf 8560262142076933308496) (lf 14966546583)) (node (lf 94905178124558541550665770) (lf 8412634131997808754742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 1022435875017654328) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443416757) (lf 7305631311597431685142) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 286739) (lf 140753059381432) (lf 7305703369191469744150) (lf 286739)) (node (lf 1319065) (lf 1144013270325116980) (lf 1319065) (lf 1319065)) (node (lf 139100906021045) (lf 131953878499386) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696388194831515674) (lf 140752723673156) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 2885787659) (lf 3293453) (lf 8191102054232423186464) (lf 2885787659)) (node (lf 7046766629) (lf 16912539772) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 139654083887216) (lf 15503909063) (lf 15503909063)) (node (lf 1859747) (lf 6936696424625011425292) (lf 1859747) (lf 1859747))) (node (node (lf 3422724115) (lf 3522875) (lf 8560081975002093977638) (lf 3422724115)) (node (lf 131404458762415) (lf 1135030260460388448) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988943) (lf 1044959917515800588) (lf 14966988943) (lf 14966988943)) (node (lf 1941675) (lf 6789122473134578204686) (lf 1941675) (lf 1941675))) (node (node (lf 1269787) (lf 3539303) (lf 17181409340) (lf 1269787)) (node (lf 9002857885867424645268) (lf 125356405981236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 999887084851019808) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419117745) (lf 90169885884436) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1597587) (lf 1711436585663037500) (lf 107762206408726) (lf 1597587)) (node (lf 12013887651) (lf 1144014369970962486) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 9371954898024021098554) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321435) (lf 1044959922616074328) (lf 15101321435) (lf 15101321435))) (node (node (lf 1206973497100812292) (lf 3227927) (lf 7969849211738563002400) (lf 1206973497100812292)) (node (lf 3154468899) (lf 1135019265344110668) (lf 3154468899) (lf 3154468899)) (node (lf 15638012103) (lf 8855464092651374805076) (lf 15638012103) (lf 15638012103)) (node (lf 65427989127239) (lf 6789194529629104635916) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10182836929063844724740) (lf 3342663) (lf 122056931524646) (lf 10182836929063844724740)) (node (lf 1369155862660448272) (lf 1144052852273938439) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843418129) (lf 1022399588717477908) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501005) (lf 96766553096206) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805797013) (lf 3473779) (lf 17181425726) (lf 10805797013)) (node (lf 105015642841239) (lf 8265123228703135580212) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 1044959919126413348) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 104463537258516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1171591) (lf 141304358756543) (lf 7231862351899992031258) (lf 1171591)) (node (lf 15369314469) (lf 13691297868) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 5903597691702104670220) (lf 1843297) (lf 1843297))) (node (node (lf 11745239183) (lf 3195173) (lf 8560262115688654241824) (lf 11745239183)) (node (lf 12684976293) (lf 1144030862511161428) (lf 12684976293) (lf 12684976293)) (node (lf 1794251) (lf 9371981935014948159574) (lf 1794251) (lf 1794251)) (node (lf 62129454227529) (lf 107761535320076) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 108863462883376) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 116559910174766) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 1022405086409916438) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 118756785979406) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805797015) (lf 3408255) (lf 114362497499206) (lf 10805797015)) (node (lf 101717107974297) (lf 8855274924974350483510) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917878962077846) (lf 1022425978875985968) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7852564565) (lf 1153040261795479572) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1384583) (lf 3227907) (lf 1153049058291286042) (lf 1384583)) (node (lf 100617059360931) (lf 15033475168) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412634141899923931268) (lf 131956025983066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 8559955859918876213260) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436088337) (lf 3424565) (lf 103365099356196) (lf 5436088337)) (node (lf 1062952877562298508) (lf 1008926172224684122) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306155323589) (lf 1022395190134030348) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 5903624714399380570126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797333) (lf 3277151) (lf 108863999754296) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 8412724199592309817390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 10335576090) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 6051252713483388846100) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12819030159) (lf 1144009971790233646) (lf 1153049061915164752) (lf 12819030159)) (node (lf 105016045559987) (lf 9371900852629469298742) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384969) (lf 1022424880169648188) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 8560009908611962896406) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1138821) (lf 1007675) (lf 7231952421693516349462) (lf 1138821)) (node (lf 15100813457) (lf 12214255621) (lf 15100813457) (lf 15100813457)) (node (lf 1548469) (lf 8855392020763685584954) (lf 1548469) (lf 1548469)) (node (lf 1126021967331803290) (lf 1022439174492110918) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 5033385995) (lf 3244303) (lf 6936768493214165762080) (lf 5033385995)) (node (lf 11342766245) (lf 17046757502) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 8486466156383682871372) (lf 5436416071) (lf 5436416071)) (node (lf 57731139018789) (lf 87970325725196) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3359043) (lf 1153022670817132582) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 1035953267547095140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 1022405085873045518) (lf 16040648847) (lf 16040648847)) (node (lf 1958059) (lf 87970459942926) (lf 1958059) (lf 1958059))) (node (node (lf 1270064574753816586) (lf 3359083) (lf 108864402407486) (lf 1270064574753816586)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109380) (lf 1022408385884373028) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107209818288) (lf 6789194534027151147028) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 172037) (lf 9445872513900345131196) (lf 8560181045397803286550) (lf 172037)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325175) (lf 9372080998813587701818) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 16846143582) (lf 1843423) (lf 1843423))) (node (node (lf 9731940491) (lf 3162395) (lf 7305793446681575456800) (lf 9731940491)) (node (lf 1433771) (lf 981901275925528660) (lf 1433771) (lf 1433771)) (node (lf 14564335817) (lf 9372081013107238862932) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 8560081960708442816524) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10182981059645284720644) (lf 3490125) (lf 1153049059096592422) (lf 10182981059645284720644)) (node (lf 132503030849705) (lf 7896017207143898185774) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226405969936) (lf 1022418280415428628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974509) (lf 101164599672846) (lf 1974509) (lf 1974509))) (node (node (lf 12684845205) (lf 3449251) (lf 108864805060676) (lf 12684845205)) (node (lf 828762948696850582) (lf 9298167918430513791028) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 65427317907479) (lf 1022421580158320678) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007219) (lf 8560172037099036901396) (lf 2007219) (lf 2007219)))) (node (node (node (lf 139271) (lf 1148555359906676926) (lf 96767358402586) (lf 139271)) (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 138552693194836) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 7674485122781442850828) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1171595) (lf 3162407) (lf 7010510435711887654948) (lf 1171595)) (node (lf 11879620749) (lf 1008923973201428566) (lf 11879620749) (lf 11879620749)) (node (lf 1679437) (lf 8855446081551400173658) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 114358605185036) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14429659287) (lf 3227993) (lf 122057602613296) (lf 14429659287)) (node (lf 12282388643) (lf 125356003328046) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 1022431474689376278) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974511) (lf 17181032462) (lf 1974511) (lf 1974511))) (node (node (lf 10805764239) (lf 3539327) (lf 118760544075846) (lf 10805764239)) (node (lf 12416622761) (lf 119858981978166) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603545) (lf 1044959919931719728) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007269) (lf 1153043560330412052) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1384581) (lf 3547567) (lf 6936714450018637217824) (lf 1384581)) (node (lf 6715398561535624495238) (lf 15301910628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 7231799293808627335180) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879456911) (lf 3473719) (lf 8560172045895129923620) (lf 11879456911)) (node (lf 26941189349391) (lf 1035947769988956250) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 1022405085738827788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 892971) (lf 81373390077966) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3440993) (lf 127555697705016) (lf 5972959257)) (node (lf 103915996995749) (lf 100067638165556) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1022408385615937568) (lf 14698569875) (lf 14698569875)) (node (lf 13577312604388730732592) (lf 6936696429023057936404) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 855771900466610318) (lf 12080021509) (lf 127558247841886) (lf 855771900466610318)) (node (lf 105015911276715) (lf 9371954895824997842998) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622493337) (lf 15235252284) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248985305) (lf 6936714444521079078934) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1138823) (lf 2056379) (lf 1153022669743390742) (lf 1138823)) (node (lf 3422855203) (lf 963870384741597238) (lf 3422855203) (lf 3422855203)) (node (lf 1564735) (lf 9298122885732774887482) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 15235416144) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 13624254603) (lf 3178773) (lf 6936804522011184791584) (lf 13624254603)) (node (lf 11879653541) (lf 963882479503720524) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8486511192379956658252) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 7231862344203410636812) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 3227973) (lf 1153025969352065062) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 1144039658604183652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 1022420479036063758) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056363) (lf 6789140487533087719438) (lf 2056363) (lf 2056363))) (node (node (lf 1794203) (lf 3375473) (lf 8191291221909447508030) (lf 1794203)) (node (lf 93696104703966975552176150) (lf 8486421107193269551156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 1022421580024102948) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958563) (lf 1153018271562596372) (lf 958563) (lf 958563)))) (node (node (node (lf 1220741) (lf 2089087) (lf 1153035863883120662) (lf 1220741)) (node (lf 10773348927598900822020) (lf 963872583899070522) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5570650179) (lf 123158993305676) (lf 5570650179) (lf 5570650179)) (node (lf 14967070935) (lf 2097403) (lf 14967070935) (lf 14967070935))) (node (node (lf 13758472331) (lf 3178785) (lf 7674737335355692335136) (lf 13758472331)) (node (lf 11745452195) (lf 1026937272199315540) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 9298140915524447191126) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 101164465455116) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147957909) (lf 3260753) (lf 7674692308155511570480) (lf 12147957909)) (node (lf 1080961229026295952) (lf 8043600166933097791534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101206733) (lf 1022424877485293588) (lf 15101206733) (lf 15101206733)) (node (lf 16980484301) (lf 7674728318260832927758) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684894349) (lf 3391869) (lf 114362363281476) (lf 12684894349)) (node (lf 31339772813353) (lf 9371972909123995729972) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1022431475763118118) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 8560181044298291658772) (lf 1859795) (lf 1859795)))) (node (node (node (lf 598033) (lf 17249067233) (lf 7674728324857902694426) (lf 598033)) (node (lf 88858040197222780681601030) (lf 14362386518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289283) (lf 125358687682646) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738332016672) (lf 5903624713299868942348) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1140973581) (lf 3440943) (lf 7231916400593078714404) (lf 1140973581)) (node (lf 12684927117) (lf 1035945570965700694) (lf 12684927117) (lf 12684927117)) (node (lf 12249124497688531386436) (lf 9372026973210245202010) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 8191327223218675843084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782145171) (lf 3359067) (lf 103366441533496) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 139649654702126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 6789077440436839301140) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966595727) (lf 837765197262700590) (lf 17181491270) (lf 14966595727)) (node (lf 34638710399003) (lf 131953610063926) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 1130507972423172152) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549845) (lf 6125039690877872898070) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1646737) (lf 3227913) (lf 90170691190816) (lf 1646737)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 126459138850916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 5903651734897633214476) (lf 1859683) (lf 1859683))) (node (node (lf 14026940557) (lf 3227961) (lf 114360215797796) (lf 14026940557)) (node (lf 34637770711055) (lf 1135026961791287386) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027648652) (lf 1022420478901846028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811083) (lf 6493929531958414721038) (lf 811083) (lf 811083))) (node (node (lf 12416393367) (lf 3391845) (lf 107764756545596) (lf 12416393367)) (node (lf 103916265447573) (lf 9371765743541136310324) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486623812) (lf 1022421579755667488) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507191877809) (lf 7969714097152671875092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581619536014) (lf 918833288956182580) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 9224227824150619963546) (lf 9372080996614564446262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272217) (lf 16845881406) (lf 15101272217) (lf 15101272217)) (node (lf 17248887001) (lf 7010510428015306260502) (lf 17248887001) (lf 17248887001)))))))
set_option maxRecDepth 524288 in
private def p38676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d4461539581b60c6a9c9cc1108462f829c8c7e90e9a17342e5861d08ee212c97386b2a71f26ec444538d872e4a829c5c161076d4e260c593878202021a9c2c04f2707015428e5381896e201a9bfc103010d4df606082eca6f722244dd88ac9973188465c5379889e15fa9bbcaf515e6021a6dcc81b103e10ec6dc537580ce08ec9b9c8cf10f936e613e8db8a6e3485c4794881910204c44ce88a4a53b1794033929d12b114ee033853b26db4db443f536f894605dc32b85e50a76255c9b6c9b512794dae19e808691a326d4468536981f2021a9b3c18d010d4d963ac831ca40f48343e586f51049168640c92068b3316643da85a0a6c720743b08856a6c311242218596a6bf0674908c41124214d761ae835b25dd25a6487891512d14d6e40b842312f10ace1598238a5672064959494f936e253a9acc5d523e94d5e2b48612a5f31d2431287eb25f14d560c682a526a704140435351922a243a9a7c8f7269b269c4c652bb902e108c95d534b891e1aea4e5c9cb120a211640988450f520f9a9a4c9750cb54d1e92389bca68b1dc41918318a687159430f8608a68327044ba533f8fd21d34421533d8e321efc30c533b88be00ca99cc5410a394bce26284f4a40b12d40435203903e480c200920506b60d7497948b7937222da99bc8c5266b4a740335203903e1c8416282c724054cce46188ff936a23fa998c7270ee5256e4ad890392e2240a997c5650b754cb639a879090f31d2443c499b8e92210a382c99b0e094cae3aa8850a6531cdc2679308a5e3207c3e1835b06ba4bc430d5327903e069430b86150e421f0c201487390e626fa992c35525914b5e40a84bf0e5e4b5a972c0db0a3d21e640a896110f24b92991c19d26294c863db87c30b35257e3a1895ea63f0aec208895f818a0bb243cc95f108621e43ce89bd10494c764e6895ea5cb2054306860b0df64b92424c81310914c6e24791fea6331d5c93d49798fda211a4b0c8111396273c43c8873137a258498c487590ea25e294fc067253e0f2a98cc60d0c161bd43d08824a62f17542dd5315903e0d5421583fca62715ac2b68032a623207c2188856a61f207c0d692e0a61b05841dd530b8ea2204c3f6842710894c263ab8722a60f13442668032a60b204c4129303a58a4c0640987e90e9a211235bc6830d6d4bfe345875d091e1b0a96dc4c525b520be39787cb105d4bf614e82970d4d4bee345868f04f14be69078842932f21e44cb870492cf21d44b352f78bee021a97ac9c112c14bce26a92f189a600ca977c4cb098e00ca976c843248349044b052eb8152112c0928032a5d31b1c35a52e793162742972c7a710854b8e346868f00654b862b7863f0c3524d64d38934a5bf26fc4e089a0a5bb48244cf52db8e8649ea96cc4bf10264b5e4e7887312c2272c43c89bd104a1e8430452d58e924b4e4098844a5a3207c95652cf845a0d5413f52cd81b60b04216831ca5971a2439e927aa59305841da52c7818a0baa962d2a91395238e3e185d090ef21dc471498b936e262a961c2b1060126664cc8704a5830bbc95fc0fd067d4af606282eea5770d241f352b985620d241f652b78ac216e2421c81310854ad6292876ea5671f7c41a52b18c121394957c95f139a24c2956c19d08054aae4af92a9939a26f2470c9a711c14a9e13b875f04f54a9608a8144a547014c13b875f24c14a861e48067253f240494ec99d11010ea60208297044a09521c7c3a907b50e161c287b7071d4a6e0298299061209da94cc16f021a04bc104929791424a564dd88c0a527039c1025291823604643e24005800600140ca528f869e0fea946c34d07694a2e3e185c8a5134a2484a829521394a26148829321494a1e94390cf094a4312943c4a70946432a942c03f030a021a35cc6b9095e49ba941c7db07114a0602982b7057209e293fc299052e0ba293ed27d217a1274865527d894a128485c527b903e0aec39152798eba49de2628722a4eb0a141499090a4df014c937527380a60a6c043527185220f0a7bbc1b503723dda937c27b00621242936c055095e021a935c81b0f8949a61ed92678fb60e32932c37d07b5498e0dd81bf0719233e4dd88cea4bb014c92e5261852e4982000c00b000208e2930c053044a09ea92fc0fd01fe4262740c1bf03663a0292dc30924b5497613d801b010d496e029829904f924964dc89248a9f153c0435259842618e433c525790f249564de882ca4a712e40435251935a26dc48452218ad220743169220a49f01ec300524d8ac217542dc524b8eca148a924c1a7035600ca923c9cd1209491640983490fda0fb490c8844a48748a432c524190e6273a91fc16104014806900861aa47b122c019523b81b60c7291cc1610b9548de1a7838ca46b175432c52338d121a92918c8af136a225a917c81d09921862916c143038d48ae2598806a45348244b9522790561bdc1f35225849a021a911c81d0ade18ec910c4cf0c25487e40e856f0c76133c30d521d8d1211ac355521b9026211c424879d0de2209a90cc9cf242f27044835215868a0f9a909c81312be258443c8873137a273c41286f11085484615d83fea41f1c144e7899993822662906c8150ac61822905c44309521f5c3ec8470a41327344e552078fbe20f2902c6190f861002901c619240315d42bb8032a3ff1a2c3af82750d85) (ReplayFast.packedGroup 6 0x2b417782330d3d4ba63a3868325d10f9e40b83e687db205c1f643e9902e0fa21f5c81707d52096408882490572044415484b9026212a306c8150c19184640a86108c132054304460b902a182a307c8150c1d1a6e340869a8d3b1a0434e469f8d021a7aa12c73728494f7640d93dca7b71a2c9ed540f8a82503a9e9c73527a54c7e3a1931ea423207c908535f903e4d7a995c81b26554d8e3209362a59f014c96752a3852e4a8a953c053254d4bf634492fca54b00fc95252cd8eca4b32970c81d25c14a3e40f928e8d730a7435c525f81f6497a13bc05304ed09e6029827884f7014c13d427f80a609fa248c0550921215640d885490a7206c42948519036214242bc81b10ad09f6029827c8c2f207430b4615903a1852201c81f0805186e40e861a8c2720743094619903a18629abc81d26ad20e640c883884631a3c118444d8d1a1132361c68b0d85058e0288162828b00fc0a246a78d121a9a354c6890d511b0634586c08d7f1a2c35f46bd8d161af235dc68b0d750956020825488df010c237446d808611b2239c04308e511c6021847088eb010c23a43fb903e0fea1fec81f07f90ffe40f83fe8803207c20046ab8d121aaa41ec819107920ee40c883a906f206441b4835903220d2a1ac811286950b6408942ca7f301049fc53d58e624f529f5c73727d54cf640e933ca5f7014c97d520b8086482a435c86b002944de07680f1214102960528722a25744dc3b6912aa88f124434684490f8951163e28127287d510e38d82c7058a1f14a20c5710ae600caa1fc71b287d4ede0b9803b276d50fe38c80ab25c550f61d981f3076d50ee3a686b4a8731ecc4035437809e014c18d54038d1609d4a015435902a205c61354338fae1a24353880905425042a18c7d70dca201aa17c35508564c32a16c815102633829a5c7570d161b749a5542b80aa173aa14c68f0e3609541754ce78d021a0c67354278fb217ec4055425867a4d02a11c633247150261ea9408a8430f540ac83b68d4b1f5c91586a4a83f0564a06541d8b96506e3da880aa8331f642f4880a96eb1d443a68b74a79f1f649e7541789a2505606b80aaa77717f49dd5413830205fc4055411900e20240c683daa81f1d5c262851ea81b17c42e7540b8fb215a43e2540987a6021aa02c6ed07a620229fcc06f004609529f7c05100a60eea9e9c7570a821e5a9cfc7d90bf2201a9a0c757273d4ab61ea81550769495e3ab86eb0a8e1e42487c90f122a4fba92ac81124ad435e341874f0fe2435a88dc72b1f271f2415884251f2526fe9a089bea1af097435a4f938ea2272e40889ca905b00fc021882c931b1ed42e0880a920f1f24395881124a924163e4872b104f20444134069a7d601a2416c5f50b3101a6545881100864f5401f804100d21ecc34587c1120e241453b89e3146629fc4fc872b0f924f9c1c6838b143210141de8421069209743f8882d073623d44e14905920e2a2c02193d51c7e1f344088a7713c628cc3958407105a26f44e68905242a107c21293f8920f01a438d803d00824f4a034c04327aa00fc034801b008201dc71f8f93280a20fc9568a7713c628cc4fc86810ea20ac421293e704ee286421d94030fda0d2453f825d2236435c34b86b5131226344e089a7120e23dc95d839b080a0ef41c25407881a48de01f80410fb648da956c03f008227e43ed93ec9f2701a400d8077255a09dca01940727be3e4a888c7570a9214827c9c83f00ea0d8403b83db00d2006c13b803f008210ec4f18a33143229fc212825d22223e4c1b590d6a80f38fca02ca930c9a4caa414c811105148561589214a8071b749ed540185961c8a956c04327aa4ab453b53ff8eae15243cb53fb8dba1d4c3c953f9a7ba2a4a956ca8b0e561f344088e3f27f64f7454989e3255a28cc20382b1068a10949fc52a98aca189430549cb904e4aa44e552ad86aa0aec95653fd8c4a210a9fdca8b083e1cac3e6881113c64f7c519840705620d149fcc3e724af495c482530390224c0c41353b78afa4eda9fbc5bf0f894fd639084fca7e70d7c3e253e78fb64f9a9f8c817056210841f353ef93ae4c029efc03d00824f7a9f6c34f081a0e329f5c03d00820cd415b82eaa7d31c5c3cb5251a4a21eba9f3c03f00820d341e8838aa7cb0a0c6e353afa75e019a9f1c067275e02d29f0c7570a921e429efc2bb27a54f763aa8852a7b71d4c35e4aff95fe4f662b4859ea7af4abc26f53d58d121f5c37286a4a7a7104417753d18bd217224c1c9a713054f3e2fa859c9127011c4dc889301914f363a686b2a797206c40f830d0875250649f899d118921fe4da887f00cd231e4a082071226231a9e4c53926db4db4033537380ce4dcc11c53c7930226dc4e153c582fe021a9e1c30904f14f062e185c703fd4efe9c4938710154ef64a988ab937222aa9ddc5ff010d4e1e0c49386935727044d587ae9103220403353b9840e4e5e9cb88aea76f4ecc09893b592aa22864dd88a0a767127c2f253b180ce02bc9d7d38f10f94eb6461820c913723ac4b8889aa757042c0a6529598fa31a43128c5c91d323fc4744889a52a222223cc47925414ea62ad8086a74f32442128b5ca74b4e4c64853a38fd21fc45ff53a1868a0d245be48f5936e23d29cfc54d0f2d4e763e889ad936e26b43d74957936a255a9cdc9b911254e661038957272f)) (q (ReplayFast.packedGroup 6 0x2292ab5c07b067d55a625f84e6aacf4ef42f05565831e1002ab1c27507755586397882aaabf1e9c37d8608aabb0f44aa652d185764b42aadc9d5138e556642488470de21e74412555786aa1f12aa2c7db2a8955563ae848f0d75554e1a189acaaa31c0c1f6554f880e26caaa6c34d2505552e3e58828aa931f8441b554786ae09e2aa2c3d11015545ea8b83eaaa870d341e88386aa830adc176553f856e1c8aa9ec0e7016954ee2fa8806aa73115c34f553784a60e321fec40d07f953f60a194fcaa6b0a7c19f5533a60e1c8aa98c8ff079551c63f29470aa5f20949628846aa5b510c200552b8a7e54a626294c58eba531297ec7d725f9549e37f8608aa4b0264019552384a60e12a90c72f28dd332e3f887f31995547e12986a6aa3b4b9c86b534fa69e0e6aa8dc6830fe226b21fec34f07f954664b08846aa2f1c0c30655158d8a1af2a89c7cd105154463798824aa1f232c4de550d81de4cde99b8204aa17097488f53178ac24c5aa84c72105d9541e1a483e8aa0b0a6c13e550383061672a80c6f910851f9e3f381430b3553fe2b3859aa9fb1f9c1c451dd8b5a4772a7dc45f0b2d53e60a181cca9ef23a419754f580f61572a3ec41128f953ce1708722a9e3228443d54ef84a653b639e86aaa9d71f2ca2c92ab2551480e0d29202a9d31324a5e54e78e82539620e883ca9c71d9439154e18ac215faa6fd2290cb5537615d83faa9b70d3c3e254d98e864bca9b6d36d0a6d535e4b389d5108d53564e788731049534e39587c91049534606284fca51f0aec94754cf858a53361639312a997050c2cc54c9848e0ba2a59c5632965531e0c48086a98b123c28c54c38f961fac2ea94b90cb5530622b84dea97f111c23654bd8e86031427d5213a426182437a86fb104a4b1442154bb8fa626b2a59c7cb28ce484c30489cf296552e64ba897310e64824a5bc8250de2210aa5ad2090c1252ce37d8842a963201c35d85d308ee16e297ec6db25f952a64b3860aa5fb1aec36087070ebe4bf4a548276a95f4b1441354ad8ebe1aeaa55c949138d52a611286a6a94f0d1420394a4a89b51344e3533b82860d4499d859ea94b209c9a383e8a947115c2bf84df294324d44a3549f8eb612b425d86baa93b085c33e549b8ace165aa4cc46f0b2d525e14e8276a92b06141ed5493a5ea1822a48c8070fb60f6aa47c7cb28b1523622c891300cd522e39c87dd1069522625684af100d1a9637386a488cf1cec2339232a90f26ac4e7548585820c82a41c96712314f3622b93cca9031f54a25547f85521bbaa3ec2bb080151ee2ea9349a8ce4d22a3cc40d080151de15283daa8eb0c7418f82bf04f551ce16083fa91d721f4475832ca6df1cb49b753cda79a4aa2a38c253070d51be9558826a8db0a5414389b6a8d715a4a34c46b0b2d519e97a88731eed519622b85d50ac21f3c2bf5463915621c2a30c4bf1339517e34c945d8afe516e4a48984a8b31cbc41254578e761f8c2359232a8ab1ce495954538e5e50eca28d2ab1049513e2678612a89b21d432c544b8e7e20d2a1dc565285312fc304540b8ec218d442853e3854e1bba9e6c57f128a258a9e1c87d11d60cba9d5c72f26094e4631593878ade184a9b7c4570d314d0e15883eca5f31d8442852d9929e16e228dc7150a354af62218490a57326644c452b182ea4a82954c4bf241949964099390a48b00d49f1522790264be290ac8152561481e4089226a4031a24a144f779022481a4e6c81d24011a9634486a4938303bc9b749bb8e4e4b624dcc423248926de341943a936b2074a0549b3902e48524d8c049275526be34193cc9353014c9e149a7854a4e1a4d2c81325510ace01c82b2933b20549a1438f82fe0e3a4cac7432579264e21092b892f3204c4bc498783623dda4c0c2a124c91a663408698825f00dc09746b38d061aca11fc039047d08ee01c823a847b00e411e4239807208e222cc03b08b1116e01d845a816700d405940af806a02ba058c035016102d601a80b4829f01240a7414d809205320a8c04902a1052e024814a826700dc09940cb808e032a064c0470191033602380cc84c3012c13042638096098a12fc04b04bd04de01b813688bb00ec22e42418072090209ac037026904c601b813088fb013423e447f809a11fa23dc04d08f512060268480908f204c42346b58d061ad24bfc9c112fd232e4e688ca910b27344424883939a220a4bdc9cd130d00564ce80149243267449048d3933a234a446c99d111924fe4ce89929133267444c492b933a24fa494c99d125521be4da886e923f26d448f48d9936a2362457c9b5115d228e4da88a2922b26d44944223922a088a47cc91511f123c648a88f0919325ec464495192f625424a4c97b129124de4bd89368e0b269c3824441934e11024b8c9a7134923be4db88ee928b26dc4a24923936e2602489c91312452576489895c925f244c497496b92e22652488c971122123ae4b888ea91b725c446d48d592e22352436c9bb10d924764dd891c917326ec45c486b937221aa48dc9b912d5235e4dc88d68f5f26cc3d7491993621eba48bc9af0f5d232e4d487ae8883246422048c992361102442c9170881088e4658222910723241114067910a019a43ec88300cd21ee43e806690e321ec033401590e20052437c86f002921b64368014a893115c39687cf09ce) (q (ReplayFast.packedGroup 6 0x3752b74c16d0b5605349de85deadcf2e1c5c7845717095b969cd80caadc702bcb70c889040d5b7eb0188bead571a2434796aa9b031a5c6c056dd82d20532b6dc04d00923552b6cc0ed27855b5e3df85cd0a0e172ab6ac0d10a3d5b4e3e0868b0d1e09ec13c843507695b466c596cf9c3e195c71456cd8e06183ab65c6890d1e0a8c12a545f8e5a115ca2f56c98a56115c7034e0f9c1e15f471856c79b0215f46c356c58c3e159430556c3867a1e5ab60c07300fa03fc0829200ad7b5af46bb496b92d621f2b5fc68b0d1a170c24856bd8d62360ab5dd38f015d5ae67188e270cae3652b5bc4b108dd5ad619d82a90f255a8e01f96a2ad671f04345868f076a0edc2198278922736bc6a4836b1bd51176033891308b95ac625880ff09e21572b57c6890d1601c403786ee921f109448789b29bc3366c34b8de0ad5b063404382a505420baa9c0c7b309724e02a44c7b329115aae1508254ad5305bc1449600ad4f385c71685ad1ab90abe19a879284470abc12d8235068e088ab52c2a907b55a8e08b809b25c55a86344868b01060204377569f8ec2547e326885698471f94a8f4c1b8c4a188460d4c199832188c611569d845a0d7ab4dc3a92d331cf49195697888611c2b4ac4cf0a3d5a4e14d827aa54b05ec952544b8fbe512ab48c25507520a8c35e568f86b60b141fd568d8d86525c35d568b8d560a8c91956898e76118435556878e860bbab42c0fd020a13e2b41c051009e0802b40c4c90c2d4bc63e192f0acff1594308567d88ae595ab3dc7ed25a559e60168254acef1d4c36e8790aa931cd43ca440f881e5522b3ac7eb0aca484aa90d52128751e6ea5788428f331e6c3838798ace71d843269310ace30d0c3f988caa6eb0a3c9ba566f88ee149428c566d938a25c43b752f18c361354978566b891e17229fec7eb27f94eb643f93acacd31cf417656678a4a5996362876ea4f31a2c93c5663a4124cfaad8c2b9057a56c290ec7e32439598632481610b9d239e0748329015e4e3c473565fa5a61bf41f3565d86aa0feab2dd4bf08da110c2e4565993062592b2bc69909be595649b8984a45711d425a922aaca712d423a56518ad6201cb27c4b508dd59364b389c7105525de4bb8658ac970d343e256498e921ca4295876eac8f188499f564588d64f52913c4bf244d590e1128276a99b1f0cb0594cd08015906129873d05d158fe4bf89a0ac7b4824969563b86a604ec1c456398e7613d427e923301fe1ba43738086ac6f0bc41768247057a00cab1ac6c70d3158ce1e8928cac634824421562f8f9a58b62038826ac574b7442156298d6247eab13c52b0cb158960c38600aa3f1cf4a8f56238f962092b10d0d704ba587e4c788f90741587621b8162ac371bb40348086ac33157407c8522823f047c09096178ff61f120a9c02d004e054cac3561581c20812b09c36b0471584693c8490ac1f058cb06c121023e1f12a9fc4c50eca54fa44ec92f113904ce2be810b0265231e383871509f113fe36186ee89ef13fc38684f68a6b03bc4638534ac170d6c1628400ac1304bc1e18903114d57a624a843d026257a422c42618d620982b03c2492c0b1cf4353493d81de24f429a527788e211b439d9276ac0722ac0a5560181ce00d4024810b110157fe387872109f51dee3c1877b0e4557f61c08144abf71f943554521925e22d228dc51b0a4157e63ad8856a6eb012c01c821b26ea098446b88cd10e21b3c11d489188b2244c4485491897212dc0428083292157de082855caad70204ab5425f8296003c12f55f58ec21c8aaf9c33f054a0a9c40755f1854a0cfaaf7c4c926ad57b6383871509f554fe3a1953eabd705ac92255e9922622a29bac0390d9a1b1c9ba55e78122224aaf2c49b10fd578e042833eabc30d341d948e382c2238c98655df8ebe09d435e55dd8e1a1c8417455db8e8257663f0883cabaf0a3401c804902d64cd2aeac05b00ba574e48183c6aba316242c787c4ab97059c08581312b960322ae7c4c509f557369a68916ab97228c44b412382461f12ae4c10b0261571e4538903079523561148254911f018c02f806504722354453888f2b8b04bc00480aeab7f018c02f800b001e56faae1c7d70d4d5706468888b015d56fe057956d026156f60868130ab7722b4adcc8a1026156de46a88a6ab5b022cad64895a71e2252adac73d0e460b4435355b3825e55dc0a655b186a600caad7c08b019556b606495ad112922ee0888197029a22bc45d55ada71e02c2422d209248e2112ad5c7c1076d56a696995a7a4320f9aad2c4cf0c3148f6a2095870b92057491e55a3857651f4208834f06b60bb417795a1853e0952a8cc6212a31567e44b88af029948160219204ab3b1314a5e559b81b610ea66ac6230c4a3352accc6f125a5494692889b2ab2f4f1c34c55958f520f9aac9c0e301c24262ac8c0910191563e07780e51e193e2e01b803b00723e2aac6c4a31c49562e01c828326d956267098dc10d6238ba36bc87d12d61b5aac3d4410b9556163e185caa57b049c019430385620c0a664c4a92579330610d82389973332465c8cc0ab071f249825229a4521972aabc81f2aad560615d83feaaa71584aa9557f8ac2160aabec75d2af709cc3615579825e55de45088acaaeb1d4442555738686546aab8c36b1d1955be1479334aa731cb4a9c556d911a) (ReplayFast.packedGroup 6 0x220e343888288831a1422048c98d0a2322350c2a30d411a8e25886a2abb3106caec437585420dd2b97c4b52ee1145e267851699830a0c66056c18e125b02b72c7092e5d57f60c295fcabc30f44af0559381be56baac7c0e52b2551b6078958ea8d71fa4a3649b78fc651aa4d8c7e9136d26be0b389b093531fa44d74993853226a2472c81713250cb6071832d2dca2392b21c2972c855a5e2549696b03b10dcb4f54ef8fca53bac0dc73f0b414a8e11292a2b0331d9406d8320a41f1a0c9079300a9ab5354b3d57e786a65f9a9aed2ef26ba06842005817a95e59ea9dac1732769550619a95409077107441d5815a6a2272441458138422083c0435811a48e0f9ab44c7e504a62654b4482bd057200cc1a9813b0719603ebcc86ba92d325a41f5580d8de21bdcad45367854a4d9ac05c9ab11e60e6ac04c3ab0b82058abdbc46d2f6e11c2c03c7e30d51165639f883c8b1b16342ca87c4b00b01240b6887eb0070a2434b821b04756006042807f0eca1d5c19f57ff8c92173abfec7570f2a5fee386851eaff317b42e757f78eca1472350c6a104a9247e39b879488b300ec48f887f000f001c22c55bf8e2e1c84291488991124a4a447d5bf111d5fd61b58136afe71c1c38b82e880cb018c02f8064afe3010c07f84f1010e5fbe012846eafdb061c0c581cca4a70a9c92940a98152029c39157eb8fc65f02bf4c1030ab95f9e1a880328d4713bc351846e9127224c10357e58eae131439a8722afc71cbc25f84dea6ff05f49bf537186920e849b883e6a657217499554db903e536abf0c35106a64c1a93dd47d24f65f7e0d197dd83424b8a4c6c5cf131a1722959c73325655e8eac881112f450c7e9cd88ab019200240a54317863e1c5c18b57db8d061d1c4cb57d98db6577abebc7d510715f564eb8848afa7092411857d1938a260c34f547386aa51cabe7c68d0d1211c2b1ac7252c6918f62b7863d0c255f36393962eaf970af405549b9856226e2be4c7530d7556ee08595baaf8f074c0f08616ab93059cae457c5a66a25642f157c388da5e642228518af831cc435357bf878e22cc0a557bd8d2e2e3a092d5bd0921048e0928122af73022cbdc521d8e764872bddc50b0ba15ee606f80b0af6f1cec35342d185a21c8abdac03b093a4cd2af3c2072bce22fabd9c4ad010d5dde0b49776af631ff494857af89424cdabd6c7f72c195ea625b97a8af570dac1e542f189765d92173c2e70e1e0bc2bd4c18b020600620a7c14f2f4f148423f57a5916224a423d57a3a462052abb2c18b2ec956e62f095b912a95e8621e847aaf3f12d4238579d895e1242bcdd69904a95b7eb6f8204af035e040975799888612a4236579789661802bcac0eb09ba02c2bc9c08d01615e46323975ca77305a49dc814caf1f0aa404346198ad21862b91c16b052a052c1e488b3920622caaddc1672b765c8aad6c0df2b595e361d5978b85360f6abc4c70d0a455e1e06f84dd2b595e1604580df01915e0e37287310f254cce102933307915e0645088c104094f7642e93dcaeff2304106574782165d1abbec3a30f89224e44988beaef715a430a55e5809a579200cc0190042021abbcc22906bd005e00b801f010d0dce03d807d07460dcc1ed577780924cdabbac44508dd23464d589890d6d019603295bf04762344469888b114a02bc004813086eb0dd412a5773999256f63ae86bc92b705bcade409d813a027c39145e58bca256c1e557718d4211babb7c0ef01ca3c3abb6c2ff0195220601b8880aed700dc0b984a311015da621e86b108f95b0e39b96c2aecf159c2e85765807a03ec04357638a0a14443915761896e19b42ae575f892a10f423d8459123a249abaec76110ad5d6e21b843904ed576e32392f888331064aed5759888e11cababc73127c1145e32186128a27144c28b8722aeab16b40a65709821a0dac09755d3850e5c2243ed5d310f95d4e025849b0d6221f4ba8c8db04c55d3e01c816d0092129cab753b582624ed42ef524f80fe493aba6c283043608f2ba5c2a905421a9aba4c5670bd21f642ce5747840e4a5c0985253820a494aba2c09101955d0e12a82e8ae8349fc4d483b504f55cfe05092e2ae5f1c6cb97573d87a25aaab9dc05100a656aab9cc0ab01ee035419f538d82ea4e32b9bc04f00d60c8419f573598125cce2118bd8ae17014408e8d9b83364b8a69bd70b1b36376c1b68d36ae630384691572f85de5c4c176572d8eda3612b95cd3102e6361ab94d27f04f553963a087b329c95c9e26e80eb01695c960b397238216052ab90c7c103ba075c1dd570987260f0ab82d7051c1a127471253e5ae124f946d7571f86da3302b8ec17702de3512b8dc041007a0bbab8cc90107955c5e0739715811a02bab89c6890d1e5682b88c0f101c6348ab87c1df06415c361b68ba2ae175c2c69c83671a655c2e1b4836b1b395c2614782891b2d5c1e01d80391b455c1625284a11c0d5c0e10d9372ae035c0443d4d0781ce03bc68355c590fe21ec44588a12b895c064508136adff00dc01d8d3eadfb03dcb7dc30d067d5be61c096aaadef012c0238d1aadeb5bd46eb82851b8d5bd614982891b615afe25696be9c5b38b470e86531c4538b632b86551c595bce458814cade31e34a3f4d2f9a8216b469756e381ce0234b7156ef821a4edab76c70512160faab75ce1f0eda)))) (q (q (ReplayFast.packedGroup 6 0x658639b82eab2bf067c30b5599ab322092caec73705d9656e3a686b6b2b31094c9c5957868a0ac41f55815880e6052caac3452a1e58baca9c7250e096546c7789c2addb1a0cb76594f84521f12c50c3573141185e26786430c2d65361bb87c4b297010401f838cb293123c3ae968ca41f1d3490746d98ea61b62c07c1b303fd4bb697692a8abf71cf4afd523f886648fa36cc6d9301e48caca3c0db062d594eb29847509621e42ca2c9672551650e7ea91f50afa472aca0c25d0d6d64fe4d692f52a4d64f63ab85410f2964ee31294b2a9af1894a6b89a4b2731d44969563dac7a26f2946c433251964de0638304b02b60544d958298eb260a2c9ac4af0b9d64ce3da85d0b173172c2e787bb0f7e15cc2b880553171578e03f95e2b263190497c592f8c962152c39c645086206b4c39592d882e6492917c6452d011326264922f267a15d42bb98b9b1721c8ac95c7350a82573ac94c541324f131427c5925866a0adc4af59238a825672c90c43710ad597625884748827104cb2e591f83ee213c0fc55798216059cabc5463a8c60532c8ec4392d3d646ec4484fcb2330adc4ca43cf869a04fc1e78388b22f1d6c35d5915896611d2c86c7630c966432c89c04300821aaac88c6c52aa9643e3b1990d8872215a9e6c5632799642e06081ccb21308941755907830a0512c82c1a5058251e2c4dc6d92bbd57ee12995fb31361f92beec355085661340d493ef2fb9640e07682932759640607595c4b1ff1c643e258fd894e5f12c78c53f0ced114e22998f0b1f710cc9a258f9833e62eac34c63730d163de3ae86baa8e3105ca3858f5afce1f12c79c1772dc563c629484deb1df1f2c4088561312d63b636298e4b1d7133c30b58e990d6221ac71c6c531c5639e2d489acb1cb1f6c1e8880cb1c70ef440658e1807a00fc0e24535894614d2c6fc7b5101951e61a79478b1bb129443f53798ba64de2c6dc1ad309961a629f9868b1b310b41ff58d7885a613ac6ac7b71019634e02980550d85634639082eab19f1044c6358cd8e5e139625f84e4b197089413c58c9881a480ac63c1a530e9631601d803509d155e6abc814ab187043409758c1806e00ec2c249398c4e246c49c58bf8682100ac5ec97b0ee1625e3419896b177133c3168616a7e700bc01893f2b1730b0c15f8032b16f133c97258b5a8b61a7ac37c7cf0e5261bc9b758b388ae1f3c34084bf0e52260c49a870526de1da426f55438fb6550aab1c4332ac562c621992c8b15f15f486658ad882e0314aff895eb1575954ab458a99236189a48cc57f12922462c53d7f30f2962962b787c4b14718cc0b081fab1430d64019589f88e213dac4ec73f2bb1626e22781290b096266219984ead03067cb40496992d261c2c4bc7ef135962560a385d0aa2b23844b883010ee2095ca8a583586a260d2c49c75b0d79624608b8144b11f12cc236493d90fe24f2c46c1732f89622e05d81c8b06b0ae4c1a58898e1a1c841775877898a61dac43c041007a0b9ac42c763086a215ac41c2570d796206a778c23096a11b2652c7290e4a3292a9bc53f2b9d1f963f29536b0ff1c343ca587d836a0bbac3dc1b507020b9ac3cc0c503994a3e205928eb0ef14fc28f442f885e0b041ff58758c2a185c3e18721080161ce201871710ad602e34187f104ba602ac35c7cf08ae61acc38c56330e151264c18935289161c625f860eb0df58fc3b8586d919625f2c35d6590d3d61a626292e4b0cf1c1c38a84f4b0cb12cc23854738db61af2214c42928e5618e222846cb0c31a9c35484a908861cec236585f830e0512c2ec355259250bcc2dc29b04f1616638a861ab0af1b1c675499f8a4a13da4bdc97b133d61562b1860eb0a7014402781fe8897112c2bc5851902a158c4d5584f8c6e036c0fe584d86aa10ac201584b866a4b32972c76525c96126160842d0805524e9fe85650c4a524c4e758478e6e1e5aa64c2b929916116068851ab0871cac3e4869ab08360fc92486150c2e15dc26a8032b07f15d42698612b07b1324062983b8e8613f2c1cc03300aa6082c1bc03108926082c1ac247046160ce0b0848f298a1744abe8573260d60c60ce8555869e51f22a7c5550a9d60be39b982d85760ba2b76c2b10e9e205cb7653458ebe577c13a86c5268960ae4de86fd3021597615d965cb0530adc39b8722b04f14fcace53198e6e133c98c55a18e865a1cad082eca95f52bc96953a98ab24ea29a7c7f104ba4d3cc115825ac5e4d1caa758238d8e435a0cbc015117a065ac0bc35528f9234634188d08bcb05e42f2561b8dd6586ab1cc7d72c7148f6324923caa5b207ca9652658d064992907c813241d535639394d4af7f1c9cc0b574782d25d1aadcc1732b715d4e0b597beae6f0a24ba9568980de5cdab28c5892ca158260b89608ab6b1a24ada5443903e510aa23c055288d485625f9214a9c3105cb4453b98f96538260dc1112771306660d8c1882a701d40a9560182d25802b0ac1752c2958863f89620a8f7187ca3d53cd8f9e4f32900c70924014a6601b9298b0431d6cb46567b8e9259eac04c18130115fd60b897f4afe312c4bf8537f80a24dfab84c1712e11607e0729590aed31284bb4575582da5d52b8fc2832e3d088e3408222ad6b1cdcb5a577182de04c2099c16d026509861448260ac270a34b09553b90be54ea442c6851109) (q (ReplayFast.packedGroup 6 0x6a062b286250fd6484a93cc74324f1661e04d8032ab071cacac158a5903a6292c15d80d330e60ac4135a7f8fb6010401f838ab4fb150cb6a5479833a51e28cdc655233567563ad991733aa1af2cecc4c533b1236602588d8b4f71cd427a5859b0b2215a963c743258d69e69a38904aa831cdcaa05a778c621722d3ac72b2b2e534acf9c73533e569aed35936eb4e7270ca475a71884a109c5e45a6f880a2412d36c457291e52ac9dc5a6ba78e523ad34c42732e1699e904930a92831d5c28c4537928214daa5ad31d296958c64de87512c6169964c1936eb4c7122c28c5a618e8613d25b3cb672bbe2fcad2fd2c5109169763959622aaff1754abf5a5b884a2122181c0c706460c0aabed991091e5314abe815f260d565642488470dfa5652d2cc645321d695ea6989c3128a271449a856308ae53acbf186510afd69563f6884ab49f1584d275a538ac6115c2c25a518e6e5fcc3cb5a4f8baa15fac55c457315654e2d26c8d3120162561d084773129692e193852f0ee5692612b95bcb48f115c8e353d78e4a115c25f92a90a564f5ac9fc7ed327d64ee3f5993ab48b1d244245a43a6de4f1c4135a418d8e672ad1fc10d2f0305bcbc0568d891a5a32cc1c7ed330568f63939622937f26fc4145a3bb0e24aaca475a3989161742d1bc257325168d696e92d2b46717d4d18c7d910151a963eb86a48eab1b943cc46a58eaa1a924b5c96b0da968be2959242b45b4aa4b2c9538b4571d8428c5a298a3266562568490aab70c8c17354518e5e1e9c3ce9451285150c696b955b108e259c3d39994a6ab25d44b992f5241266543d388468d4b1cc4372978328621a943c8935510114df639b937cb44f55b4ae45a2582821662d11c4650b315e3e25c978eb443133cce85a1f8e66218441d5a1d90b24be2d0dc64d25f168663119a178fd6266ad0ac5b523bd684e3129452b4231f8c3535a0f845e0d7ad06c6212965659e1a187d313554bb631092ec91c72124a3389ce814f0584324876501b610cc91f81ff32ce238c137826b3416561cb3085cb014e12143e1831d134e0ed2d05c18b010e12b425b851a91c710cc32488e3261a606424582c33141659e06d876502060404cb35a09890a146ad03c5e70ace508ad02c5670bd2172ab81c0db0a392366141970284bf22bc46c825eb40717e4bd88144b40312cc021804f01ee4d9acffc21b2e6d67f62f48596b3f71044c6c59f9889e1662cfbc19d309167d69b78457315567ce26299f18a8213d295cd2b921ad67be12e8c8aa9072054a3085652905005600a88bd03296366160819d31b167b63a182bb08222654062846b04924d7427e41a5834a62eacf5c19d28f94cb62a087572659538e16094e2b3d3610c9e394d2b3cf15a428b59e18252167ab32c9712cc956c620b814329de67843f284632b6167960858880a8eb036ca3a59e3897e1c12cc9c407172d5ad619d96b4aceb1884b3a415380da054acadc631332554e63e79538b2531fa4cad58b78e6a64a2beec71b2fb94dbe3e7936e994b1c9c65258098c8662da090c121301154ee3ec953a86eb08a41ba533b8f6e4ceacf0c73d082e050ca77825305de1f9423180bb2fcd677e20e87410b4167760b78880b3b71d0441d59d98a821462cebc2a307091bce379962eb3ab590cc30544f8c82513aa50d4a109cd674e97a899c8e731ce4c8959d181b6492ace7c9750cb167369a393f0b3971d1c3b759c98526239a9f8c34927e163c631898f0ab67042cad959c785620f9ace2cc790c4231bace1cc4f0c423132ce0c335123d548e0a19522b37f110c2375551a42e4bd4aa8570f83c25c3a157c7370eb20abacdec7570a3966ee29587290ee566e63a4876ea7eb4fd44af55338eae54cacdbc6212a5d4bde3f1859f0b3611a497b5551aaa21842cdac72b0d3d66ce237859eb363205c3a882b10e0966be324966ab27f0d2440b86210ac664facd6c5490c6e19eacd5c4b30b3d66a6227859eb34f18c433a59a58eca4e52cd1d2312e89668620b8b94b33f0adc3ac8335063166762b385e70fcd666e9a889d7121a259c2b2862510961bec30859998eb20c6accbc5e70cf166563109428b327159c2f3966ab323123c2e8598f81da306acc1c349084660344139983330d663615b831ab3171c3438a87928d7f1d4c35f55cd8d06573486b44898dbe1d4c24486ba92331a0422b891893731d444dc552b8c6254aacc4c0bd099613eab34c2bb2cd105ee0bd8162b30f6034a5759858ac61be2cc1c9bd0dfa491c95d597785622092b1ec02132ed566639b8792904b49541f346f9ab321bcc37c963d1049660638a831ab2ff1d24bdf58838eb6620a350c2b90d4165f639a8043007a64a2cbdd52732f31c9c412597780da0512a87c6812a1e534acbac48b0899082e0c8819304155ad615097f32d6965ce4e8884a819f01f40679474841700541055527938626f44d6931d2a4d082e46282098412016c10559718e925352b66d6cd07d964fe9ad993f13a21be44d65599902226ac4d689cf138656627bbc9c31eed490692093fcb2df1d249fe593f902a210c4e8993f139d65b61a28370ab5310943a882b12b5165ae4b18608b2d3036c3b29967a5ca1c8418e47e18fc2106c41b545b88ae4dbca2d93b889931d6440e87350991659606d81fea72f4e5c0a852d9a5b22742cb1c71705d9) (ReplayFast.packedGroup 6 0x36041c887c1076607644b557078d161a342e38490a44b1b140cb87b3101a1c4438494d10f2a3604d7b876707221a2c3478079010a124c25984ad244a264c0ec970712d63782b83c68b0d1e264c6c0973b0f821eccb8982d505ae0e2408a81ef355250fa4b5c2952e0e35d40ba97f700966b8c6d38da501de1ac44b55ae38d2e086c7038e0501de5cdabfbcd970d2e36ea912c7110e121b14a6887950e321f04345868f076619fe13c9ae92fed10fe2c89af487d75cec3e0833506760b6497d9aed076502e697187090d1a58dc05c9224832f1b1438494d10e22065c3ca94d1152e2a4c1e896c10a8e50220cbca9715261a2464282a529a2324419a92fb0e560f441de8b9716be6b8c60999932c5e1a2c64589c9044626f492389c311de27143a78a91152a1f2439588110f8219fc1a282b113660fac1b78705083e025c086930d18ce625c21f8607032d6c36bef84009b031f04345868f076a264cad54d759b0235d2d85c1bb035e50fad84c1d9076d6bb638d87c10e120bacc2b833506760edcd76815b03de50fac2bc71b0e120bac19a833b25f533a6c2b8ce8b5e31a243459af0ac130dacb0446b58fde1ad2d83c61f28a56c1638c8709352d4cf6347868d26796bc65df86c7178520d638487b310695346a6883d1191e6bc4a6887bf29ca3244d8288011006508c7068e2f0d161a246428725360e38646649aeab60f319c2d386371c816c166478e0d1c92323ca6894e519221a246428b970fa21c9470687190f7e1a2c3d9947f100a12e425a9b031826101ca5e8c493486165c62c5b03952e2a4cd715b01868a232ad78daf129ca21a2d78d4d1191e383472496c998fa1a2464287190f7e1c2434587b328fe201425c84b50b2e3164b649af0a9a3534471e545b990a324462c8c6718921f24a2d5aff8d121a2cd7dc07f00fa1bbad78c4f518915346a7294d0b5d71a2c64587470d12321438c87bf0e121ecc2cb8c5934d6312427a85250ede268443994d2a9a332446479af135d61a243ff86c50e321efc38487b30e4e3214d7d859718b269aca688c48b5f71f24362871b0d121c243459afab5fb1a2c6455afb889e12d434c86ef12460a8c4e19a6f05d169361e39a4d19816bae345868935e21c4438c82a727c66bac25c84af0a394cf6924933cb5eb12ccbe74e0d8d121a2cd7a8c8488ab1a246428c592542124c22a97cf1c1911e66eb804d1bd61a2c0ba80ed191611e46335af98c3e31cad7bc6891909336e30f8cdab5eb1b1c6455af3836e04f40e0943eb5cf1c4438c87c10f721a2c3d99ae6b5e31c4438c87c10f721a2c3d994e535cf20244069af110d217f43369ae6b0df1b1cc375af18f666bbe404880d0bda21a2d76c7c10d161a3c13c9aa8b5d703dc19f9ae98f820c3418583b2add75bac71c572d9b265cb46bc5ae78cc66b96a238518b5c71c4438c87c10e1249ead70cdab0d2e382ad6fc7190f7e1a24384868d0f6612c425984fb0b3611cabb8c0092ee16b76b1d80bb25c56b6e40584bb27c55cfe08e973ea1df0da41b590eeb5b31c3c38b8792b25305bc1024cc5a64a3312163c2c703526132973c5cb0b9a187423b92e6a6d312dc9b452e7a67e4b9cc945ad7a1aa47b432a91f8b57343548fa865723d95fee38397faa64b067499258498e7a1b6cae1542f8c6617b433b97f90a1607fa992c03d0036010c03c942f08564c9414d835502c2612420182790e1e1c5c3909ab909fa192424794c526965862d5cdab90c66123ca62866f0b9d6b5625a97c2998b10ac1aa93ef033a61246625ad38bd2201ad68d8a10f896b3e37586ed010d5e263839788b42b68548245acd8ade6aead52c4cf35496b2e3b084c50a45673ece79ac9a5ea21ccd63d4290f42516299cc75700aa013c2629338b58b1d6cc695ac38eae1c342818790b58312b425b8518b57f4b94d5199d0b0bb1b7435d4cd797c210845ae4cc582c21924215984d35120b1cc2e9441332132f665e86230c4a335a65eccc50c4232f2d5dc05100aa17427dec5a71f7930d661a9873835a185a61ad873186a63e4615862324463072c4ac7e904ba4c2c21389d313a24d3447a9895325161ced5d9872b3ab1f5ccea5abda8e61cf436d96432b85675636d99d4b57710c46075873b0e6303a856c651215961ce30e9326b0b306b4c3987c330b1295e52b8a5b010d224e0458892b57319240fd57b380aa5ecad5bc4c508be65d248cc7cf12316ad68bf8fa90afa4622d59c565312d6ac60ba93acb55f131429f851cac3f587c35b5aad8ea2272accdc7eb33356aaeb3189bcb5530ecc0f283b6b54f15a4a275aa58ec2148a1f6c6250aca666caa883ed139e1bf44255a65b4ca274ad51c4ab09216a861a287cd104963d63ed881d0e321354c7a58ff903a63fc30d5a9f8fd2212aa5dc56329756a76345848f0eba66443e286c302c25834b4e5937b26e148ad4dc4d101ae148aca9c68132a56236075988cb53303dc19f5a97817a13f2d4ac9bd1055495692a83eab527181c38244e98d3e248c4e1890489c313a437a84e0b4cf699c4de55a7a91e4f1ca9c49cb93966a4c3d195a6b5274b4c3ce89cab523108cb3d5a8f8e4e209ab2fc7ed2cbd6a3639687c9104d6a2e3ed964304ee0a6c1c35a8986b60b142015a878c0a1c12d42c46109f91836231859e8c17183430586fb0f4e212ad41c7e90f35))) (q (ReplayFast.packedGroup 6 0x1a5c6d24017832e1ecc00b880700325be41c6d36b0d126b846424019802e4dac3df87c10d121ecc2ce8019071a31646f78c8516c2368c69f836d172d2d8634b8da90afa34ca00cc7bf002e1ecc2ce8e0126d6065c05c87190e121a2c93096ab06c200643c782d7066a5c1427c8d03196a2fbc5b08c9504ba383c6df4d038e321c2427c8d031b2a342469f4d95adfe34246dd8e091c0e012c1448173320134266ca9af69a07340c684857d19e100663888709032e38043ca82a10e360bb407f80172d560f6402087bf0f66167400c871b12be38044309af704663244ad38c4880332b442a38086802f38040cb87110e12200c00b84b70f21005e0c6936b1c02065c05c87110e121a2c347868d0f66200c3c88793106e0a94082827b0032005c03480332f662ca470dcdc90d62386a9b5c1971c7149ee7068c8e9c03323c0cb8e0d1c71378eb638d309b2b115c6244cb79b2a2d7a516c71b0f821c24c3e8400832f02e4344868b055220144008197145a5a84a3f84b907b6378c65b83811bea1f043d992630cf937d638d870905dd32de3d988010e12378c41b82a9017228b4b5086892d5e6bfc9028197100a1b143df87c124d24f3c11983eb196667a465b4def9bea37bc2be8d388cff1f3c33f4de3945a5abcd7f82a92d4248143df819701720f6c1bf93cf100220146f14a2f8e361f04d864a2d945e28b470087110e324e12707cdbb09ba33ea700ca2f0dd6200415487b31c022a4c9df4e01945e20045168197100a19f26f1c3eb18b13656cf78be2945f065c400870927fd065e0cb8c7c945b1a243458d94832f065c34580b90d1e0aa413d8a2d145d365625c96f0945f1c6cc0c4a2d832e1c6c388868b01721a3c154827b145a28bc3c6831b03ba20044028e311b2a194c2878e44945f065c40088050e325ae40f092e4945b065c40088050d1602e434782a904f61c4438c871b0d1251fca4896b92e1e4b920cbcc7d032e2004402868b01721a3c154827b0d1228b41ed8a2f16be378cb5c8dc909720be4a3f878d1bb13776609842117c528be4008e01032e201405c82a90e3610ec516947907b528b63df87b3030a166a0cbcc7d1bba0f6440088050d1602e434782a904f61a243848b5f1bc65ae46e484b928fe1e340cb8a2f145a4d040434de387b2200438886890e121a2c6f1947f24f61e5c08187e11c1d49ee344868b28fe0f64400870902025394707ca972c35378e37596c9191d27be40082a90d121a2c3d9947f277e27ba6eec68d0d125e7c40088050d1602e434782a904f60f6c0c28dc91bba065c1f58b609bbb2014400868d0d125e7c05c83eb17dd065e34599ee817353945498a97032e02e4a6887110e120f441ea9acf10020cf4b6087969b6302eca0a4197832e38e269dcc91165b664c6094a47952e00fc347868d027602ec01949ef8e221c243ca88010f2d19fe3959a4287d7383c6a540b981720fac6e684170cfd23a614e82788cff2a4c05c83eb1b9a5cec33f86cb8f7e1c6c3e087090d1e1a3417581c1017606e495e467f972e32444088689190a1f24549868b191602e41f58dcd080a5cec38d87090d1e1a3417580c5082202ec6248c13267a00cc1a28c7302be6a346339ab313850fae05c973b0e361f0438487b31b020fac1c38a93172e34dc08a92e30c2702ec177447995261c4438c87c10e12664c93d8c1287d710443e094d101720b64c2b83b3083e0cd46c087190f7e1a2c1f59a7f165a283c59389ef148e50f40b088110f9a553c1a2861315d62424d598b0288ab06fc175432b9b3e37741b58d3a81731ecc195880d2d9602e420b87b3079d02e6a6887b30656202c406878b0dd65b2c020973b0f82105c1c4813b01710cae195973b032e534438887190f821a2438487b30ba611543ca8d812e260b5416b8181071225ac21f85f90bde13e4a2d445580825cec38887090f661bac37687ff2d861e5c04394131b010caea6883c50d960caa1e2c7b3101a1e24405432ba9a2065c19584b72e760e443e087b90d161ecc1e28deb101205d43c78dd7152a2a4414880ed08aa17a423c94471c310f1611986892d961e346428c913086248c4e19a6f096e1f043d98389030e6b8a195c0412e761d9c1c88d931af65b2c3c686ed06c235e4148832b29ee0bcc97d95aa832f53443d986c5032e20344049af70cfe1e3c9b58db107891b2e02084b72e761f04081818b010e0a5cd8483b2878b53443b3868b19161b2c020973b0722378c1b0824d29ee5aca195cd7b1af20f14474832aa9ef12dc0c0937f010e35ec6bc80dd29ee0f126f1c4b70f821a241d483b3076e5c1c0ec96bc9b631b143d9880d096e5344404878f0ece1f04344868b0d1e6ba412a83a905020edcb838c8b152a2a443648de302ea5b646d85ae98d8a1ecc40694d110121e3cd749aec9b63373c3588db09bc736cc3588de2b5db1f043d9841707116ba625b973b030e0e0cd71c0410e361c24176824d01fe021a6e6c71b0e120ba26cccd990d2e37329b5c6c5032e1ecc406867f096e5344404878f35ee1c6c34487090d1a0bacd70922589e211ba33fdaf729a21ecc3628197101a5cec38887190d121c2434687951b020604912970712d619fc021846f09f603f419d808692d7010414f936a8cff1c4438486c529a21e543b387190d161a3c4b582990cfd25ae6f086c52e0a) (q (ReplayFast.packedGroup 6 0xdb409743c180960a2443d438d80a204540eb80b88657002c057425f819a097c44b43198f821ecc16a83892e25065e153878b0ddd035638d87090c2502e601f9b0a802f0e3406a8197083e02e4388871b16be0c6400b804f00a60c8218cc7110e361a2c93097130631005ea7280d508f20cac0cb80b90e361c24345868f0d920e4c00b97291b69005e06a8b970d123214d818c13071a065c20f8b5f002e02e4388871b0e121a2c347868d0ee20c64175827b078207040628085148e244a3b8d4e519221a24642872b01aa1dc45cb46c9a9ca32443448c850e5603545cb80b93606304c1c68197083e2d7c00b86c90ee30c8c19a8c8f2f9a4b7c3b846c98e221c6c34487090d161a3c346831905d609ec1e080c5010a37ac2378de0871b0cac0cb841f0e361f042108c13152e2a4c1c640d58656065c20f80170e361f04d3f80d50842304c54b838dafbe100a06acb5f29ca065c20f80b90e221c6c344868b01aa498418c8321066a0cc4199804f0d9236643ff86c52d4248146488c85191e1cacd7540d5802e1f043d9838b34fe065c20f80b90e221c6c1c680530b42035418e438d802e1f043d9838b34fe065c20f87110e360c8402780d4865702e45f1419781722f8c1c68b5f065653940cb8689190a32443958323080a24144e289710ee20cd464747718d16322c70687708d93005c344868b0f666b6c40445a18d161a3c14c827a865702e42d086c91b2a35f4a728197080a0e34388871b0d121a2c3478c8518261cac3e4834906560c6c13d83c10502375c6948d99294a1d9c048832c8657065c2d087c1002e0cac5078b971b961c6c388943701ab1a3c34680d5027600ca6ccc01735cd36561958197081a2e5a364c6c50f82005c1958a0f0b42065c1c680b90d121ecc5cb8d951b9632146cc880d0d92376a6ccc6c5002e1a243d98c851b3210fc4064ddb887e06f46ba4a0fb4fe283a6e5c01701721f043d98d95071536de09b88eb809a126ca7846c981da0a4c362801701721f04344868b0f662e5c6458c8515222a545498e0d1b2a1b24406838b11d610fc0ba8de09b2b1c6c38894370f7e1f04345868f0d1a49841c1831b063203540f781e9257935f6a728c909a3f00fc347868d0142045c01946cb811a239a195c71b0e221684a1b8197002e02e43848d1f152635f417586cb0382244c19583c103de0c6a6bec7110e361a2c6be4d1f8b42005c05c87110e361a24384868b0f661b146428e0d101a323c3ca84b71a3e35f693093949a3f1c6c34487090d1a0bac0628a4788de6b822d0c38d16bd0f06345868f053a09ea0cbc38d35fa16846f680171bb6065c3e087b3148e354c1e09a7f071204540ec81ef25c635f468f808902ea35960708d3f945a032a1e0c3c1172d291e1e080171bb602e43e086890d161a3c3d98049072e05ac6da827b04fe0c4c92d926105020a7468f8dcb070e37e40718a0d177e6bc436488ea8783005c6ed819701721a2c34783bf078236d413d827f0626496c930829d1a3e372c69b8df9148e3594b518cff0116239a523c0911c1a0cb21e0c0171bb60f041cb8d5303ca07640f78d651afa347c0709745145b4e6c509c8bf0409065e0288053032d168600b86890e12291c69f802100da4fe45098d37028a16845988407145a292a69fca4729ca11e623c8c90948f6bf41c680170e361f0434487090f660e1c1c4823316be321469f86c529ca32443958a4730860bb4aa089230646323c4d187718e8e1dc269fc0170f821ecc1c48709101a10fc41e80170f821ecc1c4814318b21a24642838704661c643848c912b4e291c27e8c48996f35446af86b11aa924f636399e88a771f04d3f87b335b90e3605c868b0d1e0bcc13f838d087632dc6db438d8f8267aa0cbcd53072e36d200bc197002e14ec1c68d950bea50e21c6c53b01722d840cb838d27ca005c344868d1a7e6bd4be784732d2e124c258886724f6371c6d78e2f009600e471284d70c9e1c4438c85190cd6364c0bb80ef127934fe29d8017008602e438887bf0f821ee434487090d161a3c34687b31a7e200c6dd846f0b3606141ed806f2a6e37bca239aaf013204f40194def837663c26ddc083010a0f6a69fc8031a7d3656d7a94388a77539429d4d038e12576265acd031c21325665a8d828a77065c38887090a7632546d188030f213256344868d002e14ec259846f192a010c0cb8d951b4721a471e4d958e221c242ab936710061e4a29dc197287232540cb80170e221a24384868d10d214ec254969708de15043ca82a50e321efc38487b309f6166c07e92849a13342425384a51c393426ac68e2e8a7714ecd7e4b1189361264717453b90d232541c6801701722d840cb871b0d121c2434695891c2a14ec681878f096211bc27882ea8a771264026876701722d840cb838d27ca005c38887190f821a24384868d0f6614943ca82a51a12020c1ed8d3f08e6135c27d853b24c632d229dc1770cae03bc588853a9a7f1efc3f34d0980861a2434697cf08de269c2bd84d7138232d2681ce250d6236fa65acd770d62364a64ac01701722d840cb86890d161a340388055165211bc64a933910d1325670d8e48871b38f440196f9071a005a5f7c72b0f925f44a69438d8e321efc344868d0f66166cbe78473096252f200bc017071a0df4b554b618d161a3cb4940199c0a) (ReplayFast.packedGroup 6 0x5e4a699ce0b019610fc6a38d330372382c0659af50af602e491296b91a4e35c44ad889f2736607a912c0b902de34cc0dc80fd1c1648940659af50af612cc21f80430f7e1f04027809906164b8c084812703025c1c04397291c2a0a0415395891102125c24d8e249a6703f47059225019612cc02187110e3234ccd00938326cd34ce05c8e1102de382c065843f05ae34ccd7a857b1a6e04dc45292fb2b125ae432a8dab1bd238d414696bf1c2a0134b5ec49726695ae670592251c3d562e24d9334ab13382ca0ad225017203bc70f52fb9c16032cd7a857b1c2202e40b782d7087e34dc09b88a11182082293dc13711425dfa708ce0b019610fc6a34e01adea0b5c9f24d95a4625c92684d729270a5b6a4e0c6890d162702588c29305160a446d796f91bd527061e286ee88e701446ca40cb8172382c02187bf0d121a2c34687b3019612d4bcf846f0af6166c3f3814109ae5b2c2399225036a030cb6796d9282a1bbc9368051009e01140298767196a54dc4e08e1d1b52384c6e084972b1527064e08d6d1c2238046ab44738196382c344868d0f7e5e7c3d9859b027a010c5888e0b019612d4344868d08de1c2438c84fb1a1602e49ca8cfd09ae32d444480b48197382c0218473244a1efc3d984b12f9e166c09e80cb16231a34347805100665c2c06b943e8197382c23984b12f9e1efc3d9859b0fce1a24346846f244a010c38d868f1a12031c06593f935e65682065c0b90d16382cb6b8cc9162232d4b6d92251a16382c91296bd01720384344868d096211bc26b808b2f72222c443887f27364bec17980ca9a13382c23984b12f9e1efc3d9859b027a050470592250d165b5c6648b111a16349c05c80e7006a1a2c70584b12dae3324b6d86890d1a11bc26b922500861a3c02780f90066021c04482811a1133f607680e719f9342665a887b271e02c46854b119622384c2538e18996b05dc0b48d5888e702e470596cf1a125b64b6484732a6e562465a8d251a325b1c93d4cb58172382c23987110e325ae40bb81691ab2014465a56b98172382cb6c96c908e654dc68496cf0e221c64b5c96c127ca014c65a56c19c165b64b6496c1008e02e4b6793acad8300e469996bd036a3582ac4c0b908e654dc70596d92d923424b678d291c5e36bc02381770072081c45f88c3273621fc97d82f3019949ee0bb80392d8132d6b61941488e7382cb6c96c901725b3c021868b009e49ecac4847325c60264b7f830b18ee32d4b94c04d009636f2b7fc71b0e120baa239ce0b03321c6423981152dfd11ce38c87bf0f821a243468472adff52f495e4473824e04f4a5e8472a6d74dac70a56f18e221c6428c55899c1650e402780432db21c643df871b0d121a3443394bd08e64af43f3813d1a3e4b8c04c9739240132d6705927b009e5b64b648d0901725b3c02187190f7e1a2434694bd08e64af42bd87e7027a4b8c04c96bd24020c2c9f28cb52b1203bc0bb929cadb302140379414ad931c643df86890d1e1a3412a94bd0fce11cab63c04d008a348425494149bcf05d46f356c389521472b60c28f27595af601c803519f15ae6af380b8a5f70a0497d93e4aa6f03bcb984d33806e00e469955258e221c64a52c1f50a31505602187bf0d121c2434687b32f9e11bc2cd9989027a4b8a93dc04f00861efc34487090d161a343d984a919925a5c28a846f0b96166ccc48d948173382c6c580b9009e03d493d9415030606f40dd80430e321efc38d86890e121a3417682ef2dca0a7c3f3808708e612c427d5415a4f6010c3df87b30b365f3cad59ade8143026405081caa4f7013c021843f0e361a3c34681d12b56569ca0b80328173362ca0a8e0b0172010c344927b00aa12a4b4b94a51b364894a9b527baa4a010c38887190f7e1f043dc87b31b3649ec0df944503b6148a93dc7110e32072c912851c817349ec25897cf2a4a02e20cbc6890d16065ab59c7b310195a9e4468958ac370e0cb6555ab8d1e1a3402780990066569e3df87c103ae0744093558d83be1462a92c04f1a4d53de0b395b2865b022c1965415a82a362c70586890d1a53dc258922508de135ca9295ad1a09549625897cf244a031c02195252a6f01543df87c10f721ecca1f813d0b365c1ca22552580aa366e0cc8d9aa9ef382c063927b018e1c4438c94a50a39534644680aea94b1c4438c87bf0d121eccb4b851f2d7e166aa0ad4151c1549ee0dd927aa82b505438c84770e22031c28e545b8f7e1ecc2cd54158d121a34258846f09ae56b4a0a543782ce6792a0ad2251a15504e38887190a394e56344868b0f1a4f8a9c2c3ab16c14dae71485ad1ab54c0e2b08584a57b1efc344868d0f6611cc23784b30b3549ee38c86890e121a3427d847308de01c4d6f80b9827a02e292dc72b0f924c0a912c6890d1a12c491252059c6a38542da8d5a9c931f24d3a4d55ad4e39242d385ab1aa9392670985b51ab1386e028811d141d383e0458e0daf0a382644a80ae9c0f1c64388851e9c0b12b4b834e018b5a306a6f7c7bf1bdb014402a85cc9bc304440a64ddb853a20226ebc04f2a49284e4558a129b971ac46064d998f1e57da6cac11525c5347e0278d1e9afb1a2c3469aa2948f4e3cb8a4a0f8d1e1a3401e998686170a6418592fa9227023407480ae8ee3230c47f8171051a5eaa364c72d2cad184e04580ae88f3))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1402083bb24d2105c1ed45218f821ecc1f687b90d1612b4a2385a31a1603ac04c96bf1c4603a46e880df1a460c2c6df8d57087e37946c0839701d600046c280df1a46016c0ee81d102a237f4b4f8d6d115a005c088808d117622e4310973303290fb668580df01d6026469180011b0a1c4438c958c8133026468580e91ba9026668580df01ba148404c850b1a4d02661f6809911b6256e1858d2691b70a9469984b716721e3c46d8d291a421ac468d43ed9a6612dc1f68b17013334cc3d988090172113c38c870901310fb605c86890d160c2c1f68d290082256a58bc2a5096e2ce43c78b1696731c4438c871b067e5c3cce84b1791b634aa4adcb170d2e346246dc18b054a1c24027972126ce0f6c68180688a43342c07480df0002345c6bc850f0a160004699830b192a364c6c1804f1a9e12dc06e80b9089e1efc344868b1b2217442da8cc715be35d49b3829f0632061c9b4443f9a16000421f85210cde362a290c0eb000236143388e26887f1efc21f84798c62172a21fcd0b087e11e446d8e290a42356a46dc0b9089e177e38c870909f9148632780e901be000402d805f01721a2434585211a2e35e46c18d33061610f42d68c9508fe325c663892508ae254c2ef45218ce638f223ccd0b01d6387a21fcd0b01d600046be82131b090f0eb6b8d7c81331e3c27e97608003017c05c80e701c210fc0008d0719de34cc1858d0f19f6142c682843d0d62026467983c319ea044423c847f0a425b7223cc50b1a0a16d42878d0c878702e42858d05087a347c2878cf11a1a16d4bd389ae8133039c000843f1a0e34cc68780e119de0c2c67d850b1a0a1ac41e1804f2e7e02621e1c0b90d121a2c02083c3162d026600080e7087e0384677830b19f6341c6998d0f0a163414358871b0f821a2c67a809919fe100460683df03de34021e1c69719f1026600080e7087e0384677830b19f6341c6998d0f0a16341435880b90d121a2c16a8cf90d2e31fa000c43f01de016c05c803d05ae0004a9b82d91b4e013c04c830b1be64b8c6df810907861a5c71288db167235b44ad847303de11e46a18dfd114e0db448192992ba607c46f288051c592ce616b8da72d465c7c6a1495b81de00046ab843f01720b5c6d383c30d2e38941539537009e00f404c92e301ba1efc3e0812712b622ac45f82090272021c25d96ce92b703bc00080b9087e0b5c6d383c30d2e3894a9b804f007a02649718109061636fc02d868b0d1a05340a585a307325e74a928dfc91b703bc00080b9087e0b5c6d383c30d2e3894a9b830b1b7e013c01e809925c6042416c805b0e361f0446688d3114a11e46ab960312b60e441cb8dfd1bca20040f49a1b0802566a23ccdf3007a11e21e1c0ef087e0b5c0008da72a6e0c2c6df804f007a0264971810905b237cc02d83c31bfa236c46688d3114a256c6ab847988e611e46a1495b80b60e64b0148db8436017411d43c3887e0f0c15280ef05ae00046d39537061636fc10d804f007a0264971810900b6017406e87bf0f8207bc0f495251aae049c0fa92850476388c25688cd1c3a22ac2d5814c87870004077843f2a6e0c2c6df82d91be61a2416b8da700b601743e0868b0f6637941c3836717765d3446788fd0786574c12e8dfd061a2ce21f6c0530b424d9c6c0400181c2349c000804f1c3600f404c92e30212256c6ad426186da56ca02bc7ed06920fb2000ccfd009e00f404c92e3021210fc1858d3305ae015c02d805d017200ec28582611c32357c6e38daf087a11cc10d8d4911b604bc44f88a510d6234c00048db9a920b5c6d7836d05b237e2130c43f05ae33f4287850b16860c2c05c87110e361f043458d631ac235346b59769043607bc358892d10ae100c6b38c0d11b6005c2128260968733f46ad81ef01b610fc16b8d330132013c01e92e3021233f4287850b18621f043d987bf31fe0c2c101805b0e221c6c42b81fb0806005c239815b168635046de8da519b2234c452812f06da0b646f84cd9b00602e25a1c04f007a02649718109087e0c2c34482d700ae016c02f80b9089e10f45a18d352fee372466c889f124a11ec2d38cd50cda370266cc30b05ae365c027803d01324b8c084812f06da0b646da4b43817210f434586b12ed230344938cd91b3e10942118b4299b302e401d86890d16086c34b886d03263362618c7c10f661efcc7f843f0616015c05c803b0e361a243458dc51b5a35cc6ae8e171c82086c21e86970d625da466c892703de21b42018193186134ce25c939499fb0264027803d25c604244adc14700b6017c05c850f0a16481470a814d087a5e9221fc0ed1ba9032e09e859e8173382c05c8d330196505467e40cb817238440b782051182382c0659af50af6384405c88a112b610fc95e84d7244a57246858d711c36356a912d38f11425dc4058420d81da0832699cd331c16032c21f92bd09ae6bd42bd80b91c22342c07393831c2a4bec9128d70a707382c0658d331a161c2421f92bd0e3213ec26b850b2b5a349a97dc0b91c16032c6998d0b01ce12cc384843f257a1c6427d93951c7238440b7803709ae6bd42bd849b25f6349cbdc888b271e228caf283c12b920a546e18d5b270a37a297dce0b019612cc384843f257a1c6469984fb272a38e46858e1135ea15ec05c8043009e0c2cb9f8dc32d52356a912c95b2ada) (q (ReplayFast.packedGroup 6 0x2a12515cadb15be4facd0b8b2291b70b044ad8ac911b64f9c50187cd00ee01d4039807902622b6c15b93eb158e1d2439388270f3627144de87e912e248245618cef1091236e9f38a03080a101c2148a3c8583236c1608a770fb2010c02094ec9453010402194ed1635288e0249436858301d4039807700f20b044168a56881f1b7440342c199e22b6c01f804311b65d243ec82c1143e288c3f586230b32167c2e9855f0ad228842078a2919e6273c97a9429143a325c51587c92425103e56d8a1f0c461fac01e80430eb2103cc2e8a25267e273c97a9429316e2872207ca1f007a010c23b85b9316e253450e92f528510b065378adb008600fcba487d919f60b044e789d525ea21d4a69840f192e32dc2cf8a670abe50a4527440f8fb200fc0218aff008600fcba48ae515b64bd4a308aad0aca00fc01e80430b3213dc2e985250cbe080cc70818f033a291421183492aa10b0656d8043007e5d2467d840f058133eecf38a42881f2b6c3f687d926b6266c01e804300ee28cc54286dd316e293c67c8a8b0e662184207941099f31f24a2c4cf199e2236a160cadb00ea01cc00e807700f2497424882c10c3a6884521ccf915ae188456942c195b61fb49ad8847267e107c52182c1303133e6311862515dd33d63ec85f510ce201a678c7d9008600fcba489bd24122b6c6788a1f27d628a4679c74927fa2c9c5104cf1937a482456d8cf135224fac5424cf194662b6c3f68043007e5d244de920913861a0440993eb280e27e452f8a8506861f444cd8623135a29bc2af93ce99df107c9a24cd9897e524a663c52b2cd932de2b4803f00861f7c2cf4c97807a010c39f8c31898a13f2595c68127392c6e9f58b1a964f00fc02193d8963f1c9c4154b138a56673a581d07506da427a57bc7c30b3d2bce1478aeb8942580256dd91d15252b3e85d98af1f012aee3eb94ec956f1d0c17548db80f201d403b807314ad0c7604580df1c1256ba098c61d310a236c0438043007e04c455b8acf2e92007430e831d15766024d1092212bde12442ae878d2bbd2aee30e988515d62c0c30f882d16252ade46d8087156e2aec52f862514cd0c7606d876508660c7418b872104ea6afa55dc433003a187457b4ab781b604c421988db010e18740b0923f03fe067c01f804304265d2455b862115752ac63e7945e826304c40b084330c3a036c0ff82130262187406d923f086605840ff8ab111b6021c9f5855d25ca1c3439081b32e352ac609888db010e0584219861d01b648fc55881fe8b2b06cc2ca8868956301040d999188263236c043813115e610cc00e861d310a2b6c558862515422bded108c3109212b6e21988db15b6021a579c433153a2b6e618801d0c3a1314d5f413191b6021c098861d2fb20074d5f870d0fae644a098c43311b6021c00e861d310a32542488131163e1d9406d99d12b7e0c7425e832315b6188c3128aef15e62bdc888874d30de2bea56dc61d0a3614945698adb15be188422b872d0f9e595c56b86c722222b8a58fc61d11b6021c64a801d09226882098c01d092218745758b27163e04c4d108b0282631f3c39684570c3a12fc30f8b1301b6146c2a4852502622caa64ac433186309d415b981896871f6c1a698a4967300fc02185e70b311f7639393048e731f7439c495b883a256a58bc7db069a652a4adc2b70e825c6a496c053009e1c8438a832091b70154029804f0c3a1d94adf84330641168625499be8a43584cadb970888ff071417281c6887f0394bda43ed82d25b7a1e1c359024d09861b58faa829f1fc4ae641318d8e595a02fc72d2cf9003e0078d5a80b70e5cb9140199baa038c693400f801e000400c81bb1b1500660078001003206c46c54019803200046c540198f7e1f040938019001e016c05c844f0f66062c0df859f00be03940718e1f0cde12dc30085a31baa0b5c6a38df704c236aa02fc0991a4d00661e18d270f82003c0a783c3026206fc3d982d724c6039470f8e29001e0b5c3df80b9089e1ecc2ce96d71afa34cc6a380b9089e1a242be805f1c3237c46d280192e19017e085805e8263000402d80b91b0e34c468b857d021603940988d85113e5b5c6be88ab2eaa360a1e1c00f007a1efc3e0804f0132366c093414f8002053c6bc8d871a62038c078810b1a2e36142858d8300bf16b402f414f801e1efc3e081b1024e02640a783ed1a4a16b41e143ed8b4603940718dd11ba635f42d68dce8787347469083c32e21053e6ea80e31a26042c02f8d24813300f4347868d1bad017e02f80b90afa56e2007cd0b01d237541f680992dae35f421f8d0b01be000406e80b9089e1a243458d330a42003c1c885a1162e353c68b8d871b2635dc64a8d83073216b46bf8cc71aea07a416a96f90385003e68580df12b614841f68d3301325b5c6be843f0002016c02f805d01ba02e446d8b171b0e35dc64a8d83087a16b423f814f125a003cba84b179a6650e415287110e361e3c19f94e52e1e643c43448db87da34cc04c96d71afa342c06f80010f821a2c6a78d15196e07741dd81df1aaa2fc2290c3ed1a660264b5943ed8132342c07480df01d600046c28d231ba20c2c6df8e1d1aae1efc3e081dd1bfa0eec0ef83991c46172c2d58bd48133342c07480df01d6000406e87c1013236146918dd10316013c18583ed095a1484152936703ba) (ReplayFast.packedGroup 6 0x42cbaa4a578d2e15f45d14a4f887a125422d4a4585420e04b3c95fc948700d406f8870947b039c0778eda9473159c9e84a338036201ca0d82a9298d28a61dc95470769289606d8765085a5212510c01b0eca123c36199d1353609c4983944102ba174250fc7f9024528763ec859a943312dc6cc4a15893a12948dc4a03879222cc0a849ff85fa0bec88e49f99e5e3ca417c8f3c93eb1f64d6949f381c603a472c49e38e860af405f82ea9327006c3e19abb32ea00ca2c3c0392add05360b6814c81570b0c06c80aa8b03161c3d0858090730b9c176822704a91b7e00d808726ce0a9c4044389803604149299367101101e639886e52b8501de0b985ab0bc64ef44d74069876a264c1db4043803601449e240418036050c3ed83892c761f0c99d403f8dbe1e4201ec03b09ba1274a46401d8e0e1c5c177401b808620e401e801d003601dc9f3827713e601a454989e314320d24210803f077a4d3c53f98931002686a01fc9f3003a278c41c93e7143201e4021803f00820e142029a7927e127ce4f98a32808720e402194ef14ed27cea03883893d31f34cbc4839807a20e454949e78e4e2776210982480d301a4542483980d22a1403c89f910722aec393841f304a59cc51949db90e6588a41cd81d2f2227e403c87cd102201a4bae93630c3a2a1452f8a67143215941a187f332f520de42f940a8c1f15943074079906e2a2a034c83700f2217439b8068906f01e42b4c859343501d603a916106da3e9203cc03d152501ce43199da807b00f42b4801d00e601dc19f80788b3b1f54431883884c30d14ad4403d8b3a00f454587330faa09822cec03d083a2a2a2b4c03d15150986430883680f31074c43407586ce098201ec59d0ece01d403c859d0e4e2aec01e899f146500f603a87430ad22aec51c859d0e4e00f4020804313ea282c202991a933f101c505456993fe15a403a89f3003a010c4cf89e713ba276c1a487ed08466614c1e89e8933f28642b4807513e616743a4803d0082109c4cf97bf0646101417349ff80ea16743b3807893e71f1c3e587c914522afa4cfc0750b3a1c9c3a4803d00864c2c4cf89d280f30074039803d008201dc3a182bb067e0baa03acabb00ea109c50c89ff00ea0d5420f92d080eb27fc2b4807500e601dc03c8a0313e648dc2028a150f96295a50ac59d0e925efc50c49f3940628544f987cd143e28744ff859d32f226f49049a450c3a633a50fc59d0e4e1d2400e801b19b24c14cb88a1f3292289250ec59d0e9253545104a15940615a42ce8749153228743e594d49407293c2b4807500e601dc03c8a03139e21cca478a569407167496a87eb14be4c944ffc01d13c615a42ce89ff140628f450a87cb34d1280e212856900ea01cc03b807914ae16743a487cb29aa28624f9c5690b3a27cc50187cb32e127fe2ce8727147227fc2128b1a93ff27fc2b48a3d291e26f49238ae5147316743938b17080a28cc505c425155927fe2ce8727147210945569825080a2c5c4ff482d8a5647b22b4ca0b007e010c2cc85d3105a16743ec97490b3e15a45218a45342e2b5c5898ad2948b275496b88752c4e2bba505c82d0b3a1c9c01f804314162a943ec97490b3e2a743e1856934322a844e7967510e61f3441589ff080a652a505c043007a27b6262983a8b3b167456f8a0b0f9a00744f6875114de2b1c5228afb161a51644de920915fe2b8c421c7eb10852bfe01f80432e912bee2ce8a6f158e2bec59c8ae295f700742ce89ed0ea229bc5638a4519b2488457d4adf8fb600742ce89ed0ea229bc5638a45007e010cba48ae319b22c9c57d459d807e010456f87db27da2b7c39b8a6f0b3a28cc02194ef148a1cbc00e8a771f26278a2cec7db104201d4039803f0082010c03b8079080a652c1c287c300d2200c2ce8a5695bf29143978aff15762b7c58dd82513f12b7e56f8a3295ff291400e8aff084a278a57fc737003a2bfc9ef89dc95ff1d442138a330576286466298db14be33645334adb8ea66172556c2b1355929165228a849087188c4214a6f950a2ab450c801d15b64f9c53789bd248e278c572ca33159227e256dc04327aa4c9456d4adf8e6e4f7a56dc03d008629dc52f98b73276293c533845701724c62564c4252a9d2b0e25e84fc955b2a1400e8aad13c52aee00e89e2955b4c2c4e7887314df523c522d97d149d28ae1a18b2a92b71f2c397946f25511ce64cd82c1a58a65e200ec95b0582501c9f582b727ce007456d8a19150a28cc5459a91258a1ce401e8041351e523c2029687149d1ce63e787cb14ee1ce45454a298082010c39d86aa91b71494c9343b38a4a66e2160c9f915b600f400d8041056e4fac54288db14ee0b0452787432b420bac202832307661c943a4803d008624144e2899f92e2267c3b948db8082010c55d42c1a7d62a1416083b392b62a2a160c681003a1f4c56d8813291e69ac4e186c50d8e29fcaef95551432297c3f6955282631f24a90401d8582256c46d8a8b003a010c01f97490fb228a439381311056101415b971b0e7a29da00ec7d9008600fcba4872b0262241441685990b3e1f0c1d9801d00f212442028073007a010415b93eb2d0e6224b8d855d0e0e5c0a1d9d5df04ea201421983b2826301dc03a807300f204c456d89c5137a25c4904933f145629143a49a45083e0adc9a24a45a806))) (q (ReplayFast.packedGroup 6 0x57c0c08d432372148a205c40b0aaa0aec1a787e50e7a094cc3e49e1898a5a1407b8cc90a3926de40a99e28833430432b91ce84970e5c1f641a58dca1e42039c07314fa069452e8a6d007200ec7bb8a6504962a2420c8a4d136e2a0c2708a910fd268345f78a552c8a29d24dbc03900762fbc9038a7514aa1f5c2b385e928d1138642e95da8833092c54484bf0e5e48f44988935263a48244e2841915226b1c40a861d26562a0cbc88431321a5f6c51882b113c1092ed0f8a83049629342708d83126229d4904948b10b22a4420cc9b7267d092ed0f8a8313b21cfc41d8859152226dc99f89d313a2260c4a2925d14ea092c52a92490fa610644fb4f77834a488c52e49b78c42488c53241a594da069453a89b7149a360c5419271343e2a226c1d25d2caa13824dbd27115121cfcd0f883b1506216492e8a9112fa188cb3141a5834a2a243eb94e689c300d401d84e0834b29b401b81a514ca360c5488623267e27444e7894510e6133c7da89d91eee26dc5264f7793b251643e68e2313ed360e7bb8a4d1f7a270c3208fca936f11ac4db85fb1b053f2eaf7932b14aa68f45414fbd806e251432095ef1f6b29543e5957e9eef133c320926d26ae29520d2ca6d034a293491e92af28c1069630f89d9006e06941258a552afe250c4a2931d1eed092e01a803b006e515c23586e90dce3b3c7da80c30282021a0d2c9d90f961f3452a824b13ed01ce03981a51f7a609c5264fbd897e48fc91e8a55126224d42fa931d138a3ef44fb87cd28b13ef601b87e7333a050c2af8a5d0b323f2c3048cc91f7948763a693fca40f1f2c92494ab32f137f63728c22834b06949108a64942f0a841ed455b8ab65272315c8290f46481a0d2c07314fa2954532862b13ee285c0d28a30942f1f2c203926311de270caa5462b93b237f45188a1714ba15bc3159391307e3eaa50bc7cb10221a0c01c803b006e1fbc2b09303128e250c4c188cb06820d2450b83d128e266d453a424b82861f6c01a803b006e11ac90e859f1cce092c05e8d34a5d700ec929917e80e701cc54452e3806a00ec25f872929424922968c55b067a1e6295ec73710ce509483a93e0a4bb1c9492e52998f9e58d293bd29130bd49ce3729756a4db1f2c936894534e549c601c803b17dd49b601d80372605498e01c8037080e65b292ec03900761b1c34e44e18a561382929c035007600dc76781c11f6949262b198c0a46f1cac48293c7246d48fe3e585633182251c49a923d806a00ec3979568a46f00e401d87c90d3d22ce0b583951a3222cc93852259802101c5c2520582220652901c3972af148069d789129b375c7c1b688d3114a04ba00dc01b1b3511ce00d8472a373006c9b4516180365cfa517c01b145d27be00d89eea223006c99e509f803656aa83ac01b359d3eae00d98f49f27006cc094f2980365eca72cc01b35a1390600d957c8d4b006c35240a78036029a716c01b3415389600d99ec9c47006cad84e1780364bda708c01b2a65382e00d98a08993006c2644e09803662e26fec01b319137ce00d97dc8a9f006c2a74df1803661026ebc01b3065374e00d98389ba3006c9d44dcf80364dfa6e4c01b26b9371600d97e09b7f006ca704dbd80365f9a6dac01b26cd36b600d92029b4f006c9244da58036494a6cfc01b2e15366600d96ac9b27006cb1b4d918036533a6c2c01b2999360e00d96389aff006c9784d79803648f26bbc01b2a5935d600d95869ae7006ca204d6d80364cea6b5c01b2885359e00d92009ac7006ca224d61803650fa6afc01b25d5357600d94089aaf006c9dd4d4d80364efa6a4c01b2711269e00d89a69a87006c9834d4180364bba69ac01b262534c600d92e2939b006c4e64d2b803649ca694c01b24d900ce00d8032810f006c0434d258f7e66a405c4d2380361ef41ae835b057654ca690da5f351d34763b1875b04f1346e00d84b726a534660b5814a9a2f1f3cd2b4ac7809a2b1a03bc4a300ed345640a94ba94df29bcb2143ed82220fb229dc4170a75344e2039aa091b300e446c4d0f8c424d52686c62128612c5e3e48b16944319245104d07903e538a21fc047087d270625c89c09a0b1314d3e4d038f9e694a680c72d33e933fe39698aa99fb1cb4c354ad795ae5d6267dc623298504be0b3812e99e71254bd040ab89a202aa678c643344133be2189858996f15c4cba4c978ae26ada59cc64135490f3e3ed83ce964f1f6ca6d4b238fb658ea1c3c7db070d2c6e0249044962f2044a874b138f966612586c8152a4d2bfebe7927695f71f6c9314aef8f9a605236cc7310db12b9620b987a95c72054c594adf80a65a2256bc7b52ca12b4e310921288b3006c25d82a7271104be085812e807b137422c888b0162000c006803c958f03bcb5e4abf82ce042c2da847b2de501de3288076957721cc90b83452c5e1bdc1f34aadb4ce5162552c73d0fc611ac90e823304920dc4cf0801b08d615b498992ef352d0b1e00d87d92fba0b1c0ce955735124c4a380c7030e0220542b194bb32d52a863ea883c9517159c5454a9d8ace17a450e4a998e0e1c3428e4a938f6a1732545c05500a217a42e64a858cfa06ec2cc4a7fa55259649b74a77b47a4b14d0c4a6fa4c21b741574521843614821c5c7db0715299e9cc85e29253006cbc748998b6a306a23dc89912520324006847a94bf) (q (ReplayFast.packedGroup 6 0x4cec91948b3822222caa63c1431fa53f6e73e89131fb548cebb287e69c5749b45af4e2182e2571c09b4d8d9f06288c7f74d298e7a2ece3eb923297532ea45d94bcb935e55dcae44b3f967e38dc6c686551c412cfe3dd871d0e261ec47158bcb167e165c2548518967f193c59f8e3f1796531c715881b0f761c74389870b0f62206443487950dba1bb428c8a651992540c69454c790361c7438987b1103221a43c5880d134e013c28f4a278d620e5c5134bcb9c7e1c74389864f0a326b0402a8bcaa61b042cb914bcb8316206c40c886917962d22715cb3f1c421c74389864f1c6e1944715818b358218025e5c1010676021a5a4c81b0e261c2c40c88690ffe1e5259fc71d0e26147c0ee8dff0e3a1c4c28c84850a3e4c3497281dd0f7a2f2c59f881b298e2d245f154c79036207c6094b3f967e38daa61c3df18192cfe59f8dfea61b1eec0be818b0b952f2e0ee80f5259234ac9864b49903610845af4b3f903a207c3108b3f1796109c5a44b3f8846109459f54bb8e3a1c4c28f489db03e22746795115a7365e12887c7db06f61f12785c04b008e3c2a884d10f22120a4c1429114a213443c88482892279443e14382950522443a842c289052a4212931d091050e42925c1c1811e512cde14a98dc92233ca425d94ac91232e0c5d68425166d1026c6183df114e2444204425f8ac6498a008c2fb04bd00269db857d0012004444854abb44e02baa54c16d2f4552868f68ee709ba472aa4ec85103c2214aa46c7cf30a1376e1588ddaa90b117c019548389621572352c85d0d4951d660888e517c119d633c867528df06240818928a8d30adca2fc6890e7a1c8a359c7470fe21b1c3b7966f0d65517692392090692108cb2f54458fb66532a21d51d261546e63f58623108d0cae02791b8847f04bc452888d11a6090411f805d0655510625895f6a87f129c14a97c4829b0444251814ca8731edc3e18596a86f0a5401b81712bc950c6389871d0a39507e16582db0a254a9e0c0829b07563ca413d92a70d75505601b95c4a823195cc79540b82165b72a04c5ad021656e2a03c18b0c014fc64089954a7db17d433b52f7ac860a7497b52438baa68643119242a7d71754d0c8623345d4f9e3b2970299e3133c67895a508926afa9f0c76528e94f7e31292a8a7b308b413d4c29a88e4eec2484bf18fda1fa43f58bf09843308430f8c28a7a303dc0434ec19d8239a40748f989d8303ac0788e629d4b3a9473480ef1cbd3a9607580e71ef939b67368ec106d63a929e3c05100a60ee29e2c9730cb5327e3638c9ea77f014c14e8086a5bb1dcc96e92d4a0b34164a0e506f8d8a27d2832c54b0a8a021a5d7c70d0e0e013c02a852297532ebc310862317512ebe5d7862517552ece5dc8bb30c3e2eb25dfc7cf0fa62efa82cc5cf16e2201c247947e985f1fcca414bf7b17a1aca5e6d05920ca1db48374b71b26a201a52bc36d14ad2d2e01d8039006a3a7a5a0cb41185e2fdc2108b7096832d045a5842717992d06212842316814ef63f6839aa77700bc018835ea753021404086008daf1a5c25086d6a73b1bd43d08608a45314ac91453998f9a101ccc144d589a613540194cf58c6619e22adc8670bea33d42ad87e720ea0f64a0d53958fb60f444045391831e186291dc76524753eae2698faaa7131f142cb844f01714e0e3a799409323264413b4ddb8e96265a4c8c29b1bb5235e2b184bf08ae54e4d168263130a194449b84de84c7115ca2e953880271ac436a8991124a235c23e801304c54dfe04194f4a6d30a8c154838a9533153419c80d315321e5a9b3c7cd360d4d8e394852b33954d76397964d28c10b1e21582c684df6afc21987211a8609bcc0c42c1858268629abc74d19b14d5662293d518814d4e9ea8c82a69f0d14595533d8c46188465f415b84ea056a992d325267634d40cd80bb03954ceecd5859aa64b3e4cc858086a6330ae4be95313896a4c1e2238470a6070a9415082e6a5f70434b0452f79f960e1c1a88276a5e300d40749334829b05b42f193bd02994bbe0759792a55f1004b0587c106ba384255dc407157549c642c95daa4db69c459e8423168d2246bca84dd1121499634487d70f89498e5a28621295149765a28621328948f63108b45108e21244b3955ea39f1cf4ae14fcb869a0e1a12fc28504bd3ef60c385912f2d3ed60fd959b03f1056e3ae86c3091a036c219832105860afc705803302b6558a7bbc4252ae92d9e3f685e92832159c4fa83bd0d8a0e740a392648dff1fb45a289670c42204c2b186090df61bfc4259967139d2d1631089d5108e18844ea8b4510912d962b399fc968b18844ea9a451eee2d9c3f68bdf0c422d144ea869f348a3ddc5b38c870fd64c6c6314b458c42275434f9a451eee2d9c64387510fd61fb45b28b450c9227da7bbc9d5138e1884aac4b679eee687c4ea862116cd3dded0f862113aa1a7c6444b67908e21244bc87eb16cd3906370939e9b072b6c36e8477100e174c2dc4b678ea21b749a58b668d3f1d34d4f43638d020db41b1986d0d3d2a0e2d09759322a172253ec143153929d614b98ca94db04fc1c54a658a9a5b5252ed2312f09295615e80bb0336505a526c4b90ab927de3ae98d325fe123caaa8273053a057c6b984d1298a148c25c80f9283e021a0afd55525fe0a74139848f0eba634c72085c93322) (ReplayFast.packedGroup 6 0x15b42b38ef514460a148948f6781764a5a77ac493093234acbb991d29db7200c0c487e71cbb15b42b39136911f02ac05b81890162050c2bd81b1111e47ec3b682931f923b6c07481cf207e288ca55849309361b3c04591d500ca3d3402a910301ea0a84043488f8156200c72e888f0eda02dc0e781b1036602c40a1857b0fce16642b5856d0ace3bd407180e903a2395a77ac29306c2000cae48a23114a129c24d888d1daa473405780552ee602247dd4003a072000c73c4e5d911e0a4c3b680b70156073c05883231006050c0d88e69006a3d847608fc1094e60144458ef4911f02ac401888e9b6f14a42988c3e911f02c405b91eb298e073c0d881b302860d842bd87e7208615ac2b688a5111a411c77280f1295602d40448529252e288c1429130816f02c405b91fb0eda47b2369cf611f6601240b48fea8a2b4f6493092668833206cb06961c820f041c04340b7816e200c055420d8542499a05bc419015602dc0a181cd06fa1664058832306c215ec1eb83d90a2a083494386d30eda42fc7f48f7d28124312369d275111e3d9a106c0ed041a1db47e1816f1b6e04dc4529033239a5d3c87c451580aa12a404380d1020d0836a76820d1ecd106605b81430fce159c0e294db015502de7e682930eda397405880ab028615ec3f385990ad615b42b383d107b2058c7e180b71fd24a1c862810b14465024adc80e3217e16ac78a8515219102de3b681c706fa0f647e183d705260d840b78db7026e229449f88d3253a106402a84a91992021c35680c3016e1684019869104321b4c11e84a721f94a763b694d51f853f3672e80b10156050c1b0857b0fce071c2b6856706fa63941ec81631ece53d48694f67a4ea3f1c7c18f671f9a3e447b184a329da012401c828b253939760a181b901361f9c2b5856d252e39743b687e70ace050c2cc97730d8202c405583610af6536ca6693b5083236dc7f4908b282a43126dbc037052603b40b78db6883310648e64e5d816249d43f3856702861664bb980ab06c215eca6d8e5d1fa653d610694eda3d6195c8f954db82fe0f442f254d586c208321d5c17f07554ed610693b4a99b3e547e08f611f7250562d686b118c14ed67f490bf250e431408585ad27694a5e0298fbaa4eb03b407890caa26f0f440b143ab8756058a821c137025e05cc82150cf87ae021a781c0471e053a0607180e91c9d38360768e6f1df23a0470640b1882e02c2447d0811fde3a6c145888f14451126224859e9fd700ecbd74fbb9b7a00cc11292669f5b05cc0b38fea945b28b40644f6382d205dc7b14ef3894e126c7dd4e819df2022c7374e5da4ea433c86184991b1913bec1a80bb1a6902c6055832302861d9c05884f11cba13bc3b38103096e072c191855d03aa06240e883d71e5256fc4af44ef828613c40e5810303121f9c2cc87c30ace12c4a4192671a5613bc1509773010e013c17681d52b7d39763b380ab016216543ed866f100d13c608184f1096e19bc73244f182861f9c2cc856b096213c4611846e8b2b040c0a187db0ce63974b589483039616540e981d52eb9397640185988163050c3b381cd01fe02c425b8e5d1ccb03142ae4e5d8bea02c60a181cd0fce16643e1856b096213c43f2846e815702aca6a876d016245c2729c04d2b1502c605591791f5a040c05880ab028615ec3b38e5d2ec2135cc4e9137037e21a4326975d03b207747328e8101c603a47294e819d0256b479b4e81837e3a0473a8e530122572a732ce652b5a3bca89bcfad0ece02c4a704fad8ece02c420b8fac841b05bc09b9297041902c60588213028653543b680ab1f42193c1b0857b214244dc93d40b1842602c293dc16f24f5000e0b984a7026e5054452800329a13f3e07680e91d1902c620b814301620732776c76d06463b6c4898bcc9cbb1f6c4064e4b9ce23a4447dc4a1144522ce07c9482815715ec055836129aa0a4c71045e5823a058a058c1430fb653f41c287c30fce167c2fb824d18465fc2055d4db29aa1db419181430ece17947e780ab01d202c4a708fc911663b02058c143037e39aa055c14329aa1db47e187db10123f3c08194cd036606fc20d85e529aa0a4c0a187db0ece21a440685f9153a206cbb084d7303a5a7c32681d903ba6b2c02a88fb02d602c42b580ab024902c626b87db028634941b087c506a635b404480b1079523f63e4882491f73bb4ad68e5c816323ec47e939b271e03240588e4aa99b3f3c2f294db29aa0a4c3b681430fb60d843b394fd16460d34a708fc91166072c73494cd1ec205ac1e588fd271e3bd6057808b03a23bd2459c14329c253f43e187db0b3e0d341c28b2306c253b47b599df10d253347b081112e4622cc1cb84392c863e52a70d4fd0f861f6c0a1933b0b3e040cb58855d0396074cc0d969f10d220227e7d4db02863e02003c03b079623f4480891d000e4cd27d6d4fd0f8653822f2d4db29aa1db40a183610af6193c2f28fad1efe3f3c3398fc08bcb0a4c25385e49f5b3eb433786711f913eb67be866d1f0922ce7b588b31f5953b60d896b11ef9536e1b094d501da05d410281750526536aa71c84d015153860a187db039a5ac42cf54d5a9aa45da69fc2fd1a7d536ea9888c2a9ab0a441b0857b1c42531aa67c0ff0ab9533640685fb0bd2058a055c0530f860e2c1129643015634d2919c1430fb6)))) (q (q (ReplayFast.packedGroup 6 0x50c3ed88a3315a11bc03893249147091c0a1841703961f6c16481d3264a2b7c03895ed08dd0eae2fa80030756456c4518ec1031602dc6118417028604047948e51039607440ea851a9ca3105c0a180c505ae3ae2451c417028609341eb838487573b040c580b71846105ccef800302861f6c1b0857b0ece21a440183ab0bf25574a7e83850396073c3e1824d0b3e3bc4c5685a108de645c01293d9010e442407a88a31ca13bc6080833f1a920b243b180531db75c3cc874ec1816e308c20b8143039a3b04277c0bb018a105c0a187e70b3215ac2b6929708de01c42774ec1882e050c0e680c1018a02dc611800307563d0c75c82d71db53ae63ed9267070a1f0c0c68ea98b3e4cec75443ab8182031420b81430fb6200c2fc85fb29fa0e143e1824d07553aa6bf780869ce75a7c43443c7872e0f1a729ce5323de126c8ea4e53894a125c8f148a39f363d7401a8ef5114a39cc45184d70b423aa489c81711ca53aa62948a23202539ce7968f311d823bfa731c10306c21d9c0c5866f096e157404384d700a6398cad68ef11e663bfc79288031e29398e7318eb91ce63aa440192031d5d3d7606f80eb1e593d36252829514452cde14a803c914700d402397b91116228c77a8f5d1f323e747cb816b166d3d1e75a95ad1e5d3d0e8ad829f054a0e1278ad2031e553bd6ae4813702e2402244fd115113d3ade3ed83d7101939467318e511d6e3acc73980e51d8102c6a7094fd0cde02c2779cef301ce03bc7594ef39d1603ac84c4eed9a86492a1fec3fd1e1a037c7454e579cae3bb407580e51c9d3bb674a80df1e29395e07380ef01c2395a775cd350b3e049ca424c1b81c2306a729d1551ca6453276dc00322b53b5684c909d1fc23b062528a229cd35d847949aca9cbb15ec93d4dcb806e3c3c78a8efb1e3605c4024812f052a1294a784d4d82ea05a47af4c31a2ae19548a94bcd8b6a5d7a52fc04f01e6021a455d58f28da3cb23f2c6370ced1dde14f82a5071508360a1820d29f90ff607380e11ca102de00181430af61d9c20b88ab039a072c0e78777100a12ec3ff85fb2a460e14a7e82a30f861bbc05b8459010e037407a8f9f202a3ae4a55808b1e6502de20b806b07fa02dc19f4777882e050c45581cd0fb61f9c2cc87770f8612d4235936929fa51fc3f288011a9a040405b95f29157105c0a187db018a03043bb8805097617eca91838529fa0a8c3e180870b3e0094b27477782861f9c2cc87c30ad65cbc93347758eca0c8210bc215042e021a04ec7770de21dd2032dac50eb6027401940038ece0c8c0018065055220143f2c41702861f9c2cc87c30ad615b425a92670fca5cbc37780c512be1d0c38b98d31b25223e3a499b917e268d2365cc310ab9027604e80a903891026385871d09f504d648287c92b2d01962bd8361028601948bc81351fa90ff60a187db004a634c38b895f33650eae0438025336504d61488e20816f1d7cc6940658006200420b806481631f0c3f340ab82de3eb2052c2c3014a0c6a050c2910d95019600194fd0f861ffc3f340038646050c1b0857b0162223c0018bcd00ca02843b68fc9021a04d4452888d1dd902861b08eeb1fb203a40868135114a2234b8a40658162223c1918003179a02ac05b818902860d842bd81bf01f601943b682931f92461c01b810d026a229446980a1207e059c1d583fd05423ca48ea8e5301c610247a681dd23450ff68c38fc90fb6499c45591028757000c090c7db100d02861b0857b00ca1db40a1800301623f244478323179a043409a88a511a602dc0df918701f602ac02883ab01420a840ec8b8324660ff48d191d502420f7c89586c11b9502868c38fc924ce028488143ab82861f9c2cc856d0ace076c1d581d72ee6146a455c7c32e3e4cec695912a81430d44b8f92a7225501968fd8003814222ac05b80ab111e02c40a183610af6072c1be8e5d14be200c149876d000639a476084a70d9e3b5403290fc9d835724452816700924bc476b4e6980920a4c1918ec11ed639a47e08035094e05b4900400385263d8473c80e9000502860558803028602dc3b380ab1db603ec0df88ab05261db44478189016215ec3f385990f86499c15084a91dea3bcc01b81672b9222947a191cd1ca6038c0508f469e87042c14984a71446038ca0495b91e8616ac0ef91d09de706fc07d81430fce1f0c93382a133be06242cc84a90ace15ec7b58fc11de63ee47b385ad02863ee443483d1322e498463086b11f293d9e327866b1f9a3f1277ac76d016240ea050c04f0142091c69a4ee1988e67a462048ab91563bd405b80ab111e050c1b0857b03960df472e8a5f100603c47e99043114a22347ed8ee114460a2c82989131d4d3b8625185291dc24bbc8334e5d90061f9a52fc1891cb922ae0558803015602dc77a94c71db603ec0df80f10312050c1b0857b0fce166482187c30ad615b444f926711560a84254904720660a1452f8f672259297eb928a5f0722449481cd2a30d764982819c10b0092288cbb58feb892e4762254c0550952021a7e6c1112dd13bd644780b102860d842bd90631f8e043409a88a5111a3bd44898ed89deb0d8405881431f8e223c83180b7015606fc8c28edb207a059c77a80e308123d2c0ee91a09deb02c405580b71db640f40df80fb0312200c0a18fc70af61f9c2cc91e70ad6) (q (ReplayFast.packedGroup 6 0x2c60b580b107823dbc83e907b0216286426b95e887830f047c18f711ef61a5c1cb86b117f10f060b5836b2b922294453892112060f1c84890890d2e293a058cf79217a41e484390b706d60e5c3588b7a80bb5dccb5890bf1fd23df485090cb20fa422c24d95c914460dac1cb95d5114d0166026804b2001008e02580471df9001e42c85fb100617e42f485f50ffe1f6440d80030af601642c58591130e017400380f70b2a02dc1408023016210ba11ecc9f193902c6077857b02ea0f045a58049047a01245a580ef2392448c252938c804716541409807000606d40e08023203603bc05880ef22d6439c25280392eed008e011902f1ff6408c823813786ce5ef2011c595050203dc0778023016300ec24e9776804701240ba80b701de45fc09b803906ce02c2003c05d0006206c4c38007004610d621a90eb051e45da21ac28d052a4412011c57b004610be80d80ef02d245a424e803d1d7d008e5a580ef0af605d401183c1a05e127401e8e7a80470124011823d893a05d4a864023809205d429284f701de36dc43f9ab1111614ac76797b91e81001e02e80031036261c09e8767036a03f416c80b7000e0a0470092bf010e1f141668763085e008c56f843506bd001e00390eb203600e4077804902d245a424e9336800f03f405b80071ff605d40778049026e5ed446296151e4104de86c824b209d001e00182d901fa15ec09b800706ce408a003c17501de40bc24e8b8d0a56001a09bc03902ea02dc0778049026e0d9c8bf97b51162416c88c8111072e346209bc04902ea02c6b8c80ef140a14c499a405d8006206c4c3887d01ee2cdc05b805d214602c4292927d300e15ec09b8e8720f203ac01e41378a4a13dc93e889301d614cc2978e9b1d221a5c64e40758a6614bc5cd405d8382428c7f6816b00ba04dc83f405d8a4a49f402e80751fde3f747ef8fe50072086c1e08697119e08f203ac049113e41e483897b500e9227e292927d2bae24041e3908c90fb000c40d898710fa428c44f8a01851a0a548404987ae260a7cca7979a913f15ec85180b10a4a395c93e88939d2e00f485d487d836a647a09bc367215502de0298299010d02c60b58fec80b321642fd88030bf217a42fa87ff00b21654140829f053202dc05881371a9a3d947c7804901de0efe01c9336826f127425284971f6e5dcc7df40b18a4a15ec7ad8f751f063dbc7b88987009205ac01c8397043604dc75280b12e6e5dcc7bd41379ede00e47ba82d9038e0efc02e887c816f165414c829f0502000c2bd8dcf016e03bc09b88930a6212742528497113e43dcbb990fa913f0dacba3901c912703bc500413781de00dc2ca8299050203dc09b88a5140a14c45118e630096401205bc57b130e224c05b889f01d6288c7f1836b1fb9227eab88e86816f373c01b8137114e2284481889f01d602da44fce711d1a0f1c74448939b9e0b6444f8892930f149493e84a5092e5dcc861489f96060da41b59076912700dc2bd81371142017405bca231b1a0f047ef405d800614cc5c640598bf6200c2fc85f50ffe016402e80b7039a0b547c08d4d113e261c7c780391dee011c43f88c31116224a4c3c9871f4a0a3c7c44987851a0a547c8489f8a52129477c95ad1cdd224e103852b2f7239aa05bc0030ece0b5c16c8a0705020a6405b8fa31f1e0d9c7d443bf930e3dd41b38f6e816f3bc405b8d4d00ba3e8c7c78f652bae5c6205bc05d1eb63dd47c18f6f1ee23c2c0b584a50b0e01d648083c680bb03940778eee80b314942fd88030bf21ffc2bd87671b9e017403a81cd1cae02dc16a80590a6212941df836b1d86224c79c43bf9d4e224c7914059940201641df889f203a0a3c7fa489fab92229444f8f390b0e3c7a44fc89f1d7d0efe1468295077e56ec7fe4a01944628041b5901a9757011c9d74a0194463fea05bc5251cae3fb48698f4d214501d62bd82d705b202dc50382811402129403a90ed06d243c2503c0fd257e021c166876308722b7a500ca2320360da41b58ff6816f0394bb780ef06d23c4202ec8031b9e149442c85fb0bf217a42fa87ff0af604dc452888d00ba073472b80b71cba14ac2988a0705aa02d4751828d1d7d02de2928e570af6373c09b88a5111a372c5008eb9175614acbdc80b69757000c5c64a018a521294bdc8e9a80bb15ec6e78137114a00dc00180fd00ba3bd4502852b0a62281c1408087018a2802503c037266a288c0238f06940b0c8c5038a05176e2eac043872705020a6499a8ac7312612945da87470fde2fda77acdcf000615ec59b8eb91de314c45c64b37850213bc59b405d8af60174710976e9d8321a43b0948300fa12c4739864d2eb65dccb0c4eb99446398c0238efa9cc700dcb804e51891a60826e7c17102de059c7f14b37a10a498a106cf9922aa451c89c820d20212bae0b49374914705d409b88a5111a228c057808b1e963cfc782829515d5228e76c8ecd041a39e22cac04f27a113c606e8e57009e021a277c053010d0eae29595ac841b0a5447d40b79d360a5474640b19efa49f47ba8f5b1cbe3e0c7bc816b166d000e05b84170fb6050c00187671d82083427880b103964c0c2ca88070312040c3b384b71e520cac6e78d2b1cc607540e995bf30320cfa106cec10ece02dc61181430756166427787e70ad6105c3e1820d24ce53f40c48247082e) (ReplayFast.packedGroup 6 0xefeb4d910885bb1274252914a841b03bc8a4803b2eee404a09bc0030af61d9cc038241026e4564106889321c10836120817522921a5c16e820d09ae533c34a913e85bb03745c783671cca44fa120c28d052a439209bd15901de05d425281370076090434b820d0a560b3658393ac84835ddc7f9420d8d2e09040248a0906ce402a09bc175201a437c02483be80b71d9c02d842f1126428202dc0030ece426c058889310365cb47f490cb215241343e28111026e08a4bcd829700b6422a09bd0cb217241f4c03813681631db4869405d800e17ec40185f90bea1ffc3b382dd00ba0f1c058820d11263e82106c767041a03b4148876711261b4c7e3420d91263e62058c57b0ece02c410680ed059a1d9c44942cda2ce40648b984a10526288a106c893227102c63b3820d0ece224c2bd814b01da0a4405882df1ff2440447d90f4841b224c2bd9011041a22ac1668a5f21c256ec14b839722150f1e40190a300ba0b7400388030bf217d43ff8767078e224c7be43c78ece0f1c944857b0ece1174275889381fe399222ed2890af61d9c06e80e3029638841b4845d05be3994854445d9b9e15ec3b382b320f23f74784855d0216142c26b95e920f50f1e84c925f1cc9017616e8007100617d43ff87d9000615ec02e842f08ba03bc6e7913b0eda40748b5804902161274440828b07834424b4d90ec80eb08a4bcd405d80ea0f1c2bd83c105be017203ac52500ea017216ec007100617d43ff87672d620b748b8913b0a671db48bb445d9f2e1db47d2442fa12a1db485242dd8ece5ac42bd82dd085e0b7c7e180b181620a447108369230502c68aa913f052a02c2217c7672d6215ec03a82df07820f1e7e9876d1f350f061e0918d06d238841489158878303bc3b684a5052a288c058900a80eb000c2bd928905be03141e080751ee50f06078876d1b6e363203ad0971daa0da403a42dd8ece5ac402e90ff059b3f0c146857b113d0ace9448f7d113e41f2058c3691c4101762bd805d01de02c4882876d094a0a547c38a231fe502c62bd80b10af63f4c0a5c28d113d02c6077876d094a404c1468a231f350176944805d20e61db4840405d8af6426c3b6889f1f05001e40185f90bea1ffc3ec80030ece001c02e814b01620b341598591085e45c2159c2cd0fb21ffc2fc814b100617d42bd82b3085e40647d0917322ce43a45798ebc85671f642fc814b0bd217d440d857b089e02e40e691cf05960b6c1e082b322da40647d0917321d23af424d828f2c010b363ec87ff0bf217ec0a588030bd217d440d80fd016e117429981b5078e45cc889916721d2647c6f282cd05ba600c4668513124a5da48b6453385b203f405b87d90b3e071c3e1809b140e01bc299445db1261644b58977305b23e848ae917322da444c874836d0d622e420a5c81b05ae11744c3858b0295117616b859102970b540e640b180ba001c40185f90bea1ffc3ec87670162162c2c88893085e2d2cc0390ff027a206c001814b05325b4c3e2845d23d61b368c1869586ce2e3c34b91be88bb0a641168d1d00a6206c16582db1a861c8a0a5c1750006624c0a5845d0d2a40f20a5c1b72076624c0ba86cd20c63b6489481112e2e0e5c9bd814a8d9b240c0738049051a05d499b86cd0d9e31fa481c1751d9a3a0c756980302220e5cb0188cc91271ffc0588591300e017400385fb0bf217d407e81b5038202dc1e388931ff2414488090db114f044402d48938006224c815903d026e4082451c367171d224e07e80b7312605d422e8695851a461489483670d2911768c1836717221b1c5c7424180721a5c250845c816301740ba80070bf617e42f485f50ffe1f642bd87670162224c2cf8f8b0ad610bc1208ff91f1a3a8487a91010092042c07384a1052a2202278c1a3006509062bd903b02ea090414c859509e23f0c1b588a2848304948f582411d4a3e547dc839733fd0906146836b2fea2294469824119821a5c890489f86d63882449c7d91a4a206c05881c5039a200c2fc85f50ffe000c3b395d107ea473c16582db0566567440d977508de224c391803105323472449c81b2eea11bc39193bb109a0ee2058c5fb0bf21f643b380fd016e0b640e3809b140e01bc058859f0f8614ce69a82b9046102c63ff87d9239e17e4692881b018a5dd416682dd2be9017600180b10ece001c02e853290fb290c9cd95928d2b0e5cd2645338b2217e42fa8767218e10be0828a190e861b2a058c7670006001c02e81cd038a0b542bd85f5085e1ffc50080b0885f200c74690a11fc63dd450c95c909ae1d84452888d2f723c3c0f4850f10ad02c63ec8d2510b217ec40185f90bd217d43ff857b085e167cc0387c30ad602c40298299016e346c06e8f7d09d749f45118fe88163624c1db8125016110be0c784050bf217a42fa881b0af61d9cae8834107ea473c16582db05663df4865907d1d2a0f047f49917047d0f062d084432c210ace40d944109d657d211fc36b2b9208fc45287250d2a1b1c4698bc1181a0acc92a405d8bf6200c2fc85f50ffe206c07e82d7166e02dcc49805d036a07041e38fe920fa0f0485043c7818a28621e0d08b209a42a41cb811106ce5d4a02ec5f90bf603f405b87ff10062cdc2f485f50fb215ec02e859f300e1f0c1db9447214602c60588fef1eb63f747f28fdf1fce1a5c1b586b11775))) (q (ReplayFast.packedGroup 6 0x2e12217c49714290f2e3d98d2487931edc57b43c7812228b21e0c1271a610d9e34693f2862710dc0ff40b18162426a011c04900450b86116803285bb1d8428f82778a361334248424181de081c46188c510fe2b1c50a40598092016211dc0550a3504de0b78d4c80bb05a49cb820480b7206c1f787c480170e5497d400780b601744f680030fb21ffc401800700ba04dc01e87670af6016c120800b05b900f6149828b05220f02005c8590bf6200c2fc85e90bea1ffc3ec8767007a018c005849d094212548f5976100fa03e411d8ec308ba3ce211dc0030af608ec22e8f5484773b4c72d820500ea22fc4618ea7273623fc0a59591079638347428367036e3b1a03ad79b00620894092400b80c6002c73b90310eda126c81590290a161174780400b80c61d9c03a976101f2002c75d845d1e69002e031800b08ba3d02005c0631da239543678205117e23049cd831f119e03240668391072e002c1798eab0476590c74f4075878e01d405c8063103615ec6db91c1093646d421782e10b1604f43e2845d1e7e13ac03e83c907220e5c1ca9121232208b4189827689d701d402a808709d60f261e488ff11864a4a275d1c100060e441cb9121052e08b4c0390f506be1044366445d81164a4cb5d88c0885f572445088c1325101d6768876d1d9900f6001876700ea00ec217803d2ec203e4d53845d2036000c2758a5114e22a3453089fb26ce29a2275c17505663c1a22ece751c9a05d40239336807b117401e901d0eda406201ec57b02ea00f481d445d9cf21db473e442f80765dda03ac81b0ece01d42179017206205d43b6902b2ec203e47808047056510be01a9776878f459c3b6916a85c33ecc3b68fb680eb02e42bd87671d7639dc768816b0092288c3b68e671d9a162cbb087c500fa4cdc03a8b4a85bb1d9c2bd805b00ba04dc12087ff05ba0b8425090d285c31ffc401805b00ba04dc3b3857b0482001c94482dd0fb2206c1708fed25120f1c0b590a2878f15ec0248767007a431cbb080f905663c5a170c00305ba00ec2bd876719ee3a3474d8e710eda392c024816b1d2a397c43f93352ec2162c44b890100fa03e43e28e4f2b2239fc0db8e8f25420f2c1cb83671d123a1c116979a85bb1d9c74890bd0eda42e4bb080f91c1e3c4a159c08b006a4ec2120c0dd01da03c407180e91c9e3a447388e952ec2135c287850b1d322f34749413780ba016c4f68007100644ec3b385f50bf2001c02d813700ba200c3ff87d90006019484d8241229212848ac4241a0260124120803b049705d499b4241809205d47588035266d08fe11f914b092a454211fc4a10936451209bc0dd0aba3bca032c3bf0481017602d800710b217ec40185f90bd217d43ff87d91036000c2bd8767089e164405c81cd038a57441fa8123049601740328fcf0a6604dc159823f239d0ace2bd846f0b425dd40188ec11d7a40648b98fa122da00d40b495c9052623aa09bcf751d1a42847f194ab2906022c07c8f0e80cb000c0e681c507ea08fc0e281cd07ea21640018065052215ec3b391cf08de5dd401893bb07223b0415980ed016b05d499940658522113c05c881b000615ec078876d026e118c8e7873d04925de40328391199202d209bc76d01e20a4423785a12776645c1c880b5816a36dc03992b1009a012481b40b59b1a125c861405d8ece000c3ff85f5100617ec003805b0b22071440d844f017257440e683f50fb2048c125857b00ba02d409b8eaf1f2e402489c94ab2906022c07c8f2a8497113c05c881b28ae117c3a1824b04525de41d493f90772538c019424b8e86278c17582b92bfe0d7c019806f009e01ac9e3884f1cd104de02e87d90ffe17d42fc800700b616440e2881b089e02e4ae881cd07ea000c1a08123080a17a409b823fb03a5de209bc18f10b2000c2bd8767239e11bc2d097750062645c76082411f3245548088eb3047e438205ac0dd29063bca02ec7670fb21ffc2fa8803000e016c2c881c51036113c05c95d1039a000c02e81230a4a44ec05a94572bfe1d0ca5e82eb04524fe46a040b581de206c22780b92ba20fd43ec8123100617e42fa87ff02ea36dc05a82292ef20b841c88137118623fc1e482812212235468e805308c602a4019413781de081205ac241239e11bc2d093bb322e0e4403992a1009a0124807405d8af63a2c9448f731fc25724452888d00ba426409b948309ae02d4b4f81e907f904de06e80f92956022c786405d8a4a03ac76a405b800e200c2fc85f50ffe1f643b3805d0b1616440da81c100b604dc89d8533112603b48b3901922e600ec024816905265eba09bc7d90ffe17d42fc8803000e01742c58591036a070402d881b00061d9c09b82dd078e031407694cf085e00ec22e970509421f1481e90630452092cbcd829722511176076829102ea34a41d497772006012c99b442f817240ac82f87c5049608a489082972f350f1e0768291300e0314a6791eb078e43d434a917c878f00ec25083c70d2a5ddc7fc43c7aeee408216ec0c50eda03b41488db7239200ecbbb9046841b1a3c3e241378fb21ffc2fa85f91006001c02e858b0b2206d40e0805b00061d9c09b83bf041a0b74449915485bb206c16e803b09420f1c06294cf2eee40421e3c7d9001e1f14114979b052e0314a67901120aa229c88542dd9126451a106c2dd0419) (q (ReplayFast.packedGroup 6 0x35363eb873b2b864a44afe8808817f02fc1e08d4c8ee31dc48834d4d8e860b4c3914d41900a2d2a692c7b30f821efc6b14d1d81da3a0268cc74305d933de06281c499831d0c15c82ea8023038c0084c9f87320e5c8b24c31a04e401c1c9901e97f356b4773435f875a0d7c117831a97ef03f436f4bcd82d23b9c22e8f569777061cc478475297e00bc932837902892ede3ed837f10112d2e5a591ec976b1f545cdc41b24ed2d2e8ad876d23f52cde25b855c91ff43fc47f8fc2963703dc36f49ff9aba382c40493bf076d027e04f9a1a93f31b8c04342ff93fe27e417f914292430f2c4904b078f860eda221c4f72bfe13142598aff08861462581c3790f8910be2178c3095bf40ec8b891271e92261e0b58aea927b49849ec838a8eb7012481a46638e121c6427a444d9a82521422642ff85fe443204fc663018a027a1e0c7c10f7e0f02299c2b913990c266de928282f704540bd4127960e517a04fc663024e001c40d876710be493c9d49761109e0c24326975d109a061c79487f70a32146c3868719013e1334b7d9277252253240194309800e217c3b3924f2ec24ea43fb87ff0cc6049c40d80bb0a661a2ca4f875b322e624ca03893d0c9a57e4184848d038e048c94b80752bba07a428f4533800e217c3b3924f2ec219344c3969f03d214ca4c3c64d000e217c0938987038d24f6c8a8b072b69213e038806d0c01198e42f8767024e198c003924f2752213c42b8adf030e3ca430084b712792bae1cb801095bf001c3318127039a1d9c92793a9109e215c0e981ca86130c2419f493d8a3668acb7d8a08909f1d8c19f8a068cc7198c581430d83aa072a093c93d0d1a1a2c38c9995109e049c3369a2a824f1d9c49e8007249e1ffc1868126909f1d9c003893d0ffe049c331924f061b0c340629760861b0b64b75412790be24f4388812710ae1a2c3469995000e1c643b3924f2752105c6b3833f061a492a093c93d000e6bd43df86890f66206c3b38663249e4ea44018127082e06f49528d67041a003cb69833f05e6356c6e18dab1c722bac6c54127824e079c0ed81c4824f001c33188032752493c427893d35ea1c443df871b0d121ecc40d87672da6105c6b3820d15be0cfc179800f1006049c0d988ab1b8636ac9ba8e38824f1c6c38883210f7e1f0409380d91a61233602488cc9207090448193ac960f12ccc31493d90be2c1c0dc893c95e712cc22397b6927b1934c87864d1036001c583924f0ffe1d9c49e87430ec25d7426281e9140a6b2c8e796970d290fa64fd83e8927b1d9c00393a9249e0cfc32687f710362c1c09187ff2ec21d84bae893d03d234a428f969515e517960c085e495e728042258af2960f1d8440d8b0703025eb4b0e969e960f547c427990f2a3e1d9c003924f160e0b4c40d82e50e462d2c0df8b370ffe4ea4401884f05ca0b4c16f82d9103610dc0fc8513322e0704058843524a609f44558059173610be0768b1b085e240c8f54b9b9f36438c82b913b0a4244325a5c4ed2ec12cde00387ff160e0b7c8e780c532292c6e0399336960f001c3fb8b031036105c93b81c5130f493c4c394068d2b1a5427b406585b6500201ec065007a4374147913c96071d9c42788591ce52bde76b831d1e912bcea22820c816302c4863493d8966645423691cf088a2812359cc0d182224f460543e995e626244d08af707d24d444e4882b17c232243598c8295ef303460586b317912bce90b887307d220ac6084ac7853e1652534c7612c3268aa4ffc9ff13f12986b5f9412949f546c3f98c60948705d494f4a158e121c6c1764163b242058a504c70d2a11281e38399628d9f34d436748ab826e22aa502c2cf29e52486ae884f691fb1d0c27d460d8fc61832367c7e30c1a00ca2c4c7e32c090b765e8852b17b1001e326800685a30b8c1684007924216243b38003000e08443ec85e90bf259ccc0e975d03ba0b743ff9893358a3e4c134990f2c861d842b498490d9e06fc06295dd2ec2147a367dac50d16001cbae81d303ba107cb399aa7286a60743b0990f042219c4101881b0ba6000c3b382e7080a06f4500851f0a4a5d844f187431dd61c8c1a082ad0d9e320c5f099a11822319463883e70fe6159459589088d9f1c9c47e86cf140a26f4c088b4691fb2e3c47e8b80940b1c9c3679825138e30246028c0710ea187c32f4a018e1a634216ec81b18520b74d6597608b13001c2fc85e90ffe1f6410886710316206c00180b7312659ccbae981d03ba30a416e9acb14310d9e2c4836708dd27ee39387251905279e60686c71815261e04280711c5a0774bae4921800e076c0ec975c889b00cc69a844c9207128424d91b4800f001c427969e87630ec4480c22d04fd23fe1b5917091f7071420cc2d9038d001e003975c8197311c2958c7a800f23ec2f487d9000e060420c961d0f7e032a47dc8590bd217d43ec800703021d9c22780b9083239ca367c7cd351d10be21786cf048100d601b803b006a399a106d79b11aa083244fc199049200ca369c89f0da523ae8e98495238123360268f0280170a4400548ab9b9e3d6c0b58f74914f0a0413e910880cb00f4032489f81da3bca369cef301e203a474a46cf81de195458d93368d9b00dc01c80351cc10eb611683ad06bd1a5625b86ca8a67146c25682dc89d708c46a14491969a311c5e88c0113ce) (ReplayFast.packedGroup 6 0xfbc72783ae85ff1d9c95287db08360c4c34a42b38bd2002c05a84b7030e36340de82ff0d2a18a402780d10a0a142c19586492bb6036c06b82b30ba207ec65b87b50f7627fc93b840d08751a5695285c10fb60de471f87c48c5302d400581bd0a1319240fc43e9ac2e0de493b42ff80161d9c05a82ff0fee06f418986490a1621a4739881b03de17443df83ab882e49da189c8691036647c0288115254a17046b08b0285ff17a440c8d8d1769002e2f4800a84f3192428d85c703f1002e18980d1009e0bfc13c80b50bde17c404381c503ba075c0058b4a86270bfc32482790b46146c2e383be80170a8c00542ff84f202d43b384b70c920c4cb4181c50316040c0438b3705fe075c06b850b0566174434a87b50f8635cc3878809277e0a8c1184313816a0bfc0ee81c485ff09e405a8767038a040c1c98b3685670bfc40486e926260fa213cc76704f2107473942798d6609e432487ff0ece02d42d181dd03b2146c02a84ad0a1221a441f884d15d618a41898e5b13e6147c3868f9305660a5cb8a8adf110e0eacc5445098fee539a1fac8ff0a110ace1758a010e2e147a13cc6490d661ffc3b387f7016a040c13c804f03ba075c06b850b1ce60f042e8881910660acc1fa42798d66062c08187671a9a19243ff82791cd26b2c4f68de52d2d1db6c3296970ae2174239fd4bf2f321742359c0b5038918a68f491570eda47da284cfc329ee40ea1d8c4b32f8508fe15c8d7283a307dc2e281fc816b06e42f483b101a2074405a81e903c61d9c2d18509166e43548bc9049235e1b4c11f4509816a0ec40f581e3009e110c28585d10f6a15c4404889f262627b222ec071010a38b21fac4b70aba1cfc36543e9ad2e17421d8c1b307610ca607180cd11360ca2189ceb520263e6c1898f2e877f3b9c7ea8f57062641221d8c1b9016a06dc1fe90d51eae3b9c6e5845c8727135c5fc43779e2e3e047f68e97062729744d742ff8f6a482c2e840b5816a07a4b4f827885672bcc6b982272ec509e63b387f71cc108fe1ca805c816b06cc05a41078a36381c9fb40b5836e08fc05a81ed0a3616fc24585f116921fdc0f6851b00aa12b43ff81b904f2041a01ec3bf007908fe05a93c1023b192428d40b58bd204740f283f30c921d9c3fb87ff016a01bc11f848b0b7e14241bb881b04f301bc0cc819b003600cc3e2822d04520aaa11fc4b700fa15742629acb07261c1c29140b58ffe55543fb811d03ca0fcc20f8649096e1d9c17f855d00d602d424585bf0a1214041bb831310b2206c0c784050332066c00d80330f8a08a41a091cf07d102d625b87670c9204741f981e505fe157406e806b299e1ffcaaa88ab083e02d40c785a3080a17443e18573297e09e441f84390626216453488a704fa1c3425e84eb157e2ecc1198ca50566399c72582050d6622fc11f82b12a0e0d2448d96ed121618a46298c7f15c6310a13cd5bf096e1d9c2ae80dd299e1ffc0f2886910662afc1d88433076e642413c43b1852203741f9843b05e60ec217fc5f1096e150c2628e691e52021c92585d100a62c1c21d411d8c9212dc3b3985303fe4f043fb816102ae17043ff9555023a1574a67807d01ba4f8413e87ff114e0bfc1d8c23f00e60ec47c08e971e2e428c86990c12b2605c4af28896876364a410281751f4508fe45f88c32736033479b8ef71eaa50dc7a240b58ece02d40f28649096e168c2f8823f07621574734806f03721924d65848b1a3a359a1d8c0ff21363ad48098f2f1f365e14918940a872712dc03e855d098a01bc2e8924b0f8610ec1db829704ce2bcc6b9809b0d9508fe3b380b50fee0794324823f00aa122c2df850906ef21a440c83f30332066c00d8ce11cb21f141afc35f087508fe3ff85d1037212dc1fe8377297e08fa1bbc4d71e8d02d632484b730a607fc9e087f702c2055c2e087ff2aaa04742ae807d27c2229c13e94cf07fa426c89d9143221a0e4c05a411d823a150c26280870a46492c38987110f8a0fd41d882ab06ee5de2732c743140213f269fc08b1a7d2afe80d8f371f4645dc8b78e6522e908fe7978f9b2026455c8a7823f157d110eae795ed0e16110a733c2910169399624d8abe9cc3539c4344e5f8fb22022671cf1d2b5a3a72670c41b10d1002e7ea917922b641248d7906d0016441a66dd33d19c113ae39084ea97f32fe47ab43ab8eda0eac7aa4cd5a3d23b8c26e91c6997332e466a8cdb19c53976346868b0e321c44d144aeb95d6418272dced70eda3b9272acf6d2e2a39aa127c24f0b11393e3b295bf1dda08b418d43af83fa07e41d7843a9c9b05d40b4901a9c970ff47a98ee322ea43440ba845c84ff590c13f8351070d2bae82b876d20d518660b78fa28567008c5758f1721a60acc86044d589aa18625cfcb9d0d8e2e7a710cc410d8e310a706c4d12f950ace24d82b29bcb093c8e742e180aa56f424682e09a9b040cbb04bb7ac561dca017cbb71a9a617c0178470979b0ff45e690d48d5709243554d1d8e76227c2639a84913f06640cd889f198200ca093c1272d310ff668e83fc95d73a347278e7115d63a225e6cbcd2091373e0b781691ed1372e0b781751f4d0dee1bd82a311a936deb7c8df48d9f0f2c3f181230b1209243674d8db5ea27b26b3d86513d9240ec1b857891d701f41ed424184824eb448188ea9ac7429c7f883972125)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c648832d244631ca196c4052a96270c4a287cb0ac615fc22793d5190a345ccf98c4885b752d44b942998db634a2114c2290bd2002c20e9223080a32346478c5518de67144ad8c44845317a411487f70ffe21a467088030756105491185e9001631540058c8f18f2002c6378621181e2e4c3e9993f17be058432491f7208a3f4498691748453104491194810bd2002c64684c518aa002c637800b0c92323c114841f04f2674406d85c70ee108a663c8621045109e6607842516b508a6a3389cf2479078e17e832c826f5134aa541278e56267a08dd2191eed01762d190d535ae01742e29048823334544e140238c42008c08c89730f421e74a5a4119937e008e31086588017008ca72800b00460b5408c87190e1202e422784f5024e1a2434587670bde4f8c08d88031bd238e470f9ae109da191cd15830b05b2171c6e18d0b1b02356c26e839717cd049e3b3886902371ecc2f785f1005e13b208cc00b020a12dc01187670172113c38482d90d95016eb9a8c7c804710740114059906613ea01ad7b9112a564a017c04f1635008e32486e900161d9c01180f701b60cfc16a828105320a9415382d9005e06dc0d981e903c61b344558e731c7e0dacd6b941f147a016472993ac805f17a401787671ce6002c01180db082e03dcaf1956b009e192436f87b10f6a507c2e881d7254a23ea017c00b0ece008c06d80f7067e0a9414c864903de07742f4841705960b6c47d985f0232046c1db85d12796144a011c6490dd204742e380230c8a06cc10040238dd20474245805500b606e40db81b30336066401985e90dd2395c08e848f0b7e171c32487670b46110cbcc803506ee0efc3fb886910061ffc426926b103604dc017822d045e08a4011812707ea10d43148435106208f42528b9f0caa4914736405b8dd209e40df85e900161ba413c8101037a192408e80551c5a0a7c36685c7095a062c05b80230502269c2df87670b46110cbcc83f5077e1fdc434884d00b620fc40d990d303a00bc248852b0a5214bc41a862719a920d64b6896f115e21fc4468e55135e05c480d4833898e627a3b6c72710f11ba620e86e8860f0c1c18787228eb717c415946e98ece002c3b6979110d21d6c324877101b655ac3744771b01e08023b6c767001612dcafb84d70eda1dc4040956b2dfa0b64a9f8d112b5a34b23b6c767001612dcafb84c50eda21a2418cf552b5a3b923b8c75b0ece002c25b95f709ae1dc40ee81bf17f11dc63b3800b096e57dc32484d70dd207e40dc8bf88dd3041425b804f0dd11d6e20e800b0ece12dcafb82cb018a0b6c3ad979110d20604028810509ae1dc4bb18bf88ee31ec436f475b8b8e17143b3800b096e57dc262875b0edb206caed884d00c91d6e0b099d1082210ea374c50b32661b7a369d26d1bba38aa359c0f9166d1a5620b83a886d73e148538ff12106358c1b595788c8b4f0428d46298a524cda306c7c11a4516463a48d2084ff541413f41358e5604d2284c75714c914163ac8a9889db2984703447f8ad61832217c16f1ec50ff63ab99d887d319b450c43938dd237921c4c04f22c10de63228cee8627133465b42ff8e965452159c4b7071109063249a9c83a3020cd0141078f8635b2079c6491bad02fe3908dc8816b1fa4a5940b199e63852017c51b020e147c02a8dc48017002c4018805169600bc005837f0bd2617c08d92a501621924bdd40b1805e002c1bf85e9254a06f40db8508805f17a4058800b005e03d40df804f031a1d9c2f78803100a1ff404382a1169617bc0ef81d72fd2142c2e88af313d902c62f480b1001620145a5802f0ece03e459b80c50c92013c0e281e31a3a1db44f640b19006002a017c00b005e200c4028b4b0016200c2f781bf0ece0e4cbf4402f805e002c4018d40805f002c3b384b710061ff405894cf09da576c0dc864903a207e42e085c702ba0ebc01740b18016200c05a83fd235e3b9c7ea90d522b602c47ab40b5838a002c40181e5179902c60b78d3e8017002c0e0800b037e02c400580b5017e17bc2f88a5f21aa2d2c7ea91790626372c1518771040902fe17f80b58ece17bc449800a808f01340238f448163002c2f481c100160acc079804f017e0de40df80b50ece10142f785f10fee1ffc043828107d20b4c23f8e611bca02c4b75831316922a0caaa969f0a264bac0f7824087d3031400542b3856602fe3b3800b096e533c2768379037e02d41f4881b0ec25a7c217804f03de02fa217c761323e171c29143e98ece10744344379883a1d9c3258868862703b407791528567002c0df82fe822b024445d402f80a207bc18985230e221f12005c5e9001606f41bc8e3d005e02d41bc811521aa1b4c5a5800b09761a5472682b30e7e6b5c10388c1271e3b9c83694a12f250ace2de8e3f05650de600581bd00161ffc01783e9022a02c436996eb0ece10145a488690fee17bc325927717760e0c1bc92eb086a49ac2e085bf322e0906120841b809a1d6a120ce4d085e09021f4c3e9001620d440c8bb487d320c400587ff022a5bac1d5c81917350bfe05a8278805f0454005876709ee102425985912f9e0bfc01787fb07550bfe25985912f9e1ffc3fb927707060de46708af324d50ace3fd83e8822b002c05a8767096e0accbf48b3700d603e432481f9022a35842f482fe875f1c4c38e85228627) (q (ReplayFast.packedGroup 6 0x518425f896312ce524c5958b450e9a1d4464193931912626c5ae40579922081402b8c5710d24d6202bc5650fd652d44b98943040a315c2ea90cd0cb203bc02b85830b021f3c227935280af0d840949a3f00ad11ee30f8cda840b050c916818f00af55749c9805717c104de4cd800313a2273c5ca92f50e8603141a281c91656063c641861108d62b0a039c63f008f011c6028c07182659d4c9d87c91806302c039935d231e3004b22886880e7304c6038c052cea1f345c087c91816159431187eb296a24c4c9d8c03104601cc43493d52c8a113c60084bf09ce02b4a7c4073982608146034047826e462485586570ca605dc8c1918b231e141c28788692302011c56d8f3b0ece1e243c7849900e603848c6914105264f0a09bc13718e6319ccc9861f0aca11ec4348dfd190a1f24a299923189111ee8fa95450baa2f8c62c83490fe6388c58b8c84826f101c09b8c5b1716188c3f5847b10d237f463587c90e56534ca9789bd084a108c9048b5317ae4cfc322447b98b6188c8fc91f52a8a17545eb8c4d084648b40f691ae826f0814434813708f6191c6259a0d0fda1fa45ea8c610dba6392323da8132761f246fe8c5088f7191c0a1847b2aba1fb45ea46478fd611ee91687e70286063c2b6856b2aba54640cd926d083e3eecccf41378c42101c5c49a8132761f245c38b8f2c8a489466c8d0d25ae1d4421181371666500c5bb42058c4247e486a91f502ee195c8f685070a1e477c7ab849901c228b4102800d012222fc4628961124a11ec90e847c8c8b500c636463f8c5218fa02cc6eb00b118fe62e8c69252a159463e87eb18f6463cd40993b296a21a43e48c4f137a31d4ab09645187d18a63138c5d18d231f463d9a8132761f246278e2318e9189e63d8c09080e2e322efc737261111364f1844c8b8b02e422780c50bbd041e39a9989020d14a625d84b70f29142624b849d236d13863ab852284cb099418d43ab8a2257b21b5c0b90942125470c41379716591c5c84023957a2c2422b8aa6802f315464084571889002e01194e5001604dc2f785e900465f3c05c87190d121c2400b8abd1612115ccf88aa6802f008c05c85a30036005c3ff88031ae238e46f484a1052a04542e28528822b02e401d800f1ab601241b54017802e170c1d5400b826e1384011868b0b46002c2e285c3022a1ffc401850900a65cec6e18d5b1c2a38e45138de88a135b6c00780b90076006c6ad8e151c7237a46b88495052a0dae0b5811128c5045671e8022802f008c05c87b30be217bc2d1801b06d600bc3ad8d271c3e35c444e8e148017008c00b8137017200ec2f787190f7e17c400585a33576006c1d587ff1006142404382810a52003c2e88115016e25ac6e18dab1c7237a46ad804b02d61b5a08ac7110e121e5471a8d711bd218846ad850b02d6045469345298e2238140ae9a9b1a610eae01187bf357602e43d985f10bde0dac017875b17ee349c70f97871a150dae01181370e221c242f883ab0f2504de2088023026e1c6431d9386826f008c0058405026e005c4348649338a3912139d3512fa908ee027823a835b09cc019402380460dac0d68a730be217bc196436b801606b463c4339a3be58a489941ad882206b4270841d035a002c9118405026f17a409b8c54835b06b4d0f81ad004617c42f7840506720cd4294433986d606b219bc3370672021a29bd2c5247914a616a832d00f22a3c51b89e5223629ea196c33b067a021a114c42317bd06b620e88692446002c6378649035a18848fc41ad8016323a011c1ad2ce6008a0d6c02324e2008c2f4800b0c964cac62a92230046002c2028137a86a192c9958c0f191a31bc3e585632bb660743ff8bdf2a9655541a489c32a36321a011c2290046207c196856f0c7e06b49879acd1afe04da196c02304520cb42948415198a17a429b45c790564e74414453797a6313462b8c4f259a0e5c5a78c39084e3432294c023082a0cb40118cc504520e5c2948bd9187e31ec96687cb155a2d52294c22900460cb41cb8405198a4d2c96685290f96552c4de92090a6e30f45eb8aad16a514de31094eb267e310a294cbe118e2311c5ae842724b913eed55954a865b17a462c8023082a0cb463e44918eae61fc28c432d8452174c648832d18e5110e0ff83f303f10fd640987e9290e4cfa1d5c7ff268241d21cbd3d30ffe0dda02cc7350dca41d42ab80c300b10dde39a993c80bb122c1fe40238452687c1bb82290bd210142e9922300ba315c62699c3189e008c29283970ffe1d5c48f43978f321d5436e8c5118a61cac3e4874d350504dec5296170fee662a02ec40500ba31ec5398c090f96660caa58bd9137a48249a580a718ee0e5c5aa405d801610142e9805d0ffe04dc6388c0714d61f2caa59983137a2f5c904934b014e31b45a98397884a4c0209bc5630c4204dc3e5954b0046256c9a489c301de25142c1857f3252127429b41378eae4d2c644874d0fd24bb462385412a910176202805d18e2301c53587cb33062f5c9e98c3d0e5e282c0538b5280bb10142e98621072e52cc09b93490fda1494077820300b90e5e1cb83ab24ba4f4c62343ab883e4e4c0b09632872f18842b18c11151e204c2028b950e6e0d143e993fb19121a0c3f498510f5e1c044e7935125763ddc5f080a716b90dde114836bb43e31f42f48c590452) (ReplayFast.packedGroup 6 0x454baa85a32f3a3852697c0b900765b6c24f800f266a25649d98d2f31f919d633988070cea202a6bdc17902ee35ea6a7cd8702da353a6a8c04b009235425b0d6f505260a2c5b0973d1b5d34be2be8d2e850b0a2c1428d969c2301c4035855c9863091c1648e10885f468c32b91a8872b30c41ca842e9c9b34d42cd4e4b940e0b9c50492cb04a9007e014801f004e0af47084c9fa23e327c81347dfa8961f7a709c495093e384a722c4a509463faa3efc7df2916526271ad697324d1a8617386a105d928ce2e78de50b9601545b88a32808768144fa8a39095e010a715c5672ece3ca42e54e0d81ae3832217c399222d06a621781d303525a3c6ba442f8b9e01542174e198e1e4fa2703c499093e46ea702c5cd0b42165a5e6c5e917991866115990883c7457c8a08f3b1d8a0a440f1417182e205d430c4171a14605c47c0442f8b9637943e18d76815710bc0554a0382d6280a6fdd98d08750b9616982e50e4537ce0198d73347135d62e780551ae937963da85ca9bbb47947e1857d237d375e7e991f30afa47224c3d1431e7a458c81289872239372e05c8d471ae25bbc7144a03872a280a4dfc16102ae0f6a055c0ab137e05b47ad4dc993f21af26d3c5f10bde021a6d1c6db1765231e23088c693f31b844fc4d8d8f9a65c23a0d4e50e8113ae25185e289c3138428d84eb099a350c12496b69b0310c49ee474185761d045038a090e4520e63a188389aff12acbf445a58b4a639a42ac64d1ce621526b6d33f190d359ea5a93c49ac7188c9149a1884e7109413999c697772eec6484d4d990e09745ad4d3fb58a60743b0864d1036133c39182bd057227347288da6961b159430f8b0c9a472bbc5a94d21892e4db268ec42b264d289e25d8a26834b1cc40d24cef9aba5014a138086937718844cdc9bb28a2266a233c7d70dce119a234c6e708d234a2670c04f00aa138266dc4bb0c0132de36393628c2315943084ca58aca158c6254c218d061d3c4db4c198db652c25dac25d084e1d3434183430fd62ed44d588d111e616d41d04be78fe628aa5e6c7d9101906b6c7b95bd091a06b25ddcb5d084e2f825dac751084e0d0ca8d997297472d7c64a8be287eb1a0c1fa486590ca323a5cdc7db17352e7eab58da4890f1d7424386e10d7509b613686e30d792e6e380880a969305fcb074b1b92ae178a584c2572bc12c1e3f587ef19152c0e2118bd695e7205c1a287d324a12bae6118b8095bf1b146944ac38ebe09c43614abf8f961f345c34075854201d255ec5ab0b4e40d2201c77127aa1184019426f88560d546f993ef0805056e0ad826e954f07d4cc64a998f9a4fc227aca2d09e929a63f98349135926ce3ac8335308d046e212811b1365299690c884c94c34d444e48b1e94bb38fc71e953e932307f41c781f8845b08b44c8498781c6261a526c7111afa148a51ecc0918fa10945aa4a2d8e1a1c543c84a278f6a202250cc7c9350127fed6199bc93e722ec9b24449b32a332422449bf885e02ac7bf40138512004a201c7d92aae0d546c88402935f05040a183da92df0a841dc496d8f661f043df9388849f168412784a891d736ec9bf88eb0ab909f6514827c92d7319460284071711249614888e6914f12c4a5f41259a56049213bc277114e5ff213bc7570a3e5ff436e827692371b7447448ff87720ed49df98d491f71e3cab548c5954221a2461c1050f1a293245dc70f0e2e1e52455c78f10d114ce40e84cf0a66177a121c2430461184e0008d1f2d46349c3098d0a914f12bc28d46ab8e7a1aaa274c72b0f9213a244fc7cd068a495244ed4c320d922364468f4e912b47d482485ad23bd0fb607783ec9127151c2a69284877f47d482491df0b5a0efa446cf490cae3c5a444cc19184121fe7718edd0ca63a5a43ccedf10b32224a9e484d884a4d0a41ec7431412257c27e82bd0572521241ac76528d11fd63fa87c48c8f191c74b483389364732418c7db2c95208e2be94088c531f2c3e487cd17450916122838688f746948ce86572161099615f826480e71c3c18d404780e61ecc384883d008e208c23d88691bf628bc314447b808e01cc3d987bf0f821ee49c480b9089e1a24cf9805798ea313c22b8c3e808f01cc3d98709107a368c4118d8b1c52194c71a847b008e015c6084823a22201ca308c749248218423d8c62335f11ebe40b934e80e701cc3a08aa08f3b2e2ca308b848f276bec5264073b2be01ca3b8c24900f11d6e0cf98ea8eab0f944d6470187b2433a374c3d907ae155a32ac7b5100d1836374860d0ca619548f246e9a19a434432890c68daf41d440345578aae1544043464b851e1b5a323c6571dad191615c80328c1b47a432b91f08b0343548fa865323f114d63ec94fa8a1b2074994407380e6160443490d50c1a21a428685350c3a31746348c7d18f631e461f92d7342d18feab594768a6b4a548fc450da3ea05dc26b929523f24b6c286853523d9183686a91f502ee194c32b91f923da143c7ab80e1033a28b4048906c8b0301cc273c19d0e6e1834a3e43c781c20f1a23dc81f05761cdc30692af03da537209bc1772dc254f2039c073026e3042102d46112ce2d1209bc63f00e6015c99e847b19a5015e638942d18ca159464887eb00ae2e541028869191a47d43a485d52926315c25f8137188d08161a282053246311a102c5650fd6))) (q (ReplayFast.packedGroup 6 0x290c6f440178e121c443ca80b90d12005a02bca4314b229e422b8a50809b1a2c34680230016665405c803b1b163854000804d092a38f440187ff1bd238e414a824a802f5bac00b400b8bda002a011c0b9089e1ee434480d502665acc6bd80570296045c68f81f7022a27044b686632da2008c0da8d311cae02246c58e1f1a165b84bca41158f82020415183871a9d015e09996b30f821ee44b6805713820a8c0fb8387022a071c0fbc0d502665acc02b89c1078a02e4227870900fa12e436581c1029704ccb59805713820a8c05c8e291bd236ac6a3857d0295015e06a96d10f7225b402b413382665be40fb81b7061507de14681c90f7225b40fb81332df206141bf92a5028a5b5c0848d7d1a1238f44008a0f196a003c7148dab1c72356c70a858711625d52146c1f70266035438481c1154238f438d81c101fe5be4384853b05d107de6c5849d02665be406a80b900761a240008e3d10025b447148dab1c7205dc1478697059904ce6c58e3d05be0a346a580d503ee07346a5828d05be38f40008801017200ec22787bf0f721a24345868f0f66386cb6b8d7d1a12283c23982a1041a5cf416b83612d265bd4099447381aa352c14682df1c7a03fc38481f7154211cc29dc2a511561e3cc8e833e88e7035414682df1c7a352c6e681f7a9ca20040dc8389000207da1c4c0b9089e1efc3dc86890f660a841be820c83ef02e422787190e1213f4400838903ee041415288ab0f1e0cfcafb88eb05e6124c25598851a12143c6d58d0b1c72349c147887c871302e401d868b0d1e0d841e896931b3e4f94b6b8d511afa283c099c87b114202e47148d470266356a16fc1c707120b7c6c5438985b2071216fce3d1002071416f800128b602e422786891c52351c6b88dd51c72127c2be810d16c26b8456099dc851b5b4406a945b00af02e422786630d12015a097c10d0afa220206ac7c10a76035409796b313820204151828d1a9e06dc1c3428d825e5acc29d89c1054634cc06a871b0e120a3470d82ea851b04bcb59853b13820a74140864f001e5b5c6a88d7d141e0a32097c0d5025e06dcb7c830b836a37d2097c0d50a761c4438d8af710ce04bc08282a5067e0c2c0f2938507120c82185c12f0c9e14ec06a8d4b15ee218c333880110ce0a94082833f08e6073416a8719001e5b5c6be8d0906d63554517830b149928be05c803b27ca21ecbe288cf1b523704c018e2e88e70a943e08e1b03720b5cb6b9267145e35f41b58d5512d634e2097c12f039a105c0fbc71b0e125aac175412f95ee200429d86671a96035432780b90076113c3df87b90d121a2c34787b31c36003cb6b8d7d1a120dac6aa81f705420834b9e83612d26380443d97c5114235140978d5883ef03540dc8dcc827702e43448a9f156a115c56e40d58a761a3c3468d2f01aa5acc4e08d3300de0a8c6e681c103ee04ec01980d71ac107de3dc896d13820a8c08a40d58a76366c3dc896d1a5e03540e4837f254a5b5c6be880106d6342465a800f0c9e07dc1408e1c83ef14ec3dc896d1a5e03540e4837f030a58f483240d59b36200429d86671a5e5be432781c101aa11ccb6b8d7d06d636740fb813b1a61366e29d8d2f030a1ee4344868b0f66201c9c082a928fe37446cd896d03920dfcb1e4d9d809e07e26cdc7b3100e34ccb7c871b0e1207041744d2f8c9e372a57bc53b0d121c2434587b3100e4e0469993ff28fd283e70980b88a7702e422787190f821a2438487b315ee283c40596b310c6219c36296a12d5e14ec69796a309f2353c1c382331dc2387c26e8d0a9a9f045c3dc896d028934be5078af70172113c3df93cf2d661f0494196cb1a6e02e422786890cc65b9a29dc7b3141e202cb5988672d5e2bdc697853b039134be50796b32d96378c3dc896d0229283e24e864f0f721a2c3478a0f030a5be46a78d9b022e347c72b896d0cee19f40a2880107a25a4c6a993e52dee34ba6cdcaf70392353e57b8a0f093a193c345868f036a19dc33e880103ee0f4409d969301323804b7b8d4f1aa718cc0bd4d4f801e34be65a8e1c83ef1ee44b696f9030a1c6c38492a503ee51dc17441f78e361c246a783a703ee0c2c1744a0f941e2bdc0e64a0f893a193c345868f1b5e378c70d800f141e5cf4b498e011aa20a32507cde31c3636bc6a58af7093a193c69c8a0f00a6006a507ce1b1c0234bc02a8a0f0212354c6d48d451ab2366c6e04d5381724edc6a34d2f9c5234bc71c4d39801e02e42278df91a7236746a99ab5051e288a517c7c1145e10a403692689bc72bdc0e34daf900219f26c3ca3713fa101c547428d9a9602e401d9335275a25646c3828d27652bde6d781b71b5e2bdcb59961b0f7225b420b8115a54a045257bcde31b5e19f424e864f0f721a2c34788012df20dfc0db896d254a379c6a7830b30b60bcc57b8e291b16342ca088d709a9f32d400793e51aa2387265accb51a9d387605c803b275a362a6f3d6f92dfd378e0e08dae9af735ec6f38d869b5f12743278dae9bb3105cb65449d8172127424f8e1c9b5f002432781b91b95365e3dc805306164e146924d4bae3a5caa004c0b91c52387c6a380091a150fae3dc838f2dfa3492146c0b9089e378a142c0b9089e38c41f58e271bb2352c0b980f1050a398a08ac00f01721a2c3468e291ae236ac6f48d5b093e0a34aeb81111162) (q (ReplayFast.packedGroup 6 0x40524535800249da289c001143d13f60008d0689db00045a141d18002074226ec00125b502a600080a889a70004a9f44af800260a224ec0010b1911ce00097e488ab000459341238002048a21ac0010a250fae000976287d30004bbe43cb80025ec21e2c0012c190f060009610823f000408f438d8002585a1c4c0012ba10dfe000955686fb00044da436b80024a421b3c0010e450d8e00087c486431c9ccdc4319937a48244e2934d31da4c044d8841f16110c36d0b8c5a861724e429c42df8e1e1c5c3c842cd8eb2670214acb53084e2f5a146c02b0062134c4e642898e621e52143c737057600f2142c34d076d09ce3e687c9171d09b63e687c91739098e6438b5b2fb23202127d2973069092e2aa863e841b133c70689cc83ef1edc40541b597e24b4a021c043283106ce3128610832f101c44f41758ea209ca0b8c9ff0a35052e12797988277216c43241338f1a2e7a097c0df1c1d045e2b58534822b0584946401b8106006a00bc5ef002d03563af826c817312cc1b340b19bca416204cc7d106c502260bb8a6680af00e4325404d8a86278201ec81f255d008e3e788d68037021448840198932502200bcde516e1004e3e78262801f126c0094009820a12dc6da40018046006c01e800102865b92000c001007a06bc0048017003219bc028800f00aa013c05889151ae2349c44b9590807b1c6400480b9089e0064384806b00e2005c000866f00461b2c670801b0619008e00b8001003219bc00d800900a201c434481bb0796501c2d18df71ab6351ca7b836106da4fe46d5401b802e0024000800b003219bc026884e8033005c06a8008802f002402a8051000202e45078017037638a470a8d5b1046351a00bc7bf0f6602e4227859700121c6438484fd1bde0154028936b02750026000871b0012005c0818019031612dc043802300360a7c08b401b80020024384871b0112006401187ff0012006c00b80010cde1f0494180991b99008e004801b000200640c58017020612dc04387090e361ecc159880905460ba200dc0010032062c00b8103096e021c00487090e36269c011401980121c245508001002e040c05c844f0d121a2c01e805700325acc1e284b90f261b2cd8281bb03620f040ec8e728033015c01e80090e122a840008017020614ec00b8001003606240818929001202e4345868f1b9a5be4150973d03963e4cb49909f09265bd4b7b8e291ae2351c00c8173025d015e00b80010f66201ca37880a807b005c00087b30cd219d2011c2a105d1005e00480010172113c38d87c10e121a2c34780230316005c08084592e0a00f402b831905ae0a7c1c68f29001e5b6cba081331c3e37a46858d5b09ba57aa02bc0010046005c22c803d00121f041c380b9089e1a246fb8de91c7236acd7088a2802f015c0048023000200f471e87ff0172113c33187c11b9a02649418143002d026605c844f0f7e1ee434487b3041a285405d81bb036234c41e083cb02ba4ea201ec03d0045015e00080230cca17b472e402380121c243d9802310165acc02b81970f16578c04c991d1189026601196b30f66202c0048057032e12bc000866b2de1015e05c844f0cc61c243dc896d2d66000438d8057011306ec17640579bd202e43e086892506351cb6590ef2dcd008e00480010f7225b471e8801004638a46fb8e390036015c6db81ca80af02e43e0868905ae06ec57d8dab14ae351a011c8010172113c33187b912da005a004c0010012062c00580230cde12dc300804d837a0f2a011c009001600040df81b3037a39743dc80568013000400481bf003606f438c871b0d1e505c69883c11af2569c0ed8a4c801300040de80230012000405c844f0cc61ee44b682d50d1206fc7148e391c3e342c6a39ae109ba15f46494009800206f401187b3009a202c0cb80010f16578c16c94e50f720024434990f0036015e0ef81db1a49013600081bd004600044d387b3100204040c486d72bc60b6415387110e3606cc20b83eb1b2e5a94b9083208047008c3d9880d07120132004c49d0c9e0022011c001037a015c01187c11bb20e2a02bd6cb009b5bfc0df800080471274000868b0d1e27bc40094891a12008c1b0837f2a8a0df4b4982848047000438d87092d561152000c08901320d840118e3d0ffe0004029813300aa0dac0228051001e015a000c0231c7a1ffc0448001009a02e401d844f0f8204540c38099070e0b5c14f8d1b2e0a072468f8d8b1c7237a469386131cae05d414a8baa813301340118e3d00021c6cb898117009a5b94000811500465c4c71e87ff0112052c09e809909d9052e05c844f2e0a00ec952800f1b16356c21a9776826704cc14a82891b6504ce6f582871b8d04560118e3d01120004026871b0632045408bc99507d1045604480010632013469b87c1004638f43ff80b9089e1c6c384868b0d1e5c140e381cd1c365d046d581711b86003c46c40d5809e13b2058c0b9109e168c0584089804600f64018e3c8003171400083cb028600041e5804d0d1200f40268dcc80af02e401d8088807b4fe450a813d017634c2000c0231c7a200c3ff80b900761a2406a803d06c2362c6ea8e391bd2000458884a100ad00f605c803b089e1ecc01e92a5001e362c71c8d5b09425dda06ac04d0046200c05c87c10d124a0cb738df71bd20da46a340899b16) (ReplayFast.packedGroup 6 0x66bc5c8825d0fe23084387487f8c921d0c2628c9706ce68140ae86448f3b19245ca8573332618843528b77084634345c2992310d247e2352c64908b70584d0243e3972a15cc3138b81157e2e1c2b183e333266a04569993f17121fa45bb864913ee2e421f1cb87172a2afc2b986271702116c5c99979138626f44a2931d07c6576c5c4861f0baa51ecb62957f142a03bc48843e3972a2afc2b98627170e116c5c99979137a4c74393860310222e0435292250f3a12fcd1d8d1717120f8c5c7981d321a5f6ccea8b908d4b116c2b98b95157e2e1c5c999791386271439387611036158c4088b81080a1d0c06284c509a60d9c59982ad057239ccc0e841f16ee0d24a8d8b9133aa0bfcb48955a88b721745ca8abf0ae6189caed8b890c3e514cc918b84801b00342b98626801b2e5430f800d171e1f24a298b850e860314ae7852508b500365ca8603143e25d430f857b170211ac912879d097e514c4b2879f0d4a285432e85d90bb60032352c72f13fa14942958b930eae1a943729993123e66c419a8b3288b7187c3018a150bb617545c38a1f12ea197422d85d90f9200345c7445b8c3e180c50a85d5170e287c4ba865d0406176c2e9967528a62e5c5c288590c9a031443f400d970e187c2b286030d2211ac912879d0e5e48544b2929301ce24d446097e3271e2474057800d08b511ae062846a943f4bd4439879d29a628160628a04942b673c32c8b8512ea0314439946729a62e1c502cb8f08d711ac4f649b9880a5f5c31349958ac612fca51498d9216274caca48f78bee6892217c42f2169231e2b38e04874b0e942e5415f8c92090497f955502be0d44a4b47c58bd2027a25ad4ef184612d43ff965a836712fc0d946a989a60cfa066c9b9019905fe0bf978c829b16ac328814c8c73002c9d4439981be0e62317c80b241626322f5c62118250a5614a8c7289e30384af344dd82b217ac2e544658fb2495c67740bf817e1372187c179287d0c1e23284f6817f1c5420880bf2d1e52f498f830f08220aec4ca829f020a1dfc19f40bf8c5e02fa0d0c35d034251f205fc411017e4c7c3a1881f09e24844183863889e3031420882bb2b4202fc9658995263e0a7c3a1881f09a606840d184f100661dfc4634639882202fc06282bb2b424b2c4ca931f053e1d0ccf5835d09e21dfca5e44f1817e55ac19f814502025a140e1846109e118be15d8411018a3894ad04573842621f45ca8639170e2afc5028b930e4e1f145cb87490c5e23dc33b852531f22e2cc9d9979171227144de98f10a8a24d44b8931d24122e14b2d8a1f319a1dbcc388a152dce02b4362818f0f6a15cc35481c9038a57f428448f791ee63e45c548f78f8a2e5c43e8b950c722e1cc9d85ed171118be3e28b970c722e1c43e8b950c6618bc5c4993b17151f165028b9311ee217c92c46398f8a48845c58a2f0ace2e2431c8b970c4a21f45ca899b140a2e4a3e2c7c5170928be5178b970c73217c31c821324b2665c04f99ad172528be2fa87d90b2e113c9108b8b140a2e4c50a89d3126a287e43e8b95042618dc33b85250a7e5f8c5c24a15842665bc5c4942316ee6a449858b810ef62cca507c7ed336d2816433857093df17b443389ee93ff1cbc314882693df1524cd349e195ea2be455c9a650d3d270658e8acd160229fc55745bf95662b445828a7f164116f653d8a6b14b629fc5294571842666b22a9c5bf0ae21bac376855310ce16f433e45bf8b7e15c437693390186355a2dfc5530e6a573a2ded339042d15c6433932c8a332df45bc8b7f24b62dea284c00b101900be2e085bf0ae215cc2de87bb0bde17c401785e90b4614643908aff23da456c8ef91cb2092106c28480f119e600ec493892f271e2704140806702ce05ac7ea917907ae617a4e0c5f10bde297cb938ee6936b0f7c902496d85fa35921ccc3991b2a5db249cc4bb010e0aa4ceb491183225e0247bc5ed013d2366028942a8e7f5e6439f85ef0b9d22ce4e18945138a24d44c185630e5e1f2c22b953926de340cbf195690afe0a3c252988c8a47135c227979909be12f429188b30a31235e9ca955d2a8a1bacb12425184a201e2462c46b2935228e0fe81f902c210ea44fc56f1f564b8243ec7d529cd0fb62ea83ec835b63dc02a81ac90cb18846b3485bb01a5174d4a484f869a55149ca92ad19b5196e3ec856706c50fb64b3887512a25b1432d865907da4cba418c61f0aca4c5c2ea95790b051c261a8870890470ee418b86d280af05a402b47f58fd64ff4312856525b11f1629f863704264fb2322c2bd0c891f0629f97988f7f386418d47b98f961f2465747b3abc229d4aa147a5a97e49923cac40717151e4e6a19a6300651dee0ce98d68e630d24589472396a660945c5471b9606301a38ccbd716a6435c63647118ac655ca387c8f707411c2612383868d97200497b468f884a2d4a346d93b18c51a2e21299b10f4a4b52344c963285119d63ae94c52cd6123cabd85731a8519ae3a488e282b718dc266815a8cd34b54c9c8b5a808727d4a0c82a90085007e34182b125710006000801e8ccb00043bd4663800230c2172c00105c9192e0008b488c27000469f4533800214ca308c001221d177e00087f48a1b000428645c58002177a2c6c00110610c1e000830680cb000403245878002583a168c00105a114ee0008a04814b)))) (q (q (ReplayFast.packedGroup 6 0x298c24399171f26049406881f887172f445ea946517a50b4647a8c5f17b631443f998ef0736620c63f420d899e1b1440092f7070e60d411982d133d229ec1064253800668f4a698a5b18a2308ca778dbf0dce618cd6a97992c31057e40d981d0c9a643c97c80030fb6094ccbc89bd248e057c018802d06a20d8c2bc827f86a2105cc1a8247070e09fc400955484a7000c393879f0f961f2452d8b4f189a31443a582b1136e36fc61c415f92e2206cc0e864d321e1d8442b841f0356000c40b9979138625140af87c304a6286c59e8bd317ae1d2c1589343082e57ec5ed8d1732a62f4425e86050e8603141b382bd1ae6027c5ea957f0baa51ec0b7887884a71934cbc89bd263a270c40d981d321e06ac0018727102e546c1c582530fe62c5c5868c6a84a71f0c326876110ae107cc8792f9303a094cca48903082e2c8cd4588013125094e6368a8118c25b346b9818f01ae134405d97ca82bf1934cbc89c312e2206cc0e990f0ec2215c0d580030fb61c9c41b881706c6094ca8d838b02be2c5c3f985770a1a314a2bbc81b0fb60d8c1a9864d321e60743b09ac52d1a37146e98645033636c2286c35318da2a046308d171b8a310c3a18367057a19146f9848b03de56fa1c5c0030ec267545ac8a810e96308ca778dbf0d8a4ad4d6a415f98d631fc0af8c5f06971fcc5864253926a260c0018727167a2f4c5eb82b104a60b745e8852315c653bc5ed4253943637140018bd306a61d0c6df836717b60af4322968d17ba63bc94c8bd5089e264a0d5c0030fb61c9c2af87a106c6145ccbc8351138a26f492381ab17a6158c5eb41aba69a1eac40b81ab169e31343a582b1352623920d5c7a70ac2158c5a98c5b329231b438c825d25d21b146118c6a834f1c9c326876110ae107c97c990f106e205cc0e8bd916aa0d244ee8b8d0006313c3e59977080a65e44e181a70abe158c28b8c68834f20dc5ec951b18ee675463a8b170fe6317497f86cb2aa90466c0598e3029d0426b39850d0c9e215421c8b470e9630443938811303a2f2451b8a31146a107c3b0881b034e3004262874306ce0ab415e82b902326af4309994930425a346058c07180a11dc01986810c3e15943f9810929a62c5c4e289c306960bfc382894f064a0c9c26084c30b7221ac2ed85d910e104662629673168e1d2c6088727303a2f2460681191816279c3e498231312262c4bf89a32c6a1dbc227852534c104663b08743103613141b382b9057a19346829673146e046423387d729de1c041298461006636f41b5838a823359ccc0e8bc90fe21a0c6088b81245e11ac1a189e9180e046460141a7ace61434327885508722d1c3a58c110e4e60745e4864d0ec214ac0d38c0d04ba15dc3b7891d0d8a279c22791cf184609245c087cd068627a40d589c5244624d4bf18c06835730343f88683146e30140d59a9b12ea30bc6034577934626844c588733046435c4f48c0b0d8a2baa0d5cc0d08ee332435b897b1239069e2958b470e961c9c326981d0ec26af460594d3138a270c4de8971128a4c743b786c52aaa645c602946528c2300c603977b0356069c170837c86131f6c15e83090c8914ce3f8825d2c3d0c261b583088a1b59cc41b8c0886f330d430f8c2485f346ac89782f922ad0a36d2c850d06f22a3c6088c57188e0a3440b981d0baa2f841a487f31232320ccea8c890d066204d2c8163172a304462b8b5d303a2f8466b87f315e514362af8614837357740dc8a0082c7058cc7c862682c715bc91182990a6632340b18d3b0c9e032c4b599e72486315a0b1c64f0a6614349bf84cf05321e746468c47172a0d145478817103a6a9c320876118ae18f404f896b0ac217540cf828d0c3615dc45381630c8a517c64184571232470c2db902c8c7b133c31e450da4460a642869aa7099e1904d15979918ae1d843278533191a032c6238a8f103a027c4b585d5237a115c0cf851719060a342bb864528bd14ce3218299033e2a3c000c737103a0004299450d853253a4327881d1222032c64687370a1a000415c8a8f12eb133c0cf86431399177e46a85de9223145c32785750aee244443491ec92230a642868a8f0c891e7614c8c108adf190cb40429987c6101c3ce8b2d053215bc60742998f3a2cb46c3881d05324894c1e94e9354e513c25887610aea15dc3228afe85330f8c203879d165a1c9c3b386410ec26a9c601948f138a270c49a8971128a2444313852b0a462474911829912d65194605491d981a4d8c3628d2913cd24463ce883716591e761f184071b0e244460786430f3924461f187cd31f2189c160922312d5213639b8335331a0894174470fa16206c476443e393fa2e545c0800d171620741f184cf095e2ccc3879993084a1d443ce861d1092273c90b887332464894a2c87a3157e4e44426479d8a1a0ae46f8470f801a2e2c1f1856f8c824caa1f1c00d17161c3c5ca8abf17020f8ccc98b930ae6145c313856f05822e22387c00d33ce2e2a1f1c3e3001a2e2c4fe86411be10f8e0068b8b07c6488c5c443e385720f8c3138b93001a2e2c5ca9aa70e4e207455f8b872c46270c4a284cf0ec2693c1b3945f0e865b9a1f1c00d1716217cc98400d87c615cc3138b81172a27f40068b890ace19243ce881b0ec26074c86979116ee2ccc20f8349056221fc912872f26562e4cd0287c5028e) (q (ReplayFast.packedGroup 6 0x2b6c5988b25267e273c97a82ed159a2a2c5749339155e518458084cf33790bb6598805515b62c9458782ed15d24ce402a8adb164a1d343f48aaf25da18ec58042ed8e9a015402799bd097a133ca498b0085a308ec168886310ce2a1c54782dd8c3a18b4535899b304e294a168c23b0c6a2a5a142c05500a60a1214cc05500a62ca4142c75d0d8509a65458a6284830f44142423fa89a20aa0d5d4ff0b3217243f185a0823f1fc49c1402f8bda1d74c69955509764bfc14e802f3322060404389f70dba1fec3ff823f0bd261142a1832b245658641d7831309a2047c1c6824500660d6c120402faaaa12ec97f829d0eba634c0d580870ffe002c0178105065603fcbc495bf05d906ae2e0940c805f1ed4017851a82b3555497f829d11b205648328674819719343b380ca829f15a400f40c78c9a031c065da1d003d031e326932a803f607400f8bdf029e6434063801f18aa2d6c1469673003e053cc86864d0ec221449118c6f01961f24a1a981d0ac6534c4e189bd248e303c543834904d22394a8d818f0356321a065c28d2ce619340a7990d018e007c0659791083e2d6c3b08851181e2bbc5c984b5190109a6ce688288197053cc86801f16b61d843268d05098a0a34b39814f244650d4bc8841f321a031c00f981d103620dc08c810901961ee46198caf19ca0d24158856304d10a3600f8c8c84d31d3c3f8825d11a2546c23b88df326d053e00f8c8d303a031c41b88550872053c32699d5003e59cc1348bcf183a305c6158c330fe60de42ea9a5d34da270c4e38c15129e21d426292b7246a11dc2929a2a84d3031c00f8c5518c6031cc0e883710aa10e40a799d5003e2f7c2b083490fe62c5c640414f906e215421c841f018e007cb39981d181e2f7c62a8c8d18c62d6c64388170692332c3e58561029e2bbc58b86c51726308c64040c7803e59ccc0e8c0f17be32341a4826919026a9c63780c718c61fcc2b28b1684a7609c62240c7818e19341294269818e6474c0e87613579031ec0e801f17be321c3f8991d1a9a59cc6078b5b08420ac41a48c8d150e193441b885518f209a463180c726e20e8420388f3172621cc71194d31901031ec0e8bdf051a11dc3a7842105620d2440b864d0b6216d42d68299018e07a4182977b11be2374637989735921f2415acc4508d6320214cdacb0a362ce46228525339e31ba146c7f10e9e108415883490d6e26244c7921710ee23e4472830525860e6c0718291065e226cac842698e9e681451c814708ee14ca129c48f1471057e262815e848b1f6c6de8362841b1d0c15c8366834f03144f64125805236f438082448233652497f848f090e09a4277815728190426027805504766b2c70840cb898a34140d3945e803f049400f8c83021260745f083490c9a1d8442b841f321e205c40d80cb098a3414917873b06ce31c4106809f18ca15943eb8b5d17c22a3c2358dbf357a315c5ca8c890fa60462106ca8f034f0e4c15e82b91b4e35e2065c125003e320c084864d321e2d74158874b303a2f8441b8c7b0ec2215c20f88170196311c39481a718e212fc1068c65047e3224341825d2fb6266449888dd09ca04bc182423f891e4bf2106c72916ba51844b28c21357a32220d3c64d354e069a00fc837024a31ec326876110ae107cc8792f9021259ccc0e881b003e6a9c91781a7a446067c1468c64803f069c39286910d022d741588be106922a3c63d881718e2007c63287f30aca26b448b8c2f269a311cc118d0519120bfc191820d12121014ce3420d818a121c4af82e705725a44b4687010611069e3e787d118ae000c5ca401f98e21c945ae82b10e962f841a48a8f102e069c4859475338e063c0d58c890d8e007cb108607028e053cd0287cf18ad06ae202848732924bfc247955504d228e43ff880125ee3e4c2e792a5038d069e39286810e964d344b889b73046311c64495292cce55520afc74306cd0496393864d0ec2643c41b8109102e607440d81a7024a1e8c3d683410f520d141a48b3d16ee1d2c15887db00060d8ccbc89c5126a1c140af8bdb03560b745e8852329dd06ae5ed8b77143636fa0afc4bd32f2270c4a78945303a2ddc0018bd314361d8440d815f245e2f5c4188bd50e860d9c15e823e82bf60745e8838b097e488c5eb41258212069c393864d0ec2215c20f990f102e59ccc0e881b024a057c3e482b516665f342038abb138626f44d08945263a491c1f382ad0e0606ac5a99aa7245e488c5a78b4d28ca2d420d5c7c9133a2d441068b4f0356345c93c8b4c841b279451c887f091e2d3465b8b5882bf1c9c326876110ae107cc87967302be1f3459983e314c208320afc64d321e1d8442b841f02be069c3939673303a094c14c82b5b04a0f8ccbb42998e4e2d4c5ab8b332f9a2aec68989c513421bf415a893508d66af45a68b590a5666ec9b199c93199094e326990f0ec2215c20f815f0e4e205cb39981d0e4665e44e189bd248e08345ab99d503550836c1283e3338d06ae59e8b4f16661c445ac415f8e4e59cc3b0881b099e6a9c14c8abf104a65dc156945f16ad049608481a70c9a1d84c878837102e59ccc0e881b000606ac12989c51386057c9118517013e15d43e1819f245e25143ed864d0ec2215c20f92f9321e607440d841731020834c6f8eb7077a0f6432582d10f922c5c1c587f3149e) (ReplayFast.packedGroup 6 0x21e00f8d5680e3007c6a4406f803e269a036c01f1b71019e00f8d4280ab007c69a4033803e00ca029c01f010d014602891a70cae467a028c653233500d677380351ead013e3a48bb6808b188cd0c8d6c804b1c94d2040218c420b6c32c401f808a00845318633009e007c02280251eae008432780c900aa01442e7866f20da435460d9048804b19b433388d88043019c01280c900da008403780cd028a014c022801f0ce608ea037c06f021200945478a5b327629aa033c045003e199c330806680df011406498ba804b011414c8025008a0324084806f07ba2a3c54387270e920a0c0018d8700e2298c2f3832e80df1f6454580450bea00940648109003e1494036806f151e28dc5438a630e4e1d2400187eb28fa48441aa841f07b64b54406966513a501c63f594af0f36107c30e9682804b01142fa88630049014e20e81c6808b21f454780450212014c03889fd2732286a038c285008a04240648a7313fa2a0451b87cd00e22a1c072861714d501c63e68171019204249d5806b883e4842029c0530192605c51b4053850a2a040848045003e27f41a287cd07ba361c41f8053009e1fa4130982b13ca107c18b88ab00d5011612080df008a01c40848053009e107c3ba926c80e301c43a280450212007c2928a8f14361fb496989d3139e25c443980e106461dfc9988a8681c3105c0704071808a037c0848a8f31a62a049808417139e21cc03880e1ac82257c53d8cf914a501c608498d3150220fc00f88ab00d6286c029843b2a162792035c04f1eae0bcc00f806b00e20cd418e855d018a344426940459436037c084883f056e10ec936871700a6011402780510fda27644f28a370ea24c2c1a489d313a2634c470934d11ea2a0486b825d2706126c88f92c31e4e3ffc9de886901c60a4c0b587672785037e0648554819b2ebcaec40c9819a18dc06440cd819218740c78109033e067451b8a6b14e6037c4b389d50199037e4d2864914c5033602a933f247a4d6c5408425143647fc4f240c9819a080c0d780e103a6015402780510e1e3ebc8d59025232e3cf404580df0216059c2da959f0191038606681af03620424029804f00a2084c0cf8a7314d6188489790451ea63b8c7e8808b073103360ce8a37033e063cc29841f0212033408e820701c229aa103c10900aa014453597f93336298a08ec11d10c608ea08ed35113ae042400f820715e24c0457c8269348a47e408e8afc84d3014c31192ff15a9081e9a889d700a6666c103862115b24bfc9808b0a840f4d444eb890d12ce182a066d853083e042400f806b00a6013c028806f00e229ac06680e11032081cced8269225e41147a990d102d200448ab878f0d521572134c1090c4229ca103d507080a2ebc55040e1883e0384587825f058209a456640e194e648f43108960819b193c1688109009e01447ab90d5209203840b48207117e4e6c066831e85a3042400f805500a219b42e78a6305831faca6b411d80aa014c3c486be82132a5c08e885f10ba193408442998a92007a11dcbaf1075009602a8053004a01bc038883b256651543ef870709fe195210dc72d13290476d0d8a9680cf01540288894803f007c0338309023a2a1cced8a8f152e0b7411d411d86122a5c00f8067150e047410d948b151d086e5398309152e019c543828301ca086c53542838f961f3452d800313f9086e5398309152e019c54382c114c618ec11d411d94e629ecced8a8f0f92039453594e9105a294a072c0530c4259d439c8a630fd24bfc5404093882a1672033c01f05a2019c049817127ba4d7c0278055337a24b4267832b01ca292c4ef8751023a336451f40e5809e0154cde892d01ca10944f24171a672294a072c04f00aa66f449689f1099e2c1499c8ab30e5e1c8425e823b0c3a05c4362875710222b6c0d2829905da2c842df874f0f922a2c57687ef2a421594a1d840512ca258c38289ad05620d041fd8a4a81270b4400f91ae80cf0b443b3801f00da0154029804500420094027805100e23d5c54792b30e661f849ee948b028a4fe42388f8b05fe409c8d1911f23323ec4879919501ca125c085816704360a0c21e888100ce21ec690886d125e136422b84db012611f49078b2085ff015402782ff151e4f7454b89e5084e109450d8413146d0bb6340868316310906029805104810b4602a804f05a2187428d42d1803e0b44176804f00aa66f426781710d8a4ce4372830915662c142df8b2115161f24a298aec8613007cd0d42edb43e2a3a168c055009e146c99c805515b620fc20f801f00da01ac012804f00de01c40b899bd0d8a1b9425e8721099e11bc176830915160de41c589cf25ea21cc1c682d125ae534c9bb438d8bea2a14a50438ba67e211c3f58ae086f32abc5558aa3155230ec3f4874d267e1f243958565139e52bc1fa920f25ea10141a083e12cfe559451d430993820c245558aa315361d34471430993c24b5ca75933f15890bb60278055337a133c0b886e50d8a4acc2de42d1955e0bb41848acc851b1f2c982401f85a208ec146801f104221a4321805515b601540279339023a2a045358a9714a64d5c531401f90ba0a34410801e865f159c6f6432b960a290421289ea85ff24b4cde428d90fa0bfc14682d110d10c265458ae9161e5184cf38b0085ff0b4411d861d00aa013c4308b0f10ba))) (q (ReplayFast.packedGroup 6 0x24c402f80130d2e04ec11b869300720d143e88691097e087462c85632ad2340c30d857f09be03ac1b684a7012621ec9c79715015e023c4b4409390fa2cba011cc590276017c0098c49097e4c7434b82350d2600e41a287d10d221a0440a8563255261c44658191032621f401185b30b52221410d857f128e251449a89c32ad208740759715165e63a2011c87d0276017c0098c49263a61c40c98191068a1f4434088150ac6232c25f8697046a1a4c01c86910046086c2bf84a5128e251449a89c32ad208740759715165e222c48a886f110a1abc24040238276017c00986930d2e312498e92a910fa12fc348802309be24d44e2821d1921008e02f84a702760d141ee87d1004604b430d8179129623c469d836e804719442f198a912a5004e624809300261c0c37b813b068a1f4462c8681102a158c22b802319fa54e467f9a2d1196176c4c285a9126e252426f861b01d616f427540138b8204ec1a287d10d02205404980131195024e09d897d012654e462c421d880e27fa049c09310fa32aa049c407120d004e624805f0d02205425f872d132e316422b80232a7233fcd168013130a129c2d4893709be03ac3b4830a80bf312410e813b0fa21a0440a84bf18b2158c97184571a0229fc9b7805f156203ac4be89850a56128c98e894930e2340c30d808d025608e429785a70b5223244658345068e005458a8b2f01262922297c13b043a31642b18d0115621f4425f805f01d614ac251936f12fa4c74c3889851292186c04685e32d76255211cc4570e4a19fcb8a8099111616a458d421f882260ba10ecc591892158c09d87d10d02205425f8d0114fe4dbc558805f12fa26142518651263a2524c388d030c360234095821d12b222f42f185a93602065210ec0eb125614e209dc69117422e9c25f8bbf027634049b7805f01d625f44c2931d129261c4681861b011a630ca6888a482772e8430586130c9e2e9c2b18691177e1cb422b84bf0d02205410e894712ca340c2bf861b30e2129cc6188a51152234c4ae813b09be24cc4919539051e178c2d2821f047104ee5d38ba10c1608744b29871128e340c3488bbf0c36630c452892b1142115c2b1857f094e193c5068a11027621ec3688538827714945d0860b043a2714362852f178a1d5c09d421d974e1cb422b84bf130624d4a9c84df2ad20a3c07584a50c5a023cae0821c8c5b2e9c22b872d126a55a425f84df01d6193c3488bbf141a28445718539279224ec9c7861b12864c74b8a98548c37158c22b8d0302e615fa309c72d174e115c25f8a0d14221a049548a7f279a68b44b2896312ce1b1414784a7126a25144e384df2ad2340c29280eb02e621ec467821d136e2b8c3a28bc5027704eca698bc6827704ec3998790843b087411c460b974e2e845dc860b0ba6184c30e8a7f27ae1b145e294eb178e1f5443088068c172e845dc85630d222efc10d8ab10a4a182c3628d17178a2f1c399875710c21e42309cba1174e2ee43488bbf08ae12fc2e985d5175a184c3288d170d922f1c36287d52aaa201c5e188610d8e2f12309c69117722e9c2ea8bad1506691c5d0460b977214ac5d044fd89fa2d3a144c6e5051117ce2cd8ad70b3114162a6841c81a70c5c2a680d30a0a1ae43df442189aa020c21043898be6014a133c5650c4a0fd2121c267048505c653284fe80570b741c440278056009c05d81708c0f3134a308cac8bb71f3cc5a857e8bb331342ea8c5a8b871ca43928c408b83158c62c45bf86d6048c0e145bd948e25522c6c0e10b190c4e18980328b6f37942838a928b630a5c4b7459d8a020d9a2bcd28114ea0bba1e6c3cd049a3f2a2bbd95f16a515d615b83350866036c9b24569848e550a2acc64f197a337c30f8cd08a6f14dca69403f8ea6156401f434f8fb60d3c06f94788ab72b6c36e87db081e20242e193a9249e0f647944557a5a20a0cacc454f8866084c2a48637014e613c972819902b514ce70c84c935b1148e215935e82b3123c318851702b2173a28bc631005f123c017450d8946129c8e944ff8ea2696a277c4630065065e1588196848b0dacc83401f803e0912092c01f0249000600f800089cf007c49c40bf803e02fa232c01f08c9139600f889e89c3007c322415b803e056a26dc01f0f25136600f84e6850f007c1434009803e002226ac01f1735132600f946e896b007c3314497803e393223ec01f1b9111c600f84e088df007c4fc4459803e369a201c01f080504ce00f8132889b007c4494439803e1ba2210c01f0dad107600f8700808f007c0234415803e155a209c01f08990f8e00f883c866f007c19b4059803e0162083c01f020d0cb600f832c87c3007c26a43a1803e1b3a1cdc01f17ed085e00f82168733007c832438d803e156a01ec01f00790e2e00f92bc858f007c1634379803e2a92020c01f00810cbe00f8a208657007c22c431f803e1b7a159c01f05650c7600f8928862f007c83a4309803e3e4a053c01f014d0bfe00f8e2c85e3007c71142ed803e385a16ec01f1c150b6e00f84c885a3007c2a742c1803e37c2079c01f01e50a6600f8dd0850b007c6df4283803e36d2134c01f05e1090600f8dac8477007c6d24207803e36620b8c01f1b25047600f8d908217007c6c24109803e35e2072c01f1aed038600f8d7281bf007c6b540cd803e357a064c01f1ab9) (q (ReplayFast.packedGroup 6 0x4f43f1803300aa118c2cb968b071111e62f684788c6b0dbc50e462d8336622a30dc0031701184e3a59a4a8c17000c5c544cba446301a1a3ccf7297a031427b84cb098e0d1a2efc759123d15de1e8805a89071d9caf1416f82de284cb92447d8dc2020c03f875f295a11f4241855584e200ca2a4c1b7008d14e6c1880be89831594432449da97a0314500448f8c62123a23acb5f260211d45ac861d093a2cf43f686690a722d542a484c1091f123c28b851b0b9e075c33b45398c4618845a8922316a5127623a861d26022d6424e862313ee2d4224ecb5508ea1274260cb510c4a15da24ed30102b22d6223ad30116b269144238b5b0fd64d2c5a844558ef21e041b344018f62316c3108c6682b7056c97243fb862e1e621d2c64914710e2e1428c5086db029c5a7434785ba1272171c7e915a50a8e341874d0fd21d54382429193862744a5b42879286251490489c3296d09a6433838b101d087e1488a0284371e9423a40fb8f860e92039c70700e501de05882bb04360a8c2aa840106aa10c403b887d042603ec171837b04d214e401e886881f702c4109821b03ba01dc06280fb043e5774bf981a9966e147a03bc87d0162031410d81d9054610c4058845507f60aec0d48555080206ec1aa987504262ea41078287231e47d48248fd5068e0db403b8a1711d6440a22ad1f904360a8c21883fb85760fec39b803c87f7084c434437b8312285a151c1b10161086e10d80b084d30a8c134421b83625602058c0b106f6086c3388375833a072210dc2bb01620dec2ff93232cd20b9c10d837486f702c4bf6860b0576657426093232cd20b9c10d886906eb067420081cb06f614e210dd831142d02c615d8a09140e59a417380b104360dd41fd845503ba147a22ac2bb2cd20b9c10d837508020fec058860b03ca115433b9a05008d086e0ce82e70576582c2aa84011c960a8cc6a40b18c160aeccae84c1043602c42ef880f0ce621a22efc2e72cd20aec058837507f6074c20040b1843602c415d98d50bbd02c630582bb32ba1304b3482e726060dd41fd840103ca02c4434861307aa0e62309c61305cd115652281cc816319e405880468437182c15d995d1a322824503966905ce0a8c25c86ef04361154b0c848f008d115617382bb1a326574b34821b0cf211543e185df833a100222ac2a3103e11542ef421b89720a8c10d4613a60607341c0c3812929182e50393108bc71f641b1858b1019176e0c2989089eb12cc25d84f48b7b1cd427c405180a242bc85690b2871716f40c4838a8b7b219c2de45c18d021a0c65145bd8a9219f22d9c32d2b3116a621183490fda216a2d3c7eb0aca52d44de882b0de21bd4a4945a58baa1fac310924d0fea253437d99d28b1f123c01797fe8b0b084c67a4229981e08a464744959c0e471424a91da8a731edc40444218fb61082116c7b7045914be40b8a688a1b205c6ed44df8eb22132092c0310249056e053815a89bb0f749d243e3818a0f8a083c353020d009e20b80268987084c3bd44c1903e1d02258c4990a19090e15c82428947159c26e401b80fe006a240c02f2cd511c61fe84708173163c05c444190262ed21e5c0c911fd0e563fb853486df17e42fd805286cb06640cd80328033465c8d290251f5e464c2be8018868f3f541b4917886170e5464f41f783ee1edc195880884731eec2e542378016202a11ac3cb2bf9022607784a30111088e25896b72fd611b210ec13309a6230a10dc2172fd106b63b3937e83570a7c0384193896e19bca0341798ace06aa0b4c0ff00a504ee0018c38825b11ec0f6860c82570d641b141198fae1aaa075c649091e0cbcc228118815f4eb40bb8169265d017e2f686768027004cc91805e81335a5c9794093866a0adccb0405f80be004c05f8c1280bf21f46488b97191e316439584070d222efc41389bd1392004c02f9247080e48dc1a2872b018a21f426b8681102a2a545af82b1304a655c6ed841f0322064cc138e730126008c11a822333d2220c64586c53491024e44380b31dcd017e00980c510fa017c047d82718f9017e327886909a6036c688812f1a59004e62c80af0342104415d887d189212fc2b1805f0d8a04ec348801306aa51f40c781a330e2259404794490e6e06b46748cec8027026409d856318921f4422b805f015e03ac2c2812b249221f439684bf00261b143408815191604b40498bff0eba55541a186bb19a611dcb388be70fe625f44988963122e54e4ab49871088208d40468014825b02bc624813b0ac6023cc38818f28fa1f4422b805f01d615fc2e9858508221b1434898d517de36ec1b6847522fd02662b18c4902761f4422b805f015e03ac2c28411057621f439684bf0d022054363812d013205e44c194492a721cdc1b28ced1a2a270cd4641798fa21a4434089c5122e27fc1a18bfe825b017c36380af082221f4624856302764e8c3f8808f17fa61c40c7828681d7104415d887d08ae1cb425f85630d8a1f443408815128e250c4a28983126a512498e89c32a7255a4383873730e208cc056818f05ce51f4908960b06820d54465929b0d7a03ac36387f117f903aea478cea815f004c609408f88ae1f44348896512c6259c4c18945138e54e42c2836d13fd008e26084c310d5004e02f813b0fa2004c3498023137a023c43e962d1955023e01189bd1286) (ReplayFast.packedGroup 6 0x2c40e7849109ee1ce40a291f9294232f465441cfa80e12ec0c981a98ece1ce45a540b19f7a200c1fd8b4b294213dc1738ca1167e08d2050c1512d3e02c41b785f9030606ec0d781bd02a21ce405081db065a050c2c5859305ce16c4908995d0e3e19a20aed35f0da502860588739037606f4aa08151037a06bc0dd858b028617e41b780b102ba1ce440180a122f606bc3b381bb05ce0a5c90886d30772075c0f140a185ce185414b921102e641a4771915705f202848ba415d8e72060c19640b18306050c2c58593037606bc0de815102ba06a430a85f9063e02c48c7817323f106a60c18fbd037a06ec2c9814306de17e40ef831f02d20c5ca02880906f60b9a0b4c1a7166e52845fc415d8bf2214c18f8a0682a306f40ae815103ba078419d82fe82bb05440f0932b02a205740dd81d303ba078410182ff2752050c09e8fbd03524ea42e98737260605a20d4c71f32b905a613b852527aa1bb43ab81290bc605a401e8367282e0d7c26682dc82d30d0420f82ad07ee0eb49ed82ab046605a465c8ba90fa205cc1b888ed11de491c4e183e7120a222436841738802189a0b4d18b0c4e1e7432f89732412211c99f87eb18c105760e981e12f8e5dec38687150a52501a0a8c151029e1ce20a8c1dd03c205440dd82ff275204f41f18a07141206a20a8c1bb02a205740f0858f10a1057619581dd03c2057419882fe82bb10ec19f8667275105460e981e1086210b498a87390162092c0fb947c828b5dec30a8a27280d03c6385871f05d102f62fa87d90c66526c51c84a907261682054d7f305ce6944b5a9599097205a2020c735028653f402087bd020e02f43be80a90395038e0b680108123207c0ce858703f1022604482030f51022604490d50072051c04881010c9228ca048c03902da168c8ad8091099247b432880f123f2077c0ea81e11eae41b48d782fd33463782048c039028e168ca0e917903c2087c8d740898072051c2d1880f100e1edc3ed8a931bca1f5c90590d503be07540f0808902da01248fd91cb1eae41b48ad84a70076038c088829328c502260c4816d028e01bca3b849309560e441dd91af02a20ea445688b1116a22e44ae85e1011247ec8e58f57220e0a3c21f40899bba41847a481bd012226d48c14043989e2d041ae40398112010c2c2904902ae05748fa90d502ee00e4a0c814502e6079c0f8906d078e3d5a0b9d4190b0218bcca18c4e8073010c86a91f502ee0224824816102ae285cbc594772d4a26fc883913322b647ec1408039009603b425393368113010c824816102ae1f6c40391f521aa05dc04487ab047603fc07c915b1dce3d5c045817320da25b48d781f30b0213c20b9d04900861f6c04481610f5603e47ab80ff1dce022c40381570476456c86a91f502ee07944b691ae811343548fa85a3357202248f64043a09205740ab816103b6073c0ec81d70086168c8fa91f920da46bc7ab91ed0ca2607c44b85eb12ae3f540b984ea8087168c08180430f5605143d687b50fae1724b4b91f520da3f5408691cb3286127cadc47ad9016132440347ab8fb61354a48880a8f5319242c045058a8e14123d3c029005a093a3d2c87d35dd1e7643e8d3a82c721f40b1400d90fa003228cc87d0a311e6e43e88548f2721f49d3477f90fa2eea26ec87d09b91dee43e896a8c4f21f4313477590fa27ea3b4c87d1ce51d8e43e99a08ec321f4673475590fa2dd23a7c87d28591d0643e93a08e7721f49c9473990fa21a2399c87d19051c8e43e8a888e3321f4565471790fa311a388c87d15191c3e43e8bfa8e0321f45f046fd90fa2fca37bc87d16d91bd643e8b5c8de721f459d46f190fa2b9a377c87d183d1ba643e8c268dcf21f465f46df90fa337236bc87d19111b4643e8c2c8d9f21f460846cb90fa3332364c87d186d1b0e43e8c908d7f21f464646b990fa2f1a35bc87d17611abe43e8bc08d5721f45ca46a990fa329a349c87d17d51a4643e8bbc8afb21f45f6457990fa32c21dbc87d18ad0ed643e8ba4870703a49d8435da34a464c2be8fae8463285cbc58230862b0d740194247894a129c419406987a201a420b954c80d3050c1e8869107060f3c123824d0e6e0d34349924f0c023ca456d8069062a0cd416b85790f666aa40ec81c8862b1cdc3ab852880d30ed41db806914ea0c54294469387a21a441c183cf11ae21743ed880d008e084418b469187a2105c7e5467f90fa31ea1abc87d18e1090e1ab82428b1f040400e4517868a20444e889cf135a21cc379429d8b1e145c97f955502ae19dc14e83988cfb656c5ee43f390fa3192132c759066e099204dc09b07e602c233ac1a328f909766678b6904ba2fd2338cc6717aa108c60240cf80f601fc20f86d30eb20cdc067466f929a253c97a89d1133a1bec421466d83821662334c36b2ef20d8a333ce5f273e03220afc76102bd161e0c085868cc315843e7852e8bd7107cc978161039e487c330928f0cc6084c0de81db231e47e483683df0bd6016a331c71b18e5198610881db02ba055c021814487c350644fa82a9135d0d661be835906ae0f8232bc0a718c1098e1318bde8cab192460242e185c21aea329c6c726de58fc012464590264824a8088ca8c831a3c60340138026321231ed95f18dd18ee12493190f6e581200ec7632a6a0072190c52506410e2602a82ed0282))))) (q (q (q (ReplayFast.packedGroup 6 0x31e431e86030ab21afc2b2818b3592514496b9453129a1f1c3e48c81191e336402287451831062e35f80f703161f2415a8c54831718f435f9a81191d059e07b8c54821f1754abc810f262e5e044a780ef12ed056614888110c8a26b44de824a81ef059c637814f01ee1afc3e58159191e59d463141598ac603dc327814f02ce056435f87cb191e64fcce282e317be519c64389cf263613fc5ad4167a446318c0b3816f829e323a0b3c0f70baa15840ac86bf0c9e1f2c41f862319f61fac13b873929720a4491a894f01de16ec3218e430a5e05ba0acc159080a303c0b3824118dd059e35f814f191e303c07b87cb0ac659d45698c630fda33145ef4159829e303c07b864f0e7210448c740f798f21afc3e5814f01ee323ccaf8c6f0d1a1afc66280a702b209e464393050e5e094a07bd95f0d7e31bc6478bdf0fda03dc0ce84c316b6109c589834128f903de5ef8c8f0fda31bc35f8c0f04521cc2078c7d70db6570cc3087070d7503a6a90895b195903663f586fc817717b467a40b985160e0a054c0f72be5004e0098c7280ff5294cde401b8ac61fac2ea8864801f151cd6b400b8426200c00d8009001614cc081818b096e014c15096b5037e6582005c01b0016064c2bd801f020612dc064818b00a61ff440182a1050234ac00484c9001e2cdc3cd99472b7a11248ad935f258e0314369871f23663b2c7d891990c9603a424d807e8017006c25b81030316014c1508009001602a459b80c505cd02a6401801b001612dc081818b00a60a8400480a880ff288c813407781b20c4a00dc01b0bde02ec0078803003617bcc97880500de1e649af81a9045246ba00dc077003630fc03b801b1876031c03f85d3017102ee1e983088173080c6228c493432188ca6f401b9006003c0c580b92752501c259816705f6200c063818b0172493ca0384b302ce463c0078283235e4ea479487fd003e20143ce83d10da6006c28a94a103620ce444e40b980ee1ff400f8803100a062c9cf806f05fe084418480c9083a0a842c4820705ce03c405d80b90792167c02a82b90461081e40181bf02ce02e4385871f040d0bfe007935e8507031c03f8803001e062c9d494070966059c8c7828305f74a3c99183da8507080c8d7828305f60bfc2bb89b885ff358c67d8c5485f719c41e8877a85071afc0b9c3b707e64fac33f407f8e6e01fa0b3c1bf294103963c986ce80ff201440187990202495c14140779006201403b87990e6a040427a828280ef01dca0384b329b101de03b8803100a4e7c401806f1a8101de401856f00ee201403f8e4100de0c24150849c80ff062c92793a9280e3ca425998670d7501de06385d30406318c6478c7918de2c1c260400f80ee003c0ee818b1006201424395bd231e01bc1d38d2b037e260408181e10eba280428f4077801e077440187fd231e002c0df801f03c201dc17f80850c721124adf9789040d01de03f810306e6146ca5d9446801f003c0ee821103c2117420e401185366692007c8030022003c080915a801f200c008818b001e51dc8ad400f83b207844018011100a10141c883a7264610dc21981630192005c256817322b657c43b3913523fa003c8f0401184220c8c0ee818b03c20764072801f00ee058c17d8391086e0e9c0b98fd71eb2412c89a816700210bee1bd978b08a101de191840500ed03960f081d903161ff40e98805080a07742f4801708b234ac06482a108a2636421880e50f861744c30969705f5114620297f3293a37ea1c0c2a1070110fe06080bb07110ffe3909980835f06bc2a443fb924e086443643f7b362274c7bb43e188a215fa1e3c84911c64b5c61c43b9894e127c09a43ad86b667aa1cac3e115390dc62a39a08867b0cf49be4215828608542fb81cd0fce02ec127436b8e6e0bc40a187db065a5324c568027049e125c1b580c11d52139c12698a686d7084c0e6435f873217b431882130ced09a6109829c80371b8400d8806807f1d4c39b86dd10ce09a401f85571011093e0a1856b0ada093c02a432b801a2e2a17dd1f91eae47ec8ad91072266472c17d869716e62dbc311862116c6488c5b5431f8e52114a17ec6810cc10be62b086f8850f1a043e4852e84fb18942d342778f960a1c2c1424b8f3e5442123c08300f617c426a423b88de202211accc728b1087e55d89cf080e56549a3921a83ef0aec39e8393258260b20f9c6210c461b9a0f2c2b1084a1d4442241e388ee1ac4be486ca839f4bd443985c6803b007450341bd9c8a091c25891e683071594c0541698d8e4d8c96f8cf882a3067c1ac41458fae1b9440640b18162410455e9044816302c48f885b523ad02c655e91dc814301a439c401f8422084c00f4035a44a1c5a00fc1512d3e02c40509407032606ec0d78145095a12ec7de8617300250c428e84d1099a007c51695e305e600d200fc7f7072a007c1b5844a828b02c40509407095a3ef40dd8193037a077c0eb81450e721e1c3fb89410e3a62241ca836b09690516a0384ad032613dca508c3b342a47e201ad4a1006902c605094070976060c7de81bb032613dc0d781bd02a2080cb4f80b103b6077c0d4814510060feca508c3b187232a46508cfb0d5105160a2873902d1051625684bb27522b6c45d89f307fe09f44118986816305440c181bd01425a7ca0384ad09763ef40dd8193035e) (q (ReplayFast.packedGroup 6 0x152c2ee853f04ba03243a481e326022f720f1c72713a6078c4e743678c9a0062118c019340a2004aaa995f083e08c4326825d90be177400942318e4e149441f87492cf6126c4e989cf0bba14fc0f1c97110e6078c3b742238ec2097411883b50446375a12ecbdb0e1e1a4c329857c846359ec3f6834313a2273ccb38b2b0af1088e35786c70d21078e31494591c4100f624d85dd0a8a566c3fc8801007a492c61495bd01bf12342aa403d8936177429f854b0a8a566c3b287f932be2004292841f0a02019c35d803d06360c8ca3b863b2eea170c47b8013019b1d245f892dc807b1c3469590392d3a1a9c1b1977511ee112a00cc8030ff2657c400849105f6109c19584410a0a0bfc18a803d0032032421d959b06ce0ffc26685011a560a6c81c86bb0b9e06240c2899127b2088c28983630b32112a00cc03d062a0bfc06485050882109c24888030ff22004390801908760c44ce88e09008756f46144019808607ec02187210a0a00f418a82ff0192124423788030ff2144c0ff850b0b9e006201ec2bb0ff2200c213844101be0c5417f8505092211bc1f5836709a213341328363007a06242218046807b1334268826501921fe402982312e96033401e8443037e568a06fd5850b9e037c2ce4043862a0bfc0c48d2b08de0cacca388012b7a1fe4064850506f6155c17d84911006657c9af86d300866814614911d0162465c8d686b1187609740f18cbb1a1a330a021c6d3048a597400980431f5e46ac812835d0c462f2a00cc1af341e0d8c25784e10da6111c00c465f8dae1b1c399464d8196126a2eec5450a9610722cbc64d0c6e011a298c63300bd00862b185dd0a62008209bc743018a1a849fa40e781ce04da277c49700aa04f427785968ca314943f2464798e6301c9cc8bd6808b666402245718ae2011213cc76704f102a63b380a880ff01fc022400f801e0112322d84b008900763b3801c8a0b14140224145828a01120fbc76703ed078e0f1804486e30dc4022463fb4f60112020c04100890cf619e8044807f00fc022463da4e601121b5c36b0089021604280448c731d9cd4c406980d20112166c2cd0089033e06780448c5f1d9caf845df8bbe011222ac455008916f62de80448b6716cc02246178ece1e9216fc2df0089088e111804484a30944022442188420112069c0d30089156e2ad80448aeb15d4022454f8a9e0112049c0930089049609280448003000402245538aa6011230ac9ef00891196232804489b313640224613936601122fbc66500890a26144804488e311c402245f38ece35fa2f5c7670c7d100e2018044834b069402245e3945a0112207c40f00891726cde80448b8f246c02245c58ece23aa2ddc771008911362268044887310e402245b18b8a011220ac4150089169eacc804480bb01740224337866e011202cc0590089041e08380448b2737f4022432d865a01121cbc39700890dde1bb80448b1f1d9cbf4458b8ece1aca2c4c767166d161e3b394ce8b0b1d9ca414577b3e601122b5c7670ed10e361c68044807b00f402243fd87fa01122aecd8300891566537804480f301e40224557af820112244c48900890c5e18b80448aa32b6c02242af855e01122a6d32d00891526b5a80448a8f667c0224541aca6011216dc2db008914ce36c80448a5364ac022451fb24a011228dd9230089145ec968044895f12bc022429985320112239c4730089145648f804489eb5e0c02244f1ac8a0112275d6770089139e3b3956a89bf500c02244c1a696011225dd425008912e69ea8044896b495c02244b1a81e0112254d3d30089127e372804489371d9c39c44938dba0112248c85d008911be433804488bb1e3402244538f160112228c789008911063c28044886f1e0c02244318f020112213c77d008910363bc804487db1d6402243db8eae01121e4c73700890dce39a804486b71bb4022433f8dd6011219dc7670ab90ce63b3833e866b0cd4022432b8f1e011218ac54d00890bfe2a3804485f7150402242e386760112163c55100890ad63cb804485231e44022428b8f320112141d8310dea0a0c6c08b330f9a4d7c20f8475139e21cca2c80bf16990a0e0ce921104f359cc022841f0dea11d44e7887304f227a459942798dea1c9c0019623169d09961ad831484c7191c76e42538f9a145a127c85f1909092e3f188c48453058c1954215882e093a103c41704290216042826481e71ca430940eb81e603aa092c2bf09bd01f603e81248407681439f41b190be1b0a0afc81b02bd06a691f88b282df187c1f641678fb217ca0a7c729244d03de0a184172ab9011607b8c55008a2f7c1638166808b053c647804502ce03dc109819d02de10349168c5482df059c02284c302de011431e80f70d7e204462a8b5b0ae6321c3a8842732b6318c2b2862534aa27444e78be725ea3204a1d846b188905be0b38045098618f435f816f18c62d6c2b985650f9a11020b7c0f718aa01140b384c30c6e207c2b3865b068262545ad4167981e06a40b38045340e1afccce816f17be4e642b941a9981e03dc62a86bf008a053c109863d0bea18dc33b853f191e318c62286253426336496b87c90e9a1d449ad82628327084c02f4045829e01140b3418b8c921202022c04514fa01140c587392831062e022873913ea0aa44df8649340901160a78c630e72) (ReplayFast.packedGroup 6 0x1224249841d101903d620b87db0426050c1b5862d042a4cea073c4872aaa1802071caa70a8d037e9b48eb6806300c43d340dd8e3e0af415c858c81a70f443ed880d019b0f441a680690e1262c42e3938a81770fcc27d8c60816f11bc2b840ab8936463a054ca0b1699027e1e484bb08c9026e069833f066d01ce0398765342261dcb5b4091880e08a202ec3353319012e61d845718bd007e00f91aa807705b4baa84990b5a559a00fc1fb0426007cd0281fb04025e442d180f50096409482e820f062e035c02e8203232600ec76481bb037e3ebc8bd8bcb29ee0d741b4800b22c500ee01d9025022201242d1808d0122467428591970ba233cc21e83fb01c10246046814d2f2a4694445800b115e458c0b58de080bb0ddc1fe85290aee017416b848524165eda025c49b235d007ebae81fb040203d481298eb041e012c2d585b5234a465c005801f095a3ca42858faf280e0a048ce857b0fb2572422488a50d5a1b8c11d893f235a15ac25286d48097100462e402b883e4d7a00bc0170053113c0d34017802e101450280290d8a04d43554029805200ac198833306de012c3ec8807005b609c24d402b80521f64062874309ce0244016800710120acc2f594bd09ee662420484c70055024601480c50e8604ccae7402d822e00a427384830096005c16582d5080a28143ec80c50e86203440382a50bd601bc24d863905a219dccc48409068e0b740db81ed03ce026c24b86cd07760864016404b802e00a4165815e805b139c24180b70202037440681bd02fe233405586ab09d204d414793728053024400b8405140a1c9423580c50e86012c15b80d50ebe0bac12a88d504661a540188029005a2b0c35e847d0d8a069c22784e90d3a248c4d1809b103610241d986b88137196c1e0404b8122005c2028a050136069c119844f0095026e3ec80c51cca2adc660849d13c6117c38f84e100aa04f4095812306c6166c67b80072f52002c11686e30555024600b8405017e1f6423580c50122399455b8cc113c6117c38f82b709c2015409e83c502460d8c54e859b078633dc480809f000e1b4c21d800b06161462048c091034d001e00385f509350246227801704661014502804b89d21aaa00bc0bf003215cc24d8016803b03141f1813d0332072a00cc7d908d603143e28019026e0b9c41c82a11019006600c87c5022e0314080801d0096072c0e981d510ad012e0628101003a11ac3a1813d09c20bbc1d4829f1db60ce200cc7c5022e206c3ec80c50b7e13840af40178452463a008c01700320044264800b0241006600b81dd0032040c005801100960e441d384330c5e456c82491f52266038c7ab404b802e00640c48dbb28ee5e2c02582130a72163a025c1dd019610ec3b2998c802f004400c80170cf200248ad85450a961074064864f25f2012c0fc8fb50a16036c13c832721aa47e482491df113241b2025c679031a5e2c3fe81e901764be4048804a802f004497c8019013603340d68017340a1f6402380030b8a0e8c1d383d3100e0c7452a80f9132206dc0b39319092d005e00880190136160400b81f90a16036c05490d520922254836998f22b5005e008809b0b02313c00c80cd25f207a400b80ff020a037c101994315ca176a06fcc4f008e06dcca19799077d005e19d8585002e06bcca140cd813600442a1853d01924be42c0853909ae566c21d80c509a6338c71980e71a21026e00892f9031a002425b809b0a8634ac06480cd0097012c21d40cd813612dc2a180c9083a063450b8009019a13ccc16881f07e20fac22140cd86ea0fc455b409b802212dc00c858b0b0e01d67ab812f1dcd012e15b99a480330c5417f80c90031010e0258049200d006626c8011018e0f6cacd843b003211742648fb5331a38fc2ac81b9095d006600880c7055e10ea008c41f1006006440f87130e3e1eec40d8239007a566c21d83af0086126c3398fb50332066c03a82a5002101d629f85dd0a9612ac3fc995f10021494a4a863500ea170c12e809b2b7a0c6c19180cc8137037c937404389560cac28299a5053649bc1848991091a09c41b2403d87aa0f4c1cc849b05fe0c540644019803200f41ea83d30732193201ec019007a59cc24d819d013500f600c864d036200643fc880110be15142ee809b2b3610ec289819b007a0c4402195be813715142a580c910be19cc7da84110a8a152c339809b1a5606140e3409b8136006429f85c30a8a152c06485dd10be19cc0d888010a4a107cade8fb5144a09e43a581e3021606d44e7857310e627a2085c52510be17742a2854b019214fc2e181e332be1d3c3fc83bd04ba31cc0858363068215cc6338be319161f340c141e38d86197c447411d897e138a04dc1b10032200c40081e306ce54ec33985450a961774064821b05420e0450b82ed08fe16642b686a3013610ec7da819b07120afc01e409b88fe1a8c339811d07d610b40fc88fb01360e8210dc801239d078e00c864d0ff2200433985450a96177429f80c9048a5a64236821b27760fe41f781c680eb6184bcc8074836300644018801340a173c0d8864d0f8234a20d8c8030b9e12142e5855f003268144009555083e5a5c0f1822303620d9a111c8030ff220042928813107e126c2a585dd0a7e0324122822283c7200c2e7848500326814400955532be149420f823106ce))) (q (ReplayFast.packedGroup 6 0x65bc8fc86490ef50066001801882171d0c06284d7163e2714393864f102a042c26295cf0196126c5fc8e3b1c7e0eac28583eb0a1e0194106853b08260ab48fc915b03321dacd43906c8217193c06580aa820b042c00181048217042c29c802a821726ec32796730936180c3938c5916be1f2c68b94eb0e9608d464284010d8a102c39e8cc528650416141874b033a193cb39849b0e4e09bc29c935f28fa00ac20f83411a1a2f8c5cb87cd13d208d41a586c513ea319a081c64f18261e745cb8c850f9a0d14340872b120a27144de898312e2040c24d81051916042c5af874b0562065c28689b7097a181401580c511fa2fe428791f8821726f498e89c512e20adc1978c67069626745f186fb31f504160b480252c6a00ac292844f29b1040e642860300261e74609872b172e0d143e6810316be65dc369851b0d4a00ac9ae8c6682071f641e4879d120a26f498e89c513061cac5cb87cd0c060fb419a82b701f20ad471f85a70bee1b1425e8699133a113c5b28c6681f3124407380a118262e5c1a287cd0f3a03544e38875137a491c98e89c5126a260c1e48335056e03e464280130e56040c36287ff0d361a64119844f05d219b404941038fb20adc19a83ed0a2a1494081861d08026814cd285e902fe2032081c57b0e56545c11f865d077205dc081802b26ba63342f096a72e2d040e15b833507da135c062851f156e216434a80e31dc503e619a83ed0972127c144844f0a4a5f8c1bb802a81ab534c642849f18461e74a898b968143188407c8621092211bc91e933f01aa30342118bdd0142024413e865681430f4408a80a081ab48f4248846f0aa2137c06a8477020604145e487ed0982121c60283090cde09f42b284050b72174c023410589be108c1978bd52cea1f242c98bda820748f4081809104fa1304338410397021f34b3a84c1180903e64e792d7039e00ac202851e81cf12442378c6906ae31cc32280e7180e02445c583450c8e137c63680f9267e029c20040f986ae1f344e889cf11de21ccaa59459120a3134015837918d5039e1ab851718d200ac07380f58b2631aa073ccf9137a48246038c730aea2f5c013840126b5030633f86d72c8e0d5a01cc02b0a56193c01c91ed028e5ffc32485f30b0102a634386851ade082c6c4406b81961b0a01fc3f328c20d5a01ac3f30baa0eda018c19f0c8632546784027882e009a015c0c7189200c426c803130e600c40ce8717006a039c3a48813007e00ac109806b083e10ac61e8591348a0f1c20289d1000631045e88b850392071c3f68a2b018205042b280bd187501ae9af8030805700fc38b8749006200ac61e88e3015100fe018819d01ea01ac01f80a881eb00c430e821300561044cf5862d187a00fc3db82650c4a30e461d85f526c228e2073c7cb027609b201ac031005600c401a8c390152084c208873d07260eb421f8374815330e400187170e4e00c4c398523187e30f45c28bd10f9a283a01ac035007f187438b87cb006200fc61e8d1d318e1014cbf8bd0807f187438b87cb006218843128c3b32e21f746628be504d22fa201ac7170f9600c43358591080a090461e4031807e00d40188c010e2e20fc10980a9187605843199a0718721f2c30a805f2ff211e4393942f0a16107c451818f0336529c0708573082e15a2054c0a91872657c07340a9806a657c05487eb007e00c46008717187a2d343128f77139e485c5648573082e081c1e6829901e902a601f8c010e2e1c9c0738c390006024405440e78e2e64ec61e403f81ce657c01f8c3b0c4a30f2073c103006200d46008717014e153c61d9a1732761fac2b28c3904a6000c2b9403f814e00c201ac03f083e00c41c88717006a30e407c8361069a0f449648c3b0fd6158461f85d519f6188c073810f04ed03e601a8c39180200fc21280310e2e2e1461f8b4d068a039c0538c3a81cf1f2c3f585610c46056201ac031007e107c073803501f21a9461d40f98062054438b827d1879039e0a88717069a0f44a7e92c9187a101413e8c3a807f00c401f80e7069a0f44a3840e78e2e300407380f8807f039c01f8c3b00621c5c08284ed187e310429b8c3c820b1c5c60080f9843e2e12073c61d007e30ec0188c3f0c42058422d82031872039c4fb92231935039e38b87cb2b061f749aa403f807e187431286230eb6326201fc717006200fc61c993b0fd6211c4e7887313a6260c600821f01ce2e640b1954a81cf30e42d18717069a0f44034841728e229dc1e79543193a08ccc2186c5047a039cc72403f8062168c01f800300d100fe38b8c01043e1fac42389cf10e6485c01f87a304da03e45cc800d0c5503e60188c01103a133c1ac8835031e05c459a403f8e2e300410f87eb187e59d45cc837d0682058cc15403197a2300438b803127322e12018cbd1006203e41c680f90062300421183490fda1f6c38b881318721f2c30a8c3b0ac200fc2c985c1188626ac3a689cf10961894081d95f187903e660084230fda1c5c96a87270006273c4ed8c388063300407c842306921fb438b803118721f2ccb886f90b2615846208c3b2b06130462140318286000c21187ed0e2e30fc2c9803118821f243958a0f2a5e30f430e82c081f330045e88717080a16a2013c2b707920cd4174824d2992009c19e845901f209ec2a3804503ea07bc6ba40f98fb6) (q (ReplayFast.packedGroup 6 0x4c842d0802118ce05ec2b280b117ce187434440218bea17346a98a38802b006c0038273057610440158749002a266c66c819d309a4d7cc6c82830c42107c00d800500562ab43ee8bd317aa19f45ec4015833a1044c6c82bb309a006ccaf802b17162f5c3e68020800f67ec00d995f000a068439e80070a460eb400a839300461f345c581050ae62e32011c01b32be00ac0108bd713366a04082861d17aa2f64d02815706bd00865568282802b00ac55f8bd300ce2ab427e40078fae1044002802b18b2001c1aa837f085219d40fb824900a9001e23483930e7a1f5c20883ad002a126c003843f042e13bc0d181c8802b10441d6801b172e1f3423483930e7a50cc36286db19161d1c00a843f042e68cc4d781cc802b006c393823518f9001600285230042084c002802b00361c9cb1189bd263a00a4c38818f097e53ac4e28935002a6314904864f0f9662640118a9518262d7c054850c8047084cc4c897100361c9cd4099b90d8a008c20f884131463014cac8b508047006c39384750fba1a2c606955518090016015801b0e4e588c4e28935002a00a4bf1844f097e0c7ca6089bd263a61c4c6685630046008400d87272c4627144b8864f0426001417980db00361c9c0978039013a1dcc36287491a52321201cc08d11ce249403082932dc63c6c78e88011e1d001600d87272c4627144b889bd241215ec0c78039009e084c0468935318a270c4a2864f0f9611d421d874b01e60f743b787730526244c443938f116e23040ca80050412043408883830b06174c2eb830f0cee2b3c85185dd254a3fb2027c213031e193c00d8727309e11d43a5877312264e3c4608209216100e6109841f309e0572014c023002a006c3939623137a48244e289710042657c63987490ee60c8c0148c5b0fd64b54109841f0072130cca3996532d21c6c025c26b02aa0e6201cc41f0d1e4d7c603402980361c9cb1189c5002a657c639802300421f2c0148c6d260a107c01c821302c250ba01cc5ed083e31cc38d8295033a67dc10981fd2516142c298402992e2006c393995f18e66444cdc402380361c9c0159623137a4824010995f0c3a53ac0148c72802b006c3939623137a4824010995f002a31cc011861d005318c41864023b2be00540158525003600842bd8023091e1d7462d82130cee174c1d89a6d18d61d7407894731b460a5cbfd80d1010d008ecaf80150a4a006c393802b2c46270c4a2802118da064c62d821331de19dc1a085d30bfa69b49dc867b18d6113c3fb87ff17661c1c385870d35c90056015852500361c9cb1189bd263a270c010881129d661c425f92070ac618740c780230052322cbed8193012a2a5430e8563128a008400d802b0f96319c10998ef0cee044c1f282210ba60f8400a40298c3a006c393802b2c46270c4a280210f9615ec24784870eba319cbe182130cee174c2ff867b34da160c127812901e251cc6d181c5052e297cbfd40238056006c393962329d618742b185251386251401087cb3502084c33b85d30afe113c02f804b0cf61ffc6944021803600ac3e5995f0e4e204424d96231c7627144e189bd126a25c498e802118d229c463e993b30e212fc2b181a90e9231740c7870518ea0ab4011852501d631dc3f482a3260a26b4604841f317d008e00d87272fc666e42278ade8043006c393802b2c46271c43a995f093614ac4168021007216242c580ff00e9008620094eb246a316a00dc06b0d86008c1f980290cfe68644e792f5003600ac0b999e7007d006e01183f300d61b0c014867f343227443f5856f06ae159400d800308d61aac39987af022d006e1ab802307e601ac36180290cfe68644e792f513a2253c4e988e113aa188c3f587490e461c441db85a502de267498b801b2486008423b839102921c0c25e852527ce1dfca8686f5064a09641804029821e084c03586c300460fcc08a864f0fd61d24391871127fa274c4e889cf126a25c44a792f50c6e609c015872927be12fc0d983b70bea194433b804f0ede0a4c3628a5500521bd407980631b1e053c1fb82f505ee1b3c8478f19034267ac967851105c1018e057806309425b8c08e402985260bcc06d83291ea23c6425380ed015d008e03586c30046107c9af80e5014e1cea011c06b0d861d24011867f0bda084c31985310a4a609c015872914aa0a7408486d72602274c4b8876f004a1b1439987d72c0d008e911835700d61b0c3a487230e22193c3108b45093669144b389d311c200a41db856324ba097c304802b012e192438180c50a72391c8d88ee90d9e134c21d95ad0166064437a89f7060a221c011825b0dad00a600186ab00e617a403586c3130625c4b24802b04961ccc3ba87d10051045e05f86ce80d720fc03541158c4a043ecaf835680e7032c36289f5093601cca2b87332a561b1c36b40738d8a1f642f480cb13ea526c24d86170d86000c087846332b6159c2f486d7022a1f64a7f814129361aac3189a77340e084c3809477070214c41a198950a1601cc37a411584ae05fc973410f8fb2032c36285e92936185c0018733118e1684363817f0d821b5a014c0290d31042e327849b23f100660658018815704bc131401980321014001801713d227144b88743018a11ac08281032b9e042c19040198006005c4f489bd241211ac082864f0032126c05581030c42) (ReplayFast.packedGroup 6 0x3172014c0c700522e3463e867f000600043228c09005a4e645ec402d80522e3400080030c8a30241a2819f05b600ac313867f02a2137c627921f18ee20bcca88c5c8053031c0009905033e1394014803100b500a6063867f0002000c0cf82db00561cbc63e802902a2137c627828d18ed00a6000990518122f641a4802933ce313a014c0c718fa067c2728c5d0fd619fc3e582f88003000c014819f0c860002014c0c7005200b41ee8a3d018e31f40018043139e4c042608c76808719fc001887315762e342c994d318e900e61e483db097612d418b85b2805f1f6c1e89395046e0332014c029005b001460440298052031c1ee8a3d000619fc62e8c6916aa1fac2b286250ea2212c4e889cf25ea485ca1d8ac900562e34142806918ea0a1c5ec4029818e31f2012c4c11819008eab092ab2851006e001851a8017000c1cb801b097201e424f846708c23ef40d5802300165dcc11280c50043295416a80210065008e00180790962035c20180c505aa00860cc81c28037000c17d8373003602641fe401b8006131417d800b2d2e18fa005c0032752493c00d84c5072e0bec00280c707b6002c2a8807f0b924f9c51481df03d61b4c06285bd1f7a070c03282d51bbe36846b48d3d0a4201b200dc4c505f62e0c1fe81f10b91002e401800980062014004828b054a178c0108e3f0ffa006c0c6800b0c7e00aca5080fd07360b5c794841903a20f4432591ed23f6472c86a91072092106c0778056801300840018e3f0ffa06340058805096e0024300915b0c9e0a641e983d705360a848fd91cb21aa192c29a80228037000c0c6800b100a008400d84b7001218048ad864f05320f4c1eb829b054247ec8e590d50bca176c011c0431f1612846e799028043000c0c684b30c02154c31e99148037000c40285e305be38fc2d84019858e0c1a00bc3571a462e2a00ac59903823352003c3f3040a0d5a002c4d90007000c29c8004800700142b780cb000a00b40658007002a006c00180170032273c4398abb0c1668f46264019800e31ccd2292d5260218743f58c6d005e316a00bc0cb000e31cc3a48015000a006c393841f0cc61a3c00b8019267e685c636931b18b500664e989cf269a21ccb178b8b2c6657849ca816104ae09d43628c5b0d6a31b200bc0a7080261a463440038196001c6398749002a006c39380030cc61a3caa28b8b068a58bc15b89c5138626f4014897124123134c7d8c6d0d061fa499f98ef1532187462d855f2471000e0018007019631cc00a801b1c06005c62687cb0032006c0038015019631cc0018e03002e31343e587490e4e55140488b8b141652bc4e58abb16a61fa415689a1268a31b200bc007002e316c00d860b3462196c1ca821f0c3a03ea001c007019631cc00a801b083e005c62d8021189a000c3059a310fb2159c4fa821f0c8e0aa41c783e90c3a08e2010c007002a032c639801b0e4e0084aa28091141610cc5a9402180361f2c20f80cb000e31cc00cd97117ad005e003801b000a1fac96a89d1139e2aec5c5860b050a55146268c6b05fa2f5a00ac00732be301a003c017002a00640038c088033006405f800480330d3c00280bf0036006400b8003000e3174c9d8c4e80330014b39808f002f001429c80150036005c0658c130c4259d432a810a802f006c3e587cd0c36300a00ac005304e032c24d800500361c9c00a8c7d0032313c00180171c7e267c2698b548033032c63e83dd00361c9cb11993b137a3174904864935222f6405389f7147a4c0463b40158196126c1ee8603000a006c00c80150f9668f44e289c312e2251401080230c3a100401c85250a7a150c02580cb0936013c017845919160e4c0128c84809f295426a81090232004a025c563089e15fc2e980888073180c06580230802187400d9a3d138a260c3e580050e86031424d84c509f254a42278c8b2c6a3214d6b846707260c22011c01b347a271c43a89c3128a1f2c0028743018a032c085864918ce693c91a844f11b5008600d9a3d137a48243e580cb32761884c9f84ff247a1db408583df0c9202ec5ea8c9516a10056065800500360054310810b0c92312cd4087c907162afa00cc0050036297400c4015800a006c62c800308d6040a003d827000b032c002995f0056006c3938811000e00546398a91152a316460984bf000602445cb87cd068a209c4e189bd263a0084633856528c2183cc4b8c7d031e322c10980a90a1a14bc5d14021802a001462c80070006006c609809100562e5c3e68727104e27142b389710c9212040118c8b093631f48379362802b001c002995f00361c9c00a8021189a2e2c6038647133e2d4c15b802980361c9cb1789bd241227144b8934d133e2d4c3a4843331f631b434187e9267e2a6430e845b18b616bcd1b98188043005400d8749000e00ac393899b19b218743108021180a2e2462e9399133e084c5ea8b510866626415b996530320664025815a8043006c3938005000e0054015874919b200844cd86210c3a1a940118b8d17b2016c6c640238bce084c0bc86770282152c05e4021970e300c6259399133e0db45e9401580361d24002995f0056000c20b8c4d13363364ce18c4b042629542f68531021217743844007b062148ccfd801517c600ac00d995f18e6001c6428b97000a316440899eb020a1f0c63e85f52872)))) (q (q (ReplayFast.packedGroup 6 0x1e001804d005600bc2e9995f00020f6c018880f00ce12d414883150192001a033c0030791001e324800700ad00c60018031086e000c19f835b00620c5402981651c7e087428185f70a1e141c184849f0c920f6c026802f0ba60004033806f0a82165c92982cf05a6441c7ab849522b63b9c04580b880cf000c01883150c920134015995f00ae0004232800780ea001a018c003067e0d6c184802f0ba600c2026c003005e174c00083730a9a0bec25a835b06126ae2017c02f32be0004033807f0102020c046804c813b000c2f88038811b000c4fb80a702c233141ed805706ae1aac36786f50dae18841a286830fd21a7c08d89d1080a345425d8a55076e128cbb38e2b090a122c12185490b660b74474938a809b020c033807f005e657c02b800106ae1aac38086210dfe0d0c1db856703161b5c34f804d13a1020e03383f28103019c32483f280ff01d403c83f280eb000c02d864500e901e666280a70131019e001806700db146c0154067b2be00ce1ab995f0006015c3f580010c461594a308963129e16e423b896713aa1544060402f805e00ca02cc061085d003e001800f09aa0c54d6b402f800660c402d802f00d100ce001800132be00cc1238038809b23d45b3403380060f6c1ab8057168a25444b386211c7e1f6c1f9803f0fd615942ae802b06e612a42a68473096a013415382c9018a014a011c9f5283202ec1ca4011800611bc0008023012e015c24f87ff0d8a013c724844f0022532c00280ae8023000c2378057093e013c3628e49089e1ffc2288431009669ac0158011098a13e406183168047000c23780011002124c24f87ff08a21034362802300ce188400280590e661b5c06086cf0e9a1fa44e989cf269a4bd44d489b108ee095c019806d076e158c3e78609327e12f4380807f2bc101b61b0876329f900ce001934d09261b5c24f87330ec21ffc2298451081a10c436287bd06820d341a883530e02435c37a80a5006652341db94cb020e111401584550e5a0ab44db4059800611bc00086210926127c2288059069a01e403694d3137a4824058923c80f3000c1a6846f0002041c01580b11a190166001846f0002200402c841729f9016600186210926127c02c806d98fe02d462840598006188424986c529a667a44de82332412016499f802b29d6314a033c00301ce0d5c6358c6d16a6510c5eb831929a501660018a6d00b1008e0018493093e1ffc229840d0d8a008c001846f000a01443b087330d561b5c06086cf0fa21fa44e989cf068a4d34c288267135226c41db83f308ee095c51c806701c61bd2033d4432cc21c02028c003000a11bc000862101f2010c99f89cf10e6073ca6980911815010e63f8b91181a049c5ac40238006039c1ab8c6b17162d4c395899f000a301a010c0030022488c01180210b9e1214108831700a6010c75b82030972004a010c0230422000c01181d709620dc4b2d84b90022488c18b802100a5008e00080230b01010e00183fd090a12c40088377158e165403c80208047000c00880012446183417d82ff062a1144b2d80530972008675b80128023008491180030042020c008802b004606240be81a7028a5a5c98385cc80636ae4000402380420004008802b0c92000c17d837307b60ff42588b3f02a610d405184db058a08ac15f822f2842018403680508023000c0108001019e008c30e85810c1a11440ab97ff0b6e142c406801103fd008e025809729d6015a010c08101060c24010995f0056000402b8047080a025c01885250c1a187401187a1013900c60018001011a015cbf1844f0972019c01880430c3e04c2033c4bf0e5e256ca608066811b015c4988935263a2714417808c818b0f6409f8417070900862b78003019e008426282fb06e60f6c0628e3507fa14740f580d10386105c00940d1827e004a010c00305f60f6c03c84b90512118416b8a550b76100c09c8020819f02040418308819b000c2fd80388197000c1b98003069a0f449c5861501ba105c19e927f08b2034a038c71f0586089c070861080df1c642ea86f080831fb406c401d87920adc93f8028803303140018417028661e400e801902020b8c03780710c6a0104a0d40c798b6343402e408780da01cc04b808700c6017c2b282f10fe60d2458b804e80e71cbc0018d0d0fd654bc60387c901ea1e5202dc73b00e6016a05fcec9025e3cf205ec52d295102ee00d800310020cfc24f880507a6059c184844d357101ae19b9946801b01b400681510c3a116c047400d80da1a940368151016603dc04c945100d6514c9ae87cd001901ae0358c0500ba1dec1308b508167190404b401f80060bfc10783150fb20c5c00f80111019007e001820f0796080400f80db09b201b2058c06d0006028439d40af818e040a054c0c701a900f6063803c813b031c0744099818e0392009c0c70025025e0638c72812b031c067408f818e1002046c0c70c0d021e063879c80eb031c3bf4073818e1372023c0c7008d01b606386d280d7031c4484067818e32e2032c0c71915018e0638be280c3031c21d405f818e304a02ec0c718cd016e06386c880af031c361404f818e3212025c0c718b1010e0638cb28063031c656402d818e2d7a014c3ed00b9000600080030aea031c0008003005219146048c6918fa19fc5ec9399171a164c0138c751432) (q (ReplayFast.packedGroup 5 0x17ec2e98019000a657c0048001001a07cc3ec801107920cb400582cd056e14941bb923b01b615d4cd283150056107c0208053001e211c00e8085052e1d044e989cf080a0154175980d126a485c05681c107ce167c381844f09c5002e001832d00060014006809932be002400081f3000e00441ed83770a2a00ac292865912e6343c904800b0dcd0066001800d003201a403a40198006001c000995f00220084004800d003200b4015802f020e0cac1bb402f800600840a180070002657c0088009001a0064016802b005e00c43bb83968063000c2fd8143082a0dbc08380c308122482017c00302861f9c9909a2331be037c20e84390612030c09681c4805b2d144b3803e8033657c0068356801f1ba410286ee801b00140018001003200ac006995f0012001c0478c5b01ce008c039800e80330034010995f005a00640488c06805b000c010800709e20034caf80090006039c5a98c07223631aa011c00301ce02ca006c00300da00040048d0d000a0084caf800100260032010c00332be0024000801b00560084047802d194a4b5c011945124264cfc3e387c918a614cc628402d80060004caf808f0042006c0158009000e313462d80e716a6523c3f596308047000431094ea8043657c000801b00560fcc01a80328027000c004800700020284073400ba3720002004c00300da000c00280570002657c04b80a9097e270c4de8945263a267402e800900961f2c2b18d17241a013c30e84b926f20082004c00332be025c25f800100ae001c00280a9137a4c744ce805d138623d44e2934d0022017c5e683bd0c9255541d286a5340a019423b848500c6051c0ab87f1023e0d241cf839d005a095c20f806a800f657c00480010046000c00480070002023c005851b0056001400680c7001e027c043400faac24d744de8097180e07945a9400b80060f6c0048e3f079200e4066851b095e0cd425a81410b3213d4bba4009800e00240058abf001e006c000808f000e00aca2c91f5137a4c742ec8ca52851003e004803123e9002e001800b0012003c1078038801f000400198310fb6103caa283db0842201c03d8315012a026c02c400b8006002400084210c9208440074009800a000c2e983db000e00040048abf079200e404e8165041e06040c68187011e002c86a90491faa00ac8bc8049006e51644e289c7269a21d432c85250a4e069430984eb2a1a004ca358042801302740018001011e00249d4924f23f2156c017803922f20d8409f81811faa24f48249203226500be001855b069a4e54427943d062e10cc53a8a6c800f657c0008057005e001c01881f323f100c62e980890001) (ReplayFast.packedGroup 4 0x3c0488007002600541a280190046005a00cc003001600240008621039e05d44e7933f09822d6200ac00900022e2c5998621039e273c27f400f801e002c2658003001600240008621039e273c99f8024801f000c00480070002058c6038621001e014460687e9267e683496b8c0309e200aa007c0030982002a006c16306ad002e001801500160064002995f0012000400681f3000e00843ec801101b6007420283c914aa0cd428d8575059a00a4015804100b614940078847131a1d044e78935301a485c1f38703003e024c30c84ef0751007e05681c133f2138a00ec003002a036c005801900421f641e48a55066a049415b801d09de5d0a00ac00b000a657c0048001001a07cc01080070022026400a80470006146c015802d23e246ac03081d303ba07641c8801f20d23d4c82280bd23d100b6108820f0af607540f081df03b641748d280bf204a06ec08885990076052c8cb401580060f6c002800d0132002ccaf8001000e00843ec8011002a00b4017806103ea203401e8515111a0b64055402f80060f6c23d8dff0a06143c17280be805b06fc0f081df017d0056001995f0012000400681f3000a146c01580990016001c01087d9002246ac71b8061101a00f41d383a307d2183400a97730ada0774238400b8006295401080070bf2))) (q (ReplayFast.packedGroup 3 0x17c42f7833704a201f414b991500ee0112006c003062a177a004c0030002001c005802704fe006c0018593082e295408488030bd2645459183128003002c007800100f201d2000c003002e005400380130022003c00580090982192435280a700021adc00686df121e1bda000c0030016130400487550002188442489d311c200641da86f324ba00ac1bb83030961006600080090c420d141db85630fa60fd436b4017802a001c0098011001e0d5c380800b0012000400c83bd179a005a00cc001001218844bc89d111ea1fb400586490e820e740a39a05002f1aac37f83b6802b003c3674013a446002a007c00b2446) (q (ReplayFast.packedGroup 1 0x24000800b000e13b4008800307a21f6c2848b23069a0e1c941880d179a1304065800d14ea4e2a006c0030bde17c419b8071001e003422c400f8006) (ReplayFast.packedGroup 0 0x180b7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38676 : (runProg 6 (evenMask 217) (s38676,get4 s38676 0) p38676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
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
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3096 124),Z7220,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4268,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1498,(R (R Z5509 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2290,(R Z6598 u64 64),Z2290,Z2290⟩⟩,⟨⟨(R u68 Z171 68),Z3355,Z7409,(R u68 Z171 68)⟩,⟨Z970,(R (R Z4452 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1790 u39 39),(R (R Z5639 u32 32) u96 96),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6768,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3585,Z7555,(R u68 Z377 68)⟩,⟨Z1151,Z4644,Z1151,Z1151⟩,⟨(R u103 Z2004 103),Z5994,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2732 53),Z6909,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3778,(R (R Z7750 u46 46) u110 110),(R u68 Z581 68)⟩,⟨Z1328,(R (R Z5327 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2158 u46 46),Z6318,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2896,(R (R Z7078 u46 46) u110 110),Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3158,Z7251,(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z4338,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1564,Z5558,Z1564,Z1564⟩,⟨Z2404,(R (R Z6660 u46 46) u110 110),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z212 65),Z3413,Z7438,(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),Z4482,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5689,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,Z6800,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z428 65),Z3637,Z7606,(R u65 Z428 65)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z6074,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2751 117),(R (R Z6955 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3827,Z7785,(R u78 Z631 78)⟩,⟨Z1367,Z5362,Z1367,Z1367⟩,⟨(R Z2188 u110 110),Z6368,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2917 57),Z7122,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3230,(R (R Z7283 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z890 u22 22),Z4392,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1680,(R (R Z5592 u32 32) u96 96),Z1680,Z1680⟩,⟨(R u103 Z2441 103),Z6702,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3470,(R (R Z7470 u46 46) u110 110),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 Z1064 117),Z4567,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5796,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2663 u123 123),Z6836,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z479 78),Z3696,(R (R Z7648 u46 46) u110 110),(R u78 Z479 78)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u103 Z2059 103),Z6142,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7012 u46 46) u110 110),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3875,Z7806,(R u78 Z695 78)⟩,⟨Z1397,Z5410,Z1397,Z1397⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u124 Z3301 124),(R (R Z7384 u46 46) u110 110),(R u4 Z155 4)⟩,⟨Z940,(R (R Z4435 u32 32) u96 96),Z940,Z940⟩,⟨Z1744,(R (R Z5620 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2485,Z6734,Z2485,Z2485⟩⟩,⟨⟨(R u4 Z339 4),Z3540,Z7506,(R u4 Z339 4)⟩,⟨(R u86 Z1120 86),Z4604,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z1946 u46 46),Z5837,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2700 124),Z6876,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u79 Z538 79),Z3735,Z7695,(R u79 Z538 79)⟩,⟨Z1288,Z5276,Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7047,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4201 u32 32) u96 96),(R Z7831 u64 64),(R u79 Z741 79)⟩,⟨Z1452,(R (R Z5441 u32 32) u96 96),Z1452,Z1452⟩,⟨(R Z2266 u60 60),Z6502,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2979 121),Z7190,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 (R Z3100 u123 123) 124),Z7227,(R u1 Z12 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4291,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R Z5514 u32 32) u96 96),(R (R (R Z1521 u14 14) u22 22) u32 32),(R (R (R Z1521 u14 14) u22 22) u32 32)⟩,⟨(R Z2316 u46 46),Z6610,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z175,Z3373,Z7416,Z175⟩,⟨(R u4 Z980 4),(R (R Z4461 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R (R Z5645 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6780,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3593,Z7567,Z387⟩,⟨Z1160,Z4652,Z1160,Z1160⟩,⟨(R u103 Z2009 103),Z6010,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2738 117),Z6932,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3786,(R (R Z7759 u46 46) u110 110),(R u68 Z589 68)⟩,⟨Z1337,(R (R Z5343 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2164,(R (R Z6333 u46 46) u110 110),Z2164,Z2164⟩,⟨Z2902,Z7084,Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3181 u46 46) u64 64),Z7265,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4354,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,Z5565,Z1590,Z1590⟩,⟨(R (R Z2427 u15 15) u39 39),(R (R Z6674 u46 46) u110 110),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z219 65),Z3420,Z7447,(R u65 Z219 65)⟩,⟨(R u68 Z1016 68),Z4492,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5704,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,Z6806,Z2610,Z2610⟩⟩,⟨⟨Z440,Z3645,Z7621,Z440⟩,⟨(R (R Z1203 u22 22) u32 32),Z4708,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2042,Z6094,Z2042,Z2042⟩,⟨(R u53 Z2756 53),(R (R Z6967 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3833,(R Z7790 u64 64),(R u79 Z639 79)⟩,⟨Z1373,Z5382,Z1373,Z1373⟩,⟨Z2195,Z6382,Z2195,Z2195⟩,⟨(R u57 Z2922 57),(R (R Z7133 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3235 u64 64),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z897 86),Z4419,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1700 65),(R (R Z5597 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6710 u64 64),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3477,Z7476,(R (R Z303 u15 15) u39 39)⟩,⟨(R u86 Z1103 86),Z4582,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1905 117),Z5806,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,(R (R Z6852 u46 46) u110 110),Z2669,Z2669⟩⟩,⟨⟨Z503,Z3713,(R (R Z7663 u46 46) u110 110),Z503⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2064 103),Z6162,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2808 53),(R (R Z7023 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3879,(R (R Z7813 u46 46) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5418 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2236 u123 123),(R Z6446 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2951 57),(R Z7162 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3314 u96 96),(R (R Z7392 u46 46) u110 110),(R u68 Z159 68)⟩,⟨Z947,(R (R Z4439 u32 32) u96 96),Z947,Z947⟩,⟨Z1752,(R (R Z5625 u32 32) u96 96),Z1752,Z1752⟩,⟨Z2489,Z6742,Z2489,Z2489⟩⟩,⟨⟨(R u4 Z346 4),Z3547,Z7516,(R u4 Z346 4)⟩,⟨(R u86 Z1124 86),Z4616,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1950 u46 46),Z5862,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2707 124),(R Z6882 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3741,(R (R Z7708 u46 46) u110 110),(R u4 Z551 4)⟩,⟨Z1300,Z5284,Z1300,Z1300⟩,⟨(R u121 Z2115 121),Z6260,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,(R Z7052 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z745 79),Z4222,(R (R Z7837 u46 46) u110 110),(R u79 Z745 79)⟩,⟨Z1470,Z5449,Z1470,Z1470⟩,⟨(R u124 Z2271 124),(R (R Z6518 u46 46) u110 110),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 Z3010 57),Z7196,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3110 53) 57),Z7232,(R u1 Z16 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4311,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5519 u32 32) u96 96),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2321,Z6630,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z186 1),Z3380,Z7421,(R u1 Z186 1)⟩,⟨(R u4 Z987 4),(R (R Z4465 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R (R Z5652 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2560,Z6785,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3603,Z7579,(R u1 Z398 1)⟩,⟨Z1166,Z4669,Z1166,Z1166⟩,⟨(R u103 Z2013 103),(R Z6028 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2742 117),Z6936,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z618,Z3793,Z7770,Z618⟩,⟨Z1341,(R (R Z5347 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2177,Z6338,Z2177,Z2177⟩,⟨Z2906,Z7093,Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3197,Z7270,(R u65 Z33 65)⟩,⟨Z859,(R (R Z4369 u32 32) u96 96),Z859,Z859⟩,⟨(R u79 Z1595 79),Z5572,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u103 Z2432 103),(R Z6686 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R Z250 u14 14),Z3427,(R (R Z7457 u46 46) u110 110),(R Z250 u14 14)⟩,⟨(R u53 Z1038 53),Z4510,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5777,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z6821,Z2623,Z2623⟩⟩,⟨⟨(R Z462 u14 14),Z3671,(R (R Z7628 u46 46) u110 110),(R Z462 u14 14)⟩,⟨(R u86 Z1209 86),Z4732,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2047,Z6110,Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z6980,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3840,(R Z7795 u64 64),(R u78 Z680 78)⟩,⟨Z1381,Z5395,Z1381,Z1381⟩,⟨Z2204,Z6402,Z2204,Z2204⟩,⟨(R u121 Z2931 121),(R Z7144 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3258 u123 123),Z7314,(R u68 (R u65 Z116 65) 68)⟩,⟨Z905,(R (R Z4423 u32 32) u96 96),Z905,Z905⟩,⟨Z1717,(R (R Z5611 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2459,Z6719,Z2459,Z2459⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3491,(R (R Z7483 u46 46) u110 110),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u86 Z1108 86),Z4588,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5813,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2679,Z6861,Z2679,Z2679⟩⟩,⟨⟨(R Z518 u15 15),Z3722,Z7671,(R Z518 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6182,Z2068,Z2068⟩,⟨(R u53 Z2821 53),Z7028,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z733 79),Z3883,Z7820,(R u79 Z733 79)⟩,⟨(R u124 Z1424 124),(R (R Z5431 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2241 u123 123),Z6470,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2955 57),(R (R Z7167 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3323,Z7398,(R u68 Z163 68)⟩,⟨Z956,(R (R Z4443 u32 32) u96 96),Z956,Z956⟩,⟨Z1762,(R (R Z5630 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2499,Z6749,Z2499,Z2499⟩⟩,⟨⟨(R u4 Z353 4),Z3570,Z7529,(R u4 Z353 4)⟩,⟨(R u86 Z1128 86),Z4624,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6889,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R (R Z7719 u46 46) u110 110),(R u4 Z560 4)⟩,⟨Z1313,Z5297,Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R (R Z6278 u46 46) u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),Z7069,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4252,(R (R Z7843 u46 46) u110 110),(R u79 Z749 79)⟩,⟨Z1475,Z5476,Z1475,Z1475⟩,⟨(R u124 Z2278 124),Z6542,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3014 57),(R Z7201 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3136 117) 121),Z7242,(R u65 Z21 65)⟩,⟨Z811,(R (R Z4318 u32 32) u96 96),Z811,Z811⟩,⟨(R u86 Z1544 86),Z5551,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2346 u110 110),Z6646,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z202 65),Z3386,Z7428,(R u65 Z202 65)⟩,⟨(R u68 Z1002 68),Z4474,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5680,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z6790,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3627,(R (R Z7593 u46 46) u110 110),(R u65 Z421 65)⟩,⟨Z1177,Z4676,Z1177,Z1177⟩,⟨(R u103 Z2024 103),Z6046,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2747 117),Z6943,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3803,(R Z7781 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1358,Z5355,Z1358,Z1358⟩,⟨(R Z2184 u110 110),Z6354,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2910,Z7112,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3207 u110 110),Z7278,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z885 u22 22),Z4374,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u79 Z1599 79),(R (R Z5588 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2437 79),(R (R Z6694 u46 46) u110 110),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u86 Z257 86),Z3443,Z7462,(R u86 Z257 86)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4560,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1863 68),Z5790,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z467 78),Z3689,Z7637,(R u78 Z467 78)⟩,⟨Z1218,Z5202,Z1218,Z1218⟩,⟨(R Z2055 u39 39),Z6130,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2784 117),Z6990,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3866,Z7801,(R u78 Z686 78)⟩,⟨(R Z1392 u123 123),Z5402,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2210,Z6416,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z7152,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u124 Z3291 124),(R Z7342 u64 64),(R u4 Z146 4)⟩,⟨Z922,(R (R Z4431 u32 32) u96 96),Z922,Z922⟩,⟨Z1734,(R (R Z5616 u32 32) u96 96),Z1734,Z1734⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6727 u46 46) u110 110),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u103 Z323 103),Z3501,Z7493,(R u103 Z323 103)⟩,⟨(R u86 Z1116 86),Z4596,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1925,Z5823,Z1925,Z1925⟩,⟨Z2693,Z6872,Z2693,Z2693⟩⟩,⟨⟨Z529,Z3729,(R (R Z7683 u46 46) u110 110),Z529⟩,⟨(R u121 Z1277 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,Z6214,Z2073,Z2073⟩,⟨(R u117 Z2836 117),(R Z7035 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z3922 u32 32) u96 96),Z7825,(R u79 Z737 79)⟩,⟨(R u124 Z1436 124),(R (R Z5436 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2247,(R Z6490 u64 64),Z2247,Z2247⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7172 u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3341,Z7403,(R u68 Z167 68)⟩,⟨Z966,(R (R Z4447 u32 32) u96 96),Z966,Z966⟩,⟨Z1773,(R (R Z5634 u32 32) u96 96),Z1773,Z1773⟩,⟨(R Z2503 u110 110),Z6758,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u68 Z367 68),Z3579,Z7546,(R u68 Z367 68)⟩,⟨Z1134,Z4632,Z1134,Z1134⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6899,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3762,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u4 Z566 4)⟩,⟨Z1320,Z5321,Z1320,Z1320⟩,⟨Z2131,Z6302,Z2131,Z2131⟩,⟨Z2890,Z7074,Z2890,Z2890⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4262 u32 32) u96 96),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u79 Z753 79)⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨(R u124 Z2282 124),Z6562,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3091 124),Z7209,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3097 124),Z7221,(R u1 Z8 1)⟩,⟨Z758,Z4274,Z758,Z758⟩,⟨Z1499,(R (R Z5511 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2295,(R Z6600 u64 64),Z2295,Z2295⟩⟩,⟨⟨(R u68 Z172 68),Z3357,(R Z7410 u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),(R (R Z4453 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1794,(R (R Z5641 u32 32) u96 96),Z1794,Z1794⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6773,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3586,(R Z7556 u64 64),(R u68 Z378 68)⟩,⟨Z1153,Z4646,Z1153,Z1153⟩,⟨(R u103 Z2005 103),Z5998,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3780,(R (R Z7755 u46 46) u110 110),(R u68 Z583 68)⟩,⟨Z1331,Z5331,Z1331,Z1331⟩,⟨(R Z2159 u46 46),Z6322,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2897,Z7080,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3176,(R (R Z7253 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z833,Z4342,Z833,Z833⟩,⟨Z1566,Z5559,Z1566,Z1566⟩,⟨Z2407,Z6662,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z213 65),Z3415,(R (R Z7440 u46 46) u110 110),(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),Z4484,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5693,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,(R (R Z6802 u46 46) u110 110),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z430 65),Z3641,(R (R Z7608 u46 46) u110 110),(R u65 Z430 65)⟩,⟨Z1182,Z4694,Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z6078,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2752 117),Z6957,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3828,(R Z7786 u64 64),(R u78 Z633 78)⟩,⟨Z1368,Z5376,Z1368,Z1368⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R (R Z7124 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3232 u64 64),Z7285,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z891 86),Z4402,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u65 Z1689 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6705 u64 64),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R u78 Z269 78),Z3471,Z7472,(R u78 Z269 78)⟩,⟨(R u117 Z1065 117),Z4570,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),Z5797,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2665 u123 123),Z6837,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z485 78),Z3707,(R (R Z7656 u46 46) u110 110),(R u78 Z485 78)⟩,⟨(R u57 Z1239 57),Z5217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2060 103),Z6146,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7016,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3876,Z7809,(R u78 Z699 78)⟩,⟨(R Z1415 u32 32),Z5411,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2220,(R (R Z6434 u46 46) u110 110),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z7159 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u124 Z3302 124),Z7386,(R u4 Z156 4)⟩,⟨Z941,(R (R Z4436 u32 32) u96 96),Z941,Z941⟩,⟨Z1746,(R (R Z5621 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2486,Z6736,Z2486,Z2486⟩⟩,⟨⟨(R u4 Z340 4),Z3543,(R (R Z7508 u46 46) u110 110),(R u4 Z340 4)⟩,⟨(R u86 Z1121 86),Z4606,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1947,Z5842,Z1947,Z1947⟩,⟨(R u124 Z2701 124),(R (R Z6878 u46 46) u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z543,Z3737,(R (R Z7701 u46 46) u110 110),Z543⟩,⟨Z1294,Z5279,Z1294,Z1294⟩,⟨(R u57 Z2089 57),Z6242,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),Z7048,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4202 u32 32) u96 96),(R Z7832 u64 64),(R u79 Z742 79)⟩,⟨Z1455,(R (R Z5442 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2267 u60 60),Z6506,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2980 121),Z7191,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 (R Z3101 u123 123) 124),Z7228,(R u1 Z13 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4298,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u86 Z1531 86),(R (R Z5515 u32 32) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2318 u46 46),(R (R Z6614 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3375,Z7417,(R u1 Z176 1)⟩,⟨(R u4 Z982 4),(R (R Z4462 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1802 103),(R (R Z5646 u32 32) u96 96),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6781,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3594,Z7572,(R u1 Z389 1)⟩,⟨Z1161,Z4656,Z1161,Z1161⟩,⟨(R u103 Z2010 103),(R (R Z6014 u46 46) u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2739 117),Z6933,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3787,(R (R Z7763 u46 46) u110 110),(R u68 Z590 68)⟩,⟨Z1338,(R (R Z5344 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2166,(R (R Z6334 u46 46) u110 110),Z2166,Z2166⟩,⟨Z2903,Z7087,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3182 u46 46) u64 64),Z7266,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4362,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1591 79),Z5568,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2428,(R (R Z6676 u46 46) u110 110),Z2428,Z2428⟩⟩,⟨⟨Z225,Z3422,(R (R Z7449 u46 46) u110 110),Z225⟩,⟨Z1018,Z4496,Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5707,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z6810,Z2611,Z2611⟩⟩,⟨⟨Z450,Z3647,(R Z7622 u64 64),Z450⟩,⟨(R (R Z1204 u22 22) u32 32),Z4718,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2044,(R Z6098 u64 64),Z2044,Z2044⟩,⟨(R u53 Z2758 53),Z6971,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3835,(R (R Z7791 u46 46) u110 110),(R u79 Z640 79)⟩,⟨Z1375,Z5383,Z1375,Z1375⟩,⟨Z2196,(R (R Z6386 u46 46) u110 110),Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z7135,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3237,(R Z7291 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,Z4420,Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u79 Z2446 79),Z6713,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R Z304 u39 39),Z3486,Z7477,(R Z304 u39 39)⟩,⟨(R u86 Z1104 86),Z4583,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1907 117),Z5807,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,(R Z6855 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z514 u15 15),Z3715,Z7665,(R Z514 u15 15)⟩,⟨(R u57 Z1250 57),Z5228,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u103 Z2065 103),(R Z6166 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2810 53),Z7025,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3880,(R (R (R Z7814 u46 46) u64 64) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5423,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2238 u123 123),Z6454,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z7163 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3317,(R (R Z7393 u46 46) u110 110),(R u68 Z160 68)⟩,⟨Z948,(R (R Z4440 u32 32) u96 96),Z948,Z948⟩,⟨Z1755,(R (R Z5626 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2490,(R (R Z6744 u46 46) u110 110),Z2490,Z2490⟩⟩,⟨⟨(R u4 Z347 4),Z3550,(R (R Z7518 u46 46) u110 110),(R u4 Z347 4)⟩,⟨(R u86 Z1125 86),Z4618,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,⟨(R u124 Z2709 124),(R Z6883 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3750,Z7710,(R u4 Z554 4)⟩,⟨Z1302,Z5286,Z1302,Z1302⟩,⟨(R u121 Z2117 121),Z6266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z7062,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z746 79),Z4224,(R (R Z7838 u46 46) u110 110),(R u79 Z746 79)⟩,⟨Z1472,Z5452,Z1472,Z1472⟩,⟨Z2272,Z6526,Z2272,Z2272⟩,⟨(R u57 Z3011 57),Z7197,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3116 53) 57),(R (R Z7234 u46 46) u110 110),(R u1 Z17 1)⟩,⟨(R u79 (R u78 Z788 78) 79),Z4312,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u86 Z1535 86),(R (R Z5520 u32 32) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2342 u110 110),Z6634,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u1 Z187 1),Z3382,(R Z7422 u64 64),(R u1 Z187 1)⟩,⟨(R u4 Z989 4),(R (R Z4466 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨Z2573,Z6786,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z404 1),Z3613,Z7582,(R u1 Z404 1)⟩,⟨Z1172,Z4670,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z6030,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2743 117),Z6938,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z619,Z3797,(R (R Z7772 u46 46) u110 110),Z619⟩,⟨Z1346,(R (R Z5348 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2178,Z6342,Z2178,Z2178⟩,⟨Z2907,Z7098,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3199,Z7272,(R u65 Z34 65)⟩,⟨Z864,(R (R Z4370 u32 32) u96 96),Z864,Z864⟩,⟨(R u79 Z1596 79),Z5573,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u79 Z2434 79),(R Z6688 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3428,Z7458,(R (R Z253 u14 14) u22 22)⟩,⟨(R u53 Z1041 53),Z4512,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),Z5778,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,Z6823,Z2634,Z2634⟩⟩,⟨⟨Z464,Z3674,(R (R (R Z7629 u46 46) u64 64) u110 110),Z464⟩,⟨(R u86 Z1211 86),(R (R Z5195 u32 32) u96 96),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2050,Z6114,Z2050,Z2050⟩,⟨(R u117 Z2781 117),(R Z6981 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3841,(R Z7796 u64 64),(R u78 Z681 78)⟩,⟨(R Z1389 u123 123),Z5396,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2206,Z6406,Z2206,Z2206⟩,⟨(R u121 Z2932 121),Z7146,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3259 u123 123),Z7318,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z908 86),(R (R Z4424 u32 32) u96 96),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1723,(R (R Z5612 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2461,Z6720,Z2461,Z2461⟩⟩,⟨⟨(R u103 Z317 103),Z3493,(R (R Z7484 u46 46) u110 110),(R u103 Z317 103)⟩,⟨(R u86 Z1110 86),Z4590,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1914 117),Z5816,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2690 u60 60),Z6867,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z523,Z3725,(R (R Z7674 u46 46) u110 110),Z523⟩,⟨(R u121 Z1271 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,Z6194,Z2070,Z2070⟩,⟨(R u117 Z2833 117),(R (R Z7031 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z734 79),Z3884,Z7821,(R u79 Z734 79)⟩,⟨(R u124 Z1429 124),(R (R Z5433 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨(R u57 Z2956 57),(R (R Z7168 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3331,Z7399,(R u68 Z164 68)⟩,⟨Z958,(R (R Z4444 u32 32) u96 96),Z958,Z958⟩,⟨Z1763,(R (R Z5631 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2500,Z6752,Z2500,Z2500⟩⟩,⟨⟨(R u68 Z361 68),Z3574,(R Z7538 u64 64),(R u68 Z361 68)⟩,⟨Z1129,Z4626,Z1129,Z1129⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z6890,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3758,Z7721,(R u4 Z561 4)⟩,⟨Z1315,Z5302,Z1315,Z1315⟩,⟨(R u121 Z2125 121),Z6282,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),Z7070,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),Z4254,(R (R Z7844 u46 46) u110 110),(R u79 Z750 79)⟩,⟨Z1476,Z5479,Z1476,Z1476⟩,⟨Z2279,Z6546,Z2279,Z2279⟩,⟨(R u57 Z3015 57),Z7203,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3142 117) 121),(R (R Z7244 u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z4320 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1545 78),Z5552,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2347,(R Z6650 u64 64),Z2347,Z2347⟩⟩,⟨⟨(R u65 Z206 65),Z3388,(R (R Z7430 u46 46) u110 110),(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),Z4476,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5682,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z6791,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3629,Z7597,(R u65 Z422 65)⟩,⟨Z1178,Z4678,Z1178,Z1178⟩,⟨(R u103 Z2025 103),Z6050,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2748 117),Z6944,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3806,Z7782,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1363,Z5356,Z1363,Z1363⟩,⟨(R Z2185 u110 110),Z6358,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2911,(R (R Z7114 u46 46) u110 110),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3208 u110 110),(R (R Z7279 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z887 u22 22),Z4376,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1601 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u103 Z2438 103),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3445,(R (R Z7464 u46 46) u110 110),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4562,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1864 68),Z5791,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2660 u123 123),Z6831,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z472 78),Z3690,(R (R Z7639 u46 46) u110 110),(R u78 Z472 78)⟩,⟨(R u86 Z1221 86),Z5206,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2056,Z6134,Z2056,Z2056⟩,⟨(R u117 Z2785 117),(R (R Z6997 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3868,(R Z7802 u64 64),(R u78 Z689 78)⟩,⟨(R Z1393 u123 123),Z5403,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z7153,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3293,(R (R Z7358 u46 46) u110 110),(R u4 Z152 4)⟩,⟨Z930,(R (R Z4432 u32 32) u96 96),Z930,Z930⟩,⟨Z1736,(R (R Z5617 u32 32) u96 96),Z1736,Z1736⟩,⟨(R (R Z2477 u46 46) u64 64),Z6729,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3505,Z7495,(R u103 (R u79 Z327 79) 103)⟩,⟨(R u86 Z1117 86),Z4598,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1936,Z5827,Z1936,Z1936⟩,⟨(R u124 Z2694 124),(R Z6873 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u79 Z531 79),Z3730,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u79 Z531 79)⟩,⟨(R u121 Z1279 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,(R (R Z6218 u46 46) u110 110),Z2076,Z2076⟩,⟨(R u117 Z2843 117),Z7038,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z738 79),Z4194,(R Z7826 u64 64),(R u79 Z738 79)⟩,⟨(R Z1441 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2249,Z6494,Z2249,Z2249⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7186,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3351,Z7404,(R u68 Z168 68)⟩,⟨Z967,(R (R Z4448 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1787 u39 39),(R (R Z5636 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2504 u110 110),(R (R Z6760 u46 46) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u68 Z371 68),Z3581,Z7550,(R u68 Z371 68)⟩,⟨Z1135,Z4634,Z1135,Z1135⟩,⟨(R Z1974 u110 110),Z5978,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2728 53),Z6902,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3763,(R (R Z7737 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1322,Z5322,Z1322,Z1322⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨Z2891,Z7075,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4263 u32 32) u96 96),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u79 Z754 79)⟩,⟨Z1495,Z5501,Z1495,Z1495⟩,⟨(R u124 Z2284 124),(R Z6566 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3092 124),(R (R Z7211 u46 46) u110 110),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3098 124),(R (R Z7223 u46 46) u110 110),(R u1 Z9 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4287,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1500,(R (R Z5512 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2310,Z6602,Z2310,Z2310⟩⟩,⟨⟨(R u68 Z173 68),Z3359,Z7412,(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R (R Z4454 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1796 103),(R (R Z5642 u32 32) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6777,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3589,(R (R Z7562 u46 46) u110 110),(R u68 Z379 68)⟩,⟨Z1155,Z4648,Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z6002,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2736 53),Z6911,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3782,Z7757,(R u68 Z586 68)⟩,⟨Z1335,(R (R Z5340 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2161 u46 46),Z6326,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2899,(R Z7081 u64 64),Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3179 u46 46) u64 64),(R (R Z7261 u46 46) u110 110),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4350,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,Z5562,Z1568,Z1568⟩,⟨Z2413,Z6666,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z214 65),Z3417,Z7442,(R u65 Z214 65)⟩,⟨(R u68 Z1013 68),Z4486,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5696,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z6803,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z431 65),Z3642,Z7616,(R u65 Z431 65)⟩,⟨Z1189,Z4704,Z1189,Z1189⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6959,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3829,(R (R Z7787 u46 46) u110 110),(R u78 Z635 78)⟩,⟨Z1370,Z5380,Z1370,Z1370⟩,⟨Z2190,Z6374,Z2190,Z2190⟩,⟨(R u57 Z2920 57),Z7126,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨Z88,(R Z3233 u64 64),(R (R Z7287 u46 46) u110 110),Z88⟩,⟨Z892,Z4414,Z892,Z892⟩,⟨(R u65 Z1692 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2443 79),(R Z6706 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3472,Z7474,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u117 Z1067 117),Z4572,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5798,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2666,(R (R Z6844 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨Z490,Z3710,Z7660,Z490⟩,⟨(R u57 Z1242 57),Z5218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2061 103),Z6150,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2806,(R (R Z7018 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3877,(R Z7811 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1416 u32 32) u60 60),Z5414,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨Z2222,Z6438,Z2222,Z2222⟩,⟨(R (R u121 Z2945 121) u123 123),Z7160,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3304,(R Z7387 u64 64),(R u4 Z157 4)⟩,⟨Z944,(R (R Z4437 u32 32) u96 96),Z944,Z944⟩,⟨Z1749,(R (R Z5623 u32 32) u96 96),Z1749,Z1749⟩,⟨Z2487,Z6737,Z2487,Z2487⟩⟩,⟨⟨(R u4 Z341 4),Z3545,Z7510,(R u4 Z341 4)⟩,⟨(R u86 Z1122 86),Z4614,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1948 u46 46),Z5853,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2703 124),(R (R Z6879 u46 46) u110 110),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z546,Z3738,(R Z7704 u64 64),Z546⟩,⟨Z1296,Z5281,Z1296,Z1296⟩,⟨(R u57 Z2095 57),Z6254,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7049 u46 46) u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4204 u32 32) u96 96),(R (R Z7833 u46 46) u110 110),(R u79 Z743 79)⟩,⟨Z1464,Z5447,Z1464,Z1464⟩,⟨(R Z2268 u60 60),Z6510,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z2981 121),Z7194,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 (R Z3102 u123 123) 124),Z7230,(R u1 Z14 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4309,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),(R (R Z5516 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2319 u46 46),Z6622,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3376,(R (R Z7419 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),(R (R Z4463 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1803 103),(R (R Z5648 u32 32) u96 96),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6782,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3595,(R (R Z7574 u46 46) u110 110),(R u1 Z392 1)⟩,⟨Z1163,Z4658,Z1163,Z1163⟩,⟨(R u103 Z2011 103),Z6018,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2740 117),Z6934,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3789,(R (R Z7764 u46 46) u110 110),(R u68 Z592 68)⟩,⟨Z1339,(R (R Z5345 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2171,(R (R Z6336 u46 46) u110 110),Z2171,Z2171⟩,⟨Z2904,Z7089,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3183 u46 46),Z7267,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4366,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1593 79),Z5570,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u103 Z2429 103),Z6678,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨Z228,Z3424,Z7455,Z228⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5760,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,Z6812,Z2613,Z2613⟩⟩,⟨⟨Z456,Z3649,Z7625,Z456⟩,⟨(R Z1207 u32 32),Z4730,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2045,(R Z6100 u64 64),Z2045,Z2045⟩,⟨(R u53 Z2759 53),Z6976,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3837,(R (R Z7792 u46 46) u110 110),(R u79 Z641 79)⟩,⟨Z1378,Z5389,Z1378,Z1378⟩,⟨Z2198,Z6390,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z7139,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3246,Z7301,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z901 86),(R (R Z4421 u32 32) u96 96),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1706,(R (R Z5609 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6714,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3488,(R (R Z7479 u46 46) u110 110),(R (R Z306 u15 15) u39 39)⟩,⟨(R u86 Z1105 86),Z4584,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5809,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2672,Z6857,Z2672,Z2672⟩⟩,⟨⟨(R Z515 u15 15),Z3718,Z7667,(R Z515 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u103 Z2066 103),Z6170,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2817 53),(R Z7026 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3881,Z7818,(R (R u78 Z704 78) u110 110)⟩,⟨Z1422,Z5424,Z1422,Z1422⟩,⟨(R Z2239 u123 123),Z6462,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2953 57),Z7165,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3319,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u68 Z161 68)⟩,⟨Z950,(R (R Z4441 u32 32) u96 96),Z950,Z950⟩,⟨Z1760,(R (R Z5627 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2497,Z6745,Z2497,Z2497⟩⟩,⟨⟨(R u4 Z351 4),Z3563,Z7520,(R u4 Z351 4)⟩,⟨(R u86 Z1126 86),Z4620,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1954,Z5871,Z1954,Z1954⟩,⟨(R u124 Z2710 124),Z6884,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3753,Z7712,(R u4 Z555 4)⟩,⟨Z1305,Z5290,Z1305,Z1305⟩,⟨(R u121 Z2119 121),Z6270,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,(R (R Z7064 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z747 79),Z4238,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u79 Z747 79)⟩,⟨Z1473,Z5471,Z1473,Z1473⟩,⟨(R u124 Z2274 124),Z6534,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3012 57),(R (R Z7198 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3122 53) 57),(R Z7237 u64 64),(R u1 Z18 1)⟩,⟨(R u78 Z797 78),Z4314,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1536 78),Z5528,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2344 u110 110),(R (R Z6638 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u1 Z192 1),Z3384,Z7423,(R u1 Z192 1)⟩,⟨(R u4 Z990 4),(R (R Z4467 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5671,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2575,Z6787,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z415 65),Z3620,Z7586,(R u65 Z415 65)⟩,⟨Z1173,Z4671,Z1173,Z1173⟩,⟨(R u103 Z2021 103),Z6034,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3799,(R Z7775 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1347,(R (R Z5350 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2182,(R Z6346 u64 64),Z2182,Z2182⟩,⟨Z2908,Z7101,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3205 u110 110),(R (R Z7274 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z873,(R (R Z4371 u32 32) u96 96),Z873,Z873⟩,⟨Z1597,Z5583,Z1597,Z1597⟩,⟨(R u103 Z2435 103),(R (R Z6690 u46 46) u110 110),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3430,(R Z7460 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u53 Z1043 53),Z4556,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z5782,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,(R (R Z6825 u46 46) u110 110),Z2635,Z2635⟩⟩,⟨⟨(R Z465 u14 14),Z3675,(R Z7631 u64 64),(R Z465 u14 14)⟩,⟨(R u86 Z1212 86),Z5196,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2052 u39 39),Z6118,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2782 117),Z6984,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3854,Z7797,(R u78 Z683 78)⟩,⟨(R Z1390 u123 123),Z5398,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R (R Z7148 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3260 u123 123),Z7337,(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R (R Z4429 u32 32) u96 96),Z914,Z914⟩,⟨Z1726,(R (R Z5613 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2463,Z6723,Z2463,Z2463⟩⟩,⟨⟨(R u79 Z321 79),Z3495,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u79 Z321 79)⟩,⟨(R u86 Z1113 86),Z4592,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1917 117),Z5817,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2691 u60 60),Z6869,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u79 Z525 79),Z3726,Z7676,(R u79 Z525 79)⟩,⟨(R u121 Z1274 121),(R (R Z5240 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,Z6206,Z2071,Z2071⟩,⟨(R u117 Z2834 117),(R (R Z7032 u46 46) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z735 79),Z3885,(R Z7822 u64 64),(R u79 Z735 79)⟩,⟨(R u124 Z1430 124),(R (R Z5434 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2243,(R (R Z6478 u46 46) u110 110),Z2243,Z2243⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3337,Z7400,(R u68 Z165 68)⟩,⟨Z961,(R (R Z4445 u32 32) u96 96),Z961,Z961⟩,⟨Z1764,(R (R Z5632 u32 32) u96 96),Z1764,Z1764⟩,⟨(R Z2501 u110 110),Z6753,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u68 Z365 68),Z3575,Z7540,(R u68 Z365 68)⟩,⟨Z1130,Z4628,Z1130,Z1130⟩,⟨(R Z1971 u110 110),Z5966,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2724 53),Z6895,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3759,(R (R Z7727 u46 46) u110 110),(R u4 Z563 4)⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2884 u64 64),Z7071,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z4258,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u79 Z751 79)⟩,⟨Z1479,Z5480,Z1479,Z1479⟩,⟨(R u124 Z2280 124),Z6550,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3089 124),Z7204,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3148 117) 121),Z7246,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4322,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5555,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2401,Z6654,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z207 65),Z3390,Z7432,(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),Z4478,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5687,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2583,(R Z6792 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z424 65),Z3633,(R (R Z7601 u46 46) u110 110),(R u65 Z424 65)⟩,⟨Z1179,Z4688,Z1179,Z1179⟩,⟨(R u103 Z2026 103),Z6054,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2749 117),(R Z6945 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3823,(R (R Z7783 u46 46) u110 110),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1364,Z5357,Z1364,Z1364⟩,⟨Z2186,Z6362,Z2186,Z2186⟩,⟨(R u57 Z2914 57),Z7116,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3209 u110 110),Z7281,(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,Z4382,Z888,Z888⟩,⟨(R u1 Z1663 1),(R (R Z5590 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2439,Z2439⟩⟩,⟨⟨(R u78 Z263 78),Z3446,Z7466,(R u78 Z263 78)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4564,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R Z2661 u123 123),Z6833,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u78 Z473 78),Z3691,Z7641,(R u78 Z473 78)⟩,⟨(R u86 Z1224 86),(R (R Z5209 u32 32) u96 96),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2057 103),Z6136,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7005 u46 46) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3873,Z7803,(R u78 Z690 78)⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2216,Z6422,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R (R Z7154 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u124 Z3295 124),(R (R Z7366 u46 46) u110 110),(R u4 Z153 4)⟩,⟨Z935,(R (R Z4433 u32 32) u96 96),Z935,Z935⟩,⟨Z1738,(R (R Z5618 u32 32) u96 96),Z1738,Z1738⟩,⟨(R (R Z2478 u46 46) u64 64),Z6731,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z334,Z3538,Z7501,Z334⟩,⟨(R u86 Z1118 86),Z4600,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R u124 Z2697 124),(R (R Z6874 u46 46) u110 110),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u79 Z532 79),Z3732,Z7691,(R u79 Z532 79)⟩,⟨(R u121 Z1280 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z6222,Z2082,Z2082⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7041,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z739 79),Z4198,(R (R Z7827 u46 46) u110 110),(R u79 Z739 79)⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2253,Z6498,Z2253,Z2253⟩,⟨(R u121 Z2977 121),Z7188,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3352,Z7405,(R u68 Z169 68)⟩,⟨Z968,(R (R Z4449 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1788 u39 39),(R (R Z5637 u32 32) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2506 u110 110),Z6762,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u68 Z372 68),Z3582,Z7552,(R u68 Z372 68)⟩,⟨Z1137,Z4636,Z1137,Z1137⟩,⟨(R Z1975 u110 110),Z5982,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),Z6904,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3775,Z7742,(R u68 Z577 68)⟩,⟨Z1325,Z5325,Z1325,Z1325⟩,⟨Z2151,Z6310,Z2151,Z2151⟩,⟨Z2893,Z7076,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4264 u32 32) u96 96),(R Z7852 u64 64),(R u79 Z755 79)⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨(R u124 Z2285 124),Z6578,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),Z7213,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R Z3099 u123 123) 124),(R Z7226 u64 64),(R u1 Z11 1)⟩,⟨(R (R Z780 u14 14) u15 15),Z4288,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1507,(R (R Z5513 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2313,Z6606,Z2313,Z2313⟩⟩,⟨⟨(R u68 Z174 68),Z3372,Z7415,(R u68 Z174 68)⟩,⟨(R u4 Z978 4),(R (R Z4456 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1797 103),(R (R Z5643 u32 32) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6779,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z384,Z3591,(R (R (R Z7563 u46 46) u64 64) u110 110),Z384⟩,⟨Z1157,Z4651,Z1157,Z1157⟩,⟨(R u103 Z2008 103),Z6006,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2737 117),(R (R Z6913 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3784,(R Z7758 u64 64),(R u68 Z587 68)⟩,⟨Z1336,(R (R Z5342 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2162 u46 46),Z6330,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2900,Z7083,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3180 u64 64),(R Z7264 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4352,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,Z5564,Z1571,Z1571⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6670 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z218 65),Z3418,(R Z7443 u64 64),(R u65 Z218 65)⟩,⟨(R u68 Z1015 68),Z4488,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5703,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,Z6804,Z2608,Z2608⟩⟩,⟨⟨Z436,Z3644,(R (R Z7619 u46 46) u110 110),Z436⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨Z2041,(R (R Z6086 u46 46) u110 110),Z2041,Z2041⟩,⟨(R u53 Z2755 53),Z6962,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3830,Z7788,(R u79 Z638 79)⟩,⟨Z1372,Z5381,Z1372,Z1372⟩,⟨Z2194,Z6378,Z2194,Z2194⟩,⟨(R u57 Z2921 57),(R Z7127 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3234 u64 64),(R (R Z7288 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z895 86),Z4418,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1694 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2444 103),(R Z6708 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z281,Z3475,(R (R Z7475 u46 46) u110 110),Z281⟩,⟨(R u117 Z1069 117),Z4574,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6846,Z2667,Z2667⟩⟩,⟨⟨Z493,Z3712,Z7661,Z493⟩,⟨(R u57 Z1244 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2062 103),(R (R Z6154 u46 46) u110 110),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2807 53),Z7022,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3878,(R (R Z7812 u46 46) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1418 u60 60),Z5417,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u124 Z3307 124),Z7390,(R u4 Z158 4)⟩,⟨Z945,(R (R Z4438 u32 32) u96 96),Z945,Z945⟩,⟨Z1750,(R (R Z5624 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2488,Z6740,Z2488,Z2488⟩⟩,⟨⟨(R u4 Z345 4),Z3546,Z7514,(R u4 Z345 4)⟩,⟨(R u86 Z1123 86),Z4615,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1949 u46 46),Z5855,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 Z2706 124),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3739,Z7706,(R u4 Z548 4)⟩,⟨Z1299,Z5283,Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z6258,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2859,Z7051,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z744 79),Z4214,Z7835,(R u79 Z744 79)⟩,⟨Z1469,Z5448,Z1469,Z1469⟩,⟨Z2269,Z6514,Z2269,Z2269⟩,⟨(R u121 Z2982 121),Z7195,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R Z3103 u123 123) 124),Z7231,(R u1 Z15 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4310,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1533,(R (R Z5517 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2320 u46 46),(R Z6626 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u1 Z181 1),Z3378,Z7420,(R u1 Z181 1)⟩,⟨(R u4 Z986 4),(R (R Z4464 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),(R (R Z5649 u32 32) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6783,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3596,Z7576,(R u1 Z395 1)⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨(R u103 Z2012 103),Z6022,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2741 117),Z6935,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z599,Z3792,(R (R (R Z7765 u46 46) u64 64) u110 110),Z599⟩,⟨Z1340,(R (R Z5346 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2176,Z6337,Z2176,Z2176⟩,⟨Z2905,(R (R Z7091 u46 46) u110 110),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u46 46) u64 64),(R (R Z7268 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4368,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,Z5571,Z1594,Z1594⟩,⟨(R u79 Z2431 79),Z6682,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3425,Z7456,(R (R Z249 u14 14) u22 22)⟩,⟨(R u53 Z1036 53),Z4508,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1854 68),Z5775,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2621,Z6818,Z2621,Z2621⟩⟩,⟨⟨(R Z461 u14 14),Z3651,(R (R Z7627 u46 46) u110 110),(R Z461 u14 14)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4731,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2046,Z6102,Z2046,Z2046⟩,⟨(R u53 Z2761 53),(R (R Z6978 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3839,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u78 Z679 78)⟩,⟨Z1379,Z5390,Z1379,Z1379⟩,⟨Z2200,Z6394,Z2200,Z2200⟩,⟨(R u57 Z2929 57),(R (R Z7141 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3247,Z7312,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z903 86),(R (R Z4422 u32 32) u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1712,(R (R Z5610 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2454,Z6716,Z2454,Z2454⟩⟩,⟨⟨(R u79 Z315 79),Z3489,Z7481,(R u79 Z315 79)⟩,⟨(R u86 Z1107 86),Z4586,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5810,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2678,(R (R Z6859 u46 46) u110 110),Z2678,Z2678⟩⟩,⟨⟨Z517,Z3719,(R (R Z7669 u46 46) u110 110),Z517⟩,⟨(R u121 Z1268 121),(R (R Z5237 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R (R Z7027 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z732 79),Z3882,(R (R Z7819 u46 46) u110 110),(R u79 Z732 79)⟩,⟨Z1423,Z5427,Z1423,Z1423⟩,⟨(R Z2240 u123 123),Z6466,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2954 57),(R Z7166 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3321,(R Z7397 u64 64),(R u68 Z162 68)⟩,⟨Z954,(R (R Z4442 u32 32) u96 96),Z954,Z954⟩,⟨Z1761,(R (R Z5628 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2498,Z6746,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z352 4),Z3566,(R (R Z7527 u46 46) u110 110),(R u4 Z352 4)⟩,⟨(R u86 Z1127 86),Z4622,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1962,Z5954,Z1962,Z1962⟩,⟨Z2715,Z6886,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z557 4),Z3754,(R (R Z7714 u46 46) u110 110),(R u4 Z557 4)⟩,⟨Z1311,Z5292,Z1311,Z1311⟩,⟨(R u121 Z2121 121),(R (R Z6277 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z7068,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4250,(R Z7842 u64 64),(R u79 Z748 79)⟩,⟨Z1474,Z5472,Z1474,Z1474⟩,⟨(R u124 Z2276 124),Z6538,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3013 57),Z7200,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3123 53) 57),Z7240,(R u65 Z20 65)⟩,⟨(R u78 Z799 78),(R (R Z4317 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5547,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2345 u110 110),Z6642,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u1 Z193 1),Z3385,Z7424,(R u1 Z193 1)⟩,⟨(R u68 Z999 68),(R (R Z4468 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5675,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2576,(R (R Z6789 u46 46) u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3621,(R Z7587 u64 64),(R u65 Z418 65)⟩,⟨Z1176,Z4674,Z1176,Z1176⟩,⟨(R u103 Z2022 103),Z6042,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2745 117),(R (R Z6942 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3801,(R (R Z7778 u46 46) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨Z1349,(R (R Z5351 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2183 u110 110),Z6350,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2909,Z7107,Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3206,Z7276,(R u4 (R u1 Z37 1) 4)⟩,⟨Z879,(R (R Z4372 u32 32) u96 96),Z879,Z879⟩,⟨(R u79 Z1598 79),Z5586,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6692 u46 46) u110 110),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨(R u78 Z256 78),Z3441,Z7461,(R u78 Z256 78)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4558,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1862 68),Z5788,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6827,Z2639,Z2639⟩⟩,⟨⟨(R Z466 u14 14),Z3677,(R Z7632 u64 64),(R Z466 u14 14)⟩,⟨Z1215,Z5199,Z1215,Z1215⟩,⟨(R Z2053 u39 39),Z6126,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6988 u46 46) u110 110),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3861,(R (R Z7799 u46 46) u110 110),(R u78 Z684 78)⟩,⟨(R Z1391 u123 123),Z5401,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2208,Z6414,Z2208,Z2208⟩,⟨(R u121 Z2934 121),Z7150,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3263 u123 123),(R (R Z7339 u46 46) u110 110),(R u4 Z144 4)⟩,⟨Z917,(R (R Z4430 u32 32) u96 96),Z917,Z917⟩,⟨Z1729,(R (R Z5615 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2472,Z6725,Z2472,Z2472⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3498,Z7492,(R u103 (R u79 Z322 79) 103)⟩,⟨(R u86 Z1114 86),Z4594,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1924,Z5819,Z1924,Z1924⟩,⟨(R Z2692 u60 60),(R (R Z6870 u46 46) u110 110),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u79 Z526 79),Z3727,(R (R Z7682 u46 46) u110 110),(R u79 Z526 79)⟩,⟨(R u121 Z1276 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,Z6210,Z2072,Z2072⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u79 Z736 79),Z3886,(R (R Z7823 u46 46) u110 110),(R u79 Z736 79)⟩,⟨(R u124 Z1435 124),(R (R Z5435 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2246,Z6486,Z2246,Z2246⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7171 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3339,Z7401,(R u68 Z166 68)⟩,⟨Z964,(R (R Z4446 u32 32) u96 96),Z964,Z964⟩,⟨Z1765,(R (R Z5633 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2502 u110 110),Z6756,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u68 Z366 68),Z3577,Z7544,(R u68 Z366 68)⟩,⟨Z1132,Z4630,Z1132,Z1132⟩,⟨(R Z1972 u110 110),Z5970,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2725 53),(R (R Z6897 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3760,(R (R Z7728 u46 46) u110 110),(R u4 Z564 4)⟩,⟨Z1319,(R (R Z5314 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z6298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2885 u64 64),Z7072,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4261 u32 32) u96 96),(R (R Z7849 u46 46) u110 110),(R u79 Z752 79)⟩,⟨Z1484,Z5493,Z1484,Z1484⟩,⟨Z2281,(R (R Z6554 u46 46) u110 110),Z2281,Z2281⟩,⟨(R u124 Z3090 124),Z7205,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3149 117) 121),(R Z7247 u64 64),(R u65 Z24 65)⟩,⟨(R u1 Z819 1),Z4334,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨Z2402,(R (R Z6658 u46 46) u110 110),Z2402,Z2402⟩⟩,⟨⟨(R u65 Z208 65),Z3412,Z7434,(R u65 Z208 65)⟩,⟨(R u68 Z1008 68),Z4480,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5688,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6798,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),Z3635,(R Z7604 u64 64),(R u65 Z427 65)⟩,⟨Z1180,Z4690,Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6062,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2750 117),Z6948,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3826,Z7784,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1365,Z5358,Z1365,Z1365⟩,⟨(R Z2187 u110 110),Z6366,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7117 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3211,(R Z7282 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z889 u22 22),Z4388,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u1 Z1677 1),(R (R Z5591 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u79 Z2440 79),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u86 Z264 86),Z3469,Z7468,(R u86 Z264 86)⟩,⟨(R u117 Z1062 117),Z4566,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5794,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,(R (R Z6835 u46 46) u110 110),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z478 78),Z3692,Z7646,(R u78 Z478 78)⟩,⟨(R Z1233 u96 96),Z5214,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2058 103),Z6138,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2787 117),Z7010,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3874,(R (R Z7804 u46 46) u110 110),(R u78 Z692 78)⟩,⟨Z1396,Z5407,Z1396,Z1396⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u121 Z2942 121),Z7156,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u124 Z3296 124),Z7371,(R u4 Z154 4)⟩,⟨Z938,(R (R Z4434 u32 32) u96 96),Z938,Z938⟩,⟨Z1743,(R (R Z5619 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2479 u64 64),Z6733,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3539,Z7504,(R u4 Z335 4)⟩,⟨(R u86 Z1119 86),Z4602,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1945 u46 46),Z5834,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2698,Z6875,Z2698,Z2698⟩⟩,⟨⟨Z535,Z3733,(R (R Z7693 u46 46) u110 110),Z535⟩,⟨Z1282,(R (R Z5246 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u117 Z2845 117),Z7042,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z740 79),Z4200,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u79 Z740 79)⟩,⟨Z1450,(R (R Z5439 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2264,Z6500,Z2264,Z2264⟩,⟨(R u121 Z2978 121),Z7189,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3353,(R (R Z7407 u46 46) u110 110),(R u68 Z170 68)⟩,⟨Z969,(R (R Z4450 u32 32) u96 96),Z969,Z969⟩,⟨Z1789,(R (R Z5638 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2507,Z6764,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z373 68),Z3583,(R (R Z7553 u46 46) u110 110),(R u68 Z373 68)⟩,⟨Z1146,Z4642,Z1146,Z1146⟩,⟨(R Z1976 u110 110),Z5990,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2731 53),Z6905,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3776,(R (R Z7744 u46 46) u110 110),(R u68 Z580 68)⟩,⟨Z1326,Z5326,Z1326,Z1326⟩,⟨(R Z2157 u46 46),Z6314,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2895,Z7077,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z756 79),Z4266,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1497,Z5508,Z1497,Z1497⟩,⟨(R u124 Z2287 124),(R (R Z6588 u46 46) u110 110),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3095 124),Z7218,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38676 ok38676)
