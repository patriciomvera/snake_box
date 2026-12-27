import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30631 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1026922976333217820) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 1022413881831981068) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 8117423157731438084116) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476787339) (lf 3539303) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 9298185920734395400222) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489772093574) (lf 1022420479841370138) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908965) (lf 103364831199292) (lf 1908965) (lf 1908965))) (node (node (lf 12147957909) (lf 981871589245796382) (lf 12147957909) (lf 12147957909)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 1022425978875985968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906513073)) (node (node (lf 51131384569869) (lf 1026938371710943318) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 9298086866831360507980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775721031) (lf 936836692819181580) (lf 52232775721031) (lf 52232775721031)) (lf 211114689265760))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1135024762163740700) (lf 1384489) (lf 1384489)) (node (lf 1144019321196232862) (lf 1022413881966198798) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690051161) (lf 7969849206241004863510) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 112159649513604) (lf 3252619) (lf 112159649513604) (lf 112159649513604)) (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 138001058627640) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 990906277968969808) (lf 1941707) (lf 1941707))) (node (node (lf 7896026205551489900678) (lf 95666437881902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996995749) (lf 9371972909123995729972) (lf 103915996995749) (lf 103915996995749)) (node (lf 113813078204559) (lf 1130517868296405052) (lf 113813078204559) (lf 113813078204559)) (lf 1859795)) (node (node (lf 88521357615255) (lf 139646903238752) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 8412679181188222074958) (lf 1548349) (lf 1548349)) (node (lf 1549291054346977352) (lf 7305766414088694906892) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3195149))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 13356277955) (lf 1022421578950361108) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 855768597904474138) (lf 1876069) (lf 1876069))) (node (node (lf 927828394254614662) (lf 3539327) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458762415) (lf 9372080991117006307372) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698537163) (lf 127558583844968) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 7969849220534656024624) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 927841587856785462) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930775) (lf 9371909859828724056118) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027448521) (lf 1022435875957178438) (lf 14027448521) (lf 14027448521)) (lf 1769656)) (node (node (lf 10805821592) (lf 783713199668314140) (lf 10805821592) (lf 10805821592)) (node (lf 33538661785629) (lf 1035945568885276758) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584825608357357895706) (lf 855771899660582926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162391))) (node (node (node (lf 1253509) (lf 3391835) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 9298077834343338311710) (lf 12550758563) (lf 12550758563)) (node (lf 15369576645) (lf 1022421579084578838) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 828759099197292592) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 119855693643804) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8043744282121173909550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793849541) (lf 1130504672680280102) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 882809986878046270) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073868939) (lf 1135019265209892940) (lf 120409073868939) (lf 120409073868939)) (node (lf 828762948696850582) (lf 8043744288718243676218) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564352197) (lf 124809334472796) (lf 14564352197) (lf 14564352197)) (lf 139105000063164)) (node (node (lf 55528894341157) (lf 927837185984806940) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 1144039658134208608) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605853) (lf 6789095454835348815892) (lf 68725718605853) (lf 68725718605853)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 112156629106716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 1022425976460066828) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689936415) (lf 720660612841160726) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 783720899605282860) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 972881983854805054) (lf 893027) (lf 893027))) (node (node (lf 84023517438318590189256710) (lf 1144001175697211422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 52232238784583) (lf 124806381682736) (lf 52232238784583) (lf 52232238784583)) (lf 1071986469257216176)) (node (node (lf 1302559) (lf 119855693693018) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 981896875395989580) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641372183) (lf 6493992581253686394892) (lf 52232641372183) (lf 52232641372183)) (lf 3326211))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1135026961187029020) (lf 7046766631) (lf 7046766631)) (node (lf 516157) (lf 1130506870092955662) (lf 516157) (lf 516157)) (node (lf 6510338137) (lf 747685509408800794) (lf 6510338137) (lf 6510338137))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 963864884700430380) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564335817) (lf 138001461280830) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 120957017243740) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 1135002772669693998) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 7896044233139708969014) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781587041621250719886) (lf 1044959920737026108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566565)) (node (node (lf 105014166282391) (lf 1035953267681312868) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389107771) (lf 9298140911126400680014) (lf 8389107771) (lf 8389107771)) (node (lf 1549291054346862616) (lf 891789698342109196) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3326221))) (node (node (node (lf 139271) (lf 3457359) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 810734800788160542) (lf 15637881001) (lf 15637881001)) (node (lf 14161633475) (lf 1022438071625023508) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 828752502127525924) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 95666437472284) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 819750796135940142) (lf 105015105872015) (lf 105015105872015)) (node (lf 8043708269824413548682) (lf 1022420480512458788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 846777891324133432) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 1135007170716205110) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 1135007169977778230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 138001997611078) (lf 6107619411) (lf 6107619411)) (lf 1024123)) (node (node (lf 1319064) (lf 981871586225405980) (lf 1319064) (lf 1319064)) (node (lf 103916399665325) (lf 9371972927815693402198) (lf 103916399665325) (lf 103916399665325)) (node (lf 121510733373595) (lf 8117315068041846112270) (lf 121510733373595) (lf 121510733373595)) (lf 3293463))) (node (node (node (lf 1646745) (lf 3539291) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 1022431474689376278) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 96767761432624) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 125353251864604) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 981880382721572910) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323589) (lf 1130507971215212582) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958095) (lf 936853182406590526) (lf 1958095) (lf 1958095))) (node (node (lf 981886983952621706) (lf 963883579015348302) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825655861) (lf 981886979791339578) (lf 3825655861) (lf 3825655861)) (node (lf 14161584277) (lf 6124958620587021942796) (lf 14161584277) (lf 14161584277)) (lf 8523735135)) (node (node (lf 99517145063587) (lf 837768490630152220) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228309023) (lf 9298194966416557129828) (lf 4228309023) (lf 4228309023)) (node (lf 68725718491165) (lf 846764700808478740) (lf 68725718491165) (lf 68725718491165)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 981897974504865820) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866527) (lf 124803965763596) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938719) (lf 855771900197453846) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 9371756731943835041836) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286981) (lf 1130524463084568602) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 936856485370658884) (lf 909355) (lf 909355))) (node (node (lf 118208171548823) (lf 94566926254124) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 8043744285419708792884) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 1130507972423172152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958563)) (node (node (lf 34636696870927) (lf 1144034161180262490) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276715) (lf 1035940071327137868) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 6494001588452941152268) (lf 118211661586583) (lf 118211661586583)) (lf 3383707))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 138546787385372) (lf 3825606697) (lf 3825606697)) (node (lf 4094107697) (lf 1130517865209397262) (lf 4094107697) (lf 4094107697)) (node (lf 6510321745) (lf 855771900465889306) (lf 6510321745) (lf 6510321745))) (node (node (lf 81605370651179753903570950) (lf 3506557) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 9371927868729675431980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 124808529707088) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 891802892481642532) (lf 2056395) (lf 2056395))) (node (node (lf 5973155865) (lf 927840488345157684) (lf 5973155865) (lf 5973155865)) (node (lf 846777897163571348) (lf 9371783759039157452854) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1712209) (lf 1022438074443595838) (lf 1712209) (lf 1712209)) (lf 8523800663)) (node (node (lf 105014032031887) (lf 1135033558861054054) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 1135020364117311566) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384921) (lf 6124985643284297842702) (lf 14564384921) (lf 14564384921)) (lf 3260687))) (node (node (node (lf 335889) (lf 3260753) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 8412535039611866890270) (lf 3959808043) (lf 3959808043)) (node (lf 55530505183301) (lf 124805308399638) (lf 55530505183301) (lf 55530505183301)) (node (lf 1044961022799544484) (lf 90170691665956) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5435957261) (lf 100064484048924) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 9371783754641110941742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140421) (lf 1022425978070679588) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 990893079400251448) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 102263507648570) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 9371981917422762115126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1022438075651555408) (lf 1728707) (lf 1728707)) (lf 2072827)) (node (node (lf 11476967587) (lf 810742494416699420) (lf 11476967587) (lf 11476967587)) (node (lf 103916332548268) (lf 1035947767908532314) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224362949183415074970) (lf 828740403070435342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473693))) (node (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 981871586628550686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768226848774) (lf 124804636852246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621353597059530792) (lf 972878685319921720) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1220629) (lf 138547391594524) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1144009971320225838) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323533) (lf 1022431475763118118) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 972886377472131142) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537051025429) (lf 113258758144078) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639129) (lf 1135009369001033786) (lf 12416639129) (lf 12416639129)) (node (lf 14832672917) (lf 6789068428839538032652) (lf 14832672917) (lf 14832672917)) (lf 140204511707326)) (node (node (lf 99517413531813) (lf 1144013269854748700) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 1022395190134030348) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 990879888884596756) (lf 16980353243) (lf 16980353243)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1144027563506122780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 124805308334094) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364418639) (lf 972865490509299734) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81000834017453136196747268) (lf 3391859) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936768500368374268044) (lf 837764095133827116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 137999850668070) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 936857584882286662) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118209782210711) (lf 1144008872278605868) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 981883681256456244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858300559) (lf 1130517868027969592) (lf 114912858300559) (lf 114912858300559)) (lf 111830139851395718072385586)) (node (node (lf 52228882882575) (lf 126452897726560) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 9371981929517390020684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118761685827734) (lf 7674638245168773726220) (lf 118761685827734) (lf 118761685827734)) (lf 3260681))) (node (node (node (lf 122887) (lf 3260743) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 1135033558256893980) (lf 11879653543) (lf 11879653543)) (node (lf 1441185969646010416) (lf 1022407285298987028) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876195) (lf 990879889287249946) (lf 1876195) (lf 1876195))) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 1144008871808598060) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980291) (lf 124809335013468) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 7969849215037097885734) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 14563877015) (lf 14563877015)) (node (lf 1499191) (lf 9298086854736732602422) (lf 1499191) (lf 1499191)) (node (lf 12396644407632502259728) (lf 1022425980218163268) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986667575)) (node (node (lf 855771900802187414) (lf 1144052852273938437) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8389107765) (lf 981902372954128470) (lf 8389107765) (lf 8389107765)) (node (lf 52233044189211) (lf 720658413281001486) (lf 52233044189211) (lf 52233044189211)) (lf 3195157))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 9297996769550045495326) (lf 11611234443) (lf 11611234443)) (node (lf 13758931139) (lf 1022413882503069718) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 855775199403425830) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 112159246352412) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 8043708253324154880046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 1044959919126413348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 8117459208518689669180) (lf 8523735143) (lf 8523735143))) (node (node (lf 102815008776331) (lf 1144016568860000314) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015642841239) (lf 7896134307331279798330) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 990910671921840216) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 8338730055520019054755) (lf 1035922479140667420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 9371972930014716657754) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057755) (lf 972855591146553358) (lf 68725987057755) (lf 68725987057755)) (lf 3178789))) (node (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 1026907583170740254) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023109831) (lf 1022407285701640218) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908967) (lf 855787294031331388) (lf 1908967) (lf 1908967))) (node (node (lf 10182728842672787832836) (lf 927828393583034398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 9372080992216517935150) (lf 12148170915) (lf 12148170915)) (node (lf 130306960629901) (lf 1022418282294476848) (lf 130306960629901) (lf 130306960629901)) (lf 16040927441)) (node (node (lf 51131384569883) (lf 1144027564110495822) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 120960373522580) (lf 792721504743063564) (lf 120960373522580) (lf 120960373522580)) (lf 8523849825)) (node (node (lf 8412490009117514285188) (lf 1135007169977434140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 124805308317708) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690034775) (lf 7010510426915794632724) (lf 53332690034775) (lf 53332690034775)) (lf 3522861))))) (node (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1135009369000722460) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 792710508485935116) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701911) (lf 855765299369590804) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 9371972897029367824414) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489704943750) (lf 1022421579353014298) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 882809991307231294) (lf 15638241481) (lf 15638241481))) (node (node (lf 810731505810817156) (lf 86870344859678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 7600896326860307644468) (lf 12550824099) (lf 12550824099)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15638077617)) (node (node (lf 10478164998020038606868) (lf 1135024762902249558) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178115550791936065562) (lf 9371873843126332932172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232775720983) (lf 972865489838211084) (lf 52232775720983) (lf 52232775720983)) (lf 3162371))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1144031961552699420) (lf 2751782949) (lf 2751782949)) (node (lf 1144019320927797406) (lf 1022418280012775438) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690051153) (lf 8117423158830949711894) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 9298086849239174463532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 124807187529788) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 114359947477072) (lf 1941675) (lf 1941675))) (node (node (lf 7896026205551422750854) (lf 95666572099630) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995733) (lf 9298194940028278063156) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532684431) (lf 1130522266342981692) (lf 131405532684431) (lf 131405532684431)) (lf 1859763)) (node (node (lf 88521357615247) (lf 139646433230855) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124085) (lf 9298122896727891165262) (lf 4094124085) (lf 4094124085)) (node (lf 12691792317210438467608) (lf 7969849200743446724620) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244301))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 6862972508620426952734) (lf 15637749925) (lf 15637749925)) (node (lf 13624713411) (lf 1022425976996937748) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 936833391197290522) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837190347636870) (lf 3211649) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403519221903) (lf 9371756733043346669614) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893197963) (lf 1022408385884373028) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 8117423173124600873008) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 100064484393014) (lf 14563942553) (lf 14563942553)) (node (lf 31339772698647) (lf 981884780768084022) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 1130522267014070342) (lf 14027432137) (lf 14027432137)) (lf 15571026104)) (node (node (lf 10805821592) (lf 819741997224149020) (lf 10805821592) (lf 10805821592)) (node (lf 68723570810925) (lf 1135024762163822678) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584816600607743361050) (lf 936836692953399310) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543))) (node (node (node (lf 1384581) (lf 3440987) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 7896134291938117009438) (lf 12550758539) (lf 12550758539)) (node (lf 15369609413) (lf 1130507970141470742) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166999238) (lf 846773497706807344) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14161191059) (lf 119855827861532) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 963865984212058158) (lf 97318524526761) (lf 97318524526761)) (node (lf 112713566560397) (lf 1022420480646676518) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 891817186132803646) (lf 7449731119) (lf 7449731119))) (node (node (lf 837756402512576650) (lf 1144026464464650316) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855785096552431766) (lf 963872581281824826) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564352149) (lf 138003474006108) (lf 14564352149) (lf 14564352149)) (lf 139104999932092)) (node (node (lf 88253503491431971867082756) (lf 95663954444316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 1135033558256894048) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057741) (lf 738678309751390228) (lf 68725987057741) (lf 68725987057741)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1135019264605519900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551866551) (lf 1022431474018287628) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701855) (lf 747685509140365334) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 9371729710346070769708) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286983) (lf 1130517866014703642) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 990896382364319806) (lf 893003) (lf 893003))) (node (node (lf 84023517546404981246148614) (lf 1144001175831429150) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 9371864822732938641460) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 1022420481854636088) (lf 44535523106831) (lf 44535523106831)) (lf 130857723101360)) (node (node (lf 17044242358287) (lf 119855827910746) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559963) (lf 9298140910026889052236) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215151174) (lf 6789140486433576091660) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1144034160575987740) (lf 3288670245) (lf 3288670245)) (node (lf 4228325425) (lf 1022421578547707918) (lf 4228325425) (lf 4228325425)) (node (lf 6510338129) (lf 792721505682587674) (lf 6510338129) (lf 6510338129))) (node (node (lf 43433863553039) (lf 3416479) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 9298122878036193493036) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638077641) (lf 124807724400708) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 1044956070567280732) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 8043618185729653817398) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071971074416656526) (lf 1130531062436134972) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389566517)) (node (node (lf 105014166282383) (lf 1135032459349426276) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 9371927887421373104206) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 936825694615896076) (lf 14564384969) (lf 14564384969)) (lf 3162383))) (node (node (node (lf 598023) (lf 3490127) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 9371756724247253647390) (lf 1400875) (lf 1400875)) (node (lf 8338874188302428700867) (lf 124804502634516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 846766900637040676) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473615) (lf 95666571690012) (lf 3288473615) (lf 3288473615)) (node (lf 131404458746023) (lf 9371765740242601426990) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 1130506871569350692) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 7969849224932702535736) (lf 1941677) (lf 1941677))) (node (node (lf 32437673631771) (lf 1144014369836744758) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104703966975552176150) (lf 1144014369366736950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107586627) (lf 1044959921408114758) (lf 6107586627) (lf 6107586627)) (lf 1040507)) (node (node (lf 1335331) (lf 86867861291036) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 9371981935014948159574) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020867820241098) (lf 747675609777618958) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326231))) (node (node (node (lf 1646761) (lf 3342685) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 8043744273325080887326) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 1130517865746268182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1044931881311469616) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 125353386082332) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409704) (lf 9371927869829187059758) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912724033677) (lf 1022424878693253158) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 8117540274411494113342) (lf 1958063) (lf 1958063))) (node (node (lf 981886983751221386) (lf 981897977390645326) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974313) (lf 9298140900131284402234) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832836805) (lf 6493893502061884063756) (lf 14832836805) (lf 14832836805)) (lf 8523604031)) (node (node (lf 99517413499043) (lf 98962489376796) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341879) (lf 9371981942711529554020) (lf 8523341879) (lf 8523341879)) (node (lf 12839366271999406604316) (lf 855771900063236116) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 113256140750876) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015642808479) (lf 1044959917515800588) (lf 105015642808479) (lf 105015642808479)) (node (lf 69825364451407) (lf 882793497961725974) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 819749696624312364) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 124804905287706) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 972885282389688388) (lf 811083) (lf 811083))) (node (node (lf 100615985488019) (lf 94567060471852) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 963869282746941492) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 1022424879901212728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974899)) (node (node (lf 52228882915343) (lf 125353251864672) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911276699) (lf 1135019264605683788) (lf 105015911276699) (lf 105015911276699)) (node (lf 118761685926086) (lf 7010510422517748121612) (lf 118761685926086) (lf 118761685926086)) (lf 3178761))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 139646433230876) (lf 7046832169) (lf 7046832169)) (node (lf 499769) (lf 124804099981326) (lf 499769) (lf 499769)) (node (lf 6510288977) (lf 882793498230161434) (lf 6510288977) (lf 6510288977))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 1026915279752134700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107537483) (lf 138002669240400) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 8117360117232259432486) (lf 2056363) (lf 2056363))) (node (node (lf 10268893333) (lf 981883683739484212) (lf 10268893333) (lf 10268893333)) (node (lf 828761849185206420) (lf 918834385984782390) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750412365) (lf 1130524465500487742) (lf 53331750412365) (lf 53331750412365)) (lf 8523800631)) (node (node (lf 105014031999119) (lf 1135033558995271782) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 1144027563506270286) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777865) (lf 6493920524759159963662) (lf 1777865) (lf 1777865)) (lf 3293455))) (node (node (node (lf 598033) (lf 3342673) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 9371765731446508404766) (lf 11745468587) (lf 11745468587)) (node (lf 11953832472922519257092) (lf 137999447932950) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1062975421309026468) (lf 792724804620124198) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5436219409) (lf 100064618266652) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8043699246124900122670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1022431475628900388) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 7969849227131725791292) (lf 16980484301) (lf 16980484301))) (node (node (lf 85232590831888008332066826) (lf 102263641866298) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 9372080996614564446262) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 124808529166416) (lf 1728659) (lf 1728659)) (lf 2089211)) (node (node (lf 12013838499) (lf 837764092583575580) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 1135026961187078234) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126020317460381850) (lf 7969849201842958352398) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490077))) (node (node (node (lf 1812045835) (lf 3424613) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 8412697169198452523038) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118211393167559) (lf 1044959918186889238) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621353596925313064) (lf 990893083829436472) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 29139004465171) (lf 138547525812252) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 9371972905825460846638) (lf 3959873587) (lf 3959873587)) (node (lf 130306960629957) (lf 1130517866820010022) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718415) (lf 972891875030270032) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129237069845) (lf 1135020364721520718) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 1144016568389992506) (lf 12416622761) (lf 12416622761)) (node (lf 120960776290500) (lf 720658413146783756) (lf 120960776290500) (lf 120960776290500)) (lf 17114808510)) (node (node (lf 125906229469349) (lf 837769590141796380) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576148527) (lf 1022398488668962828) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103053766861) (lf 87970863104020) (lf 139103053766861) (lf 139103053766861)) (lf 3440941)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 981902372551442460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860289795624386718) (lf 137999447867406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232641437727) (lf 990879889018814486) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 81000834017453136398098436) (lf 3424627) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 9297996777246626889772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 124806382223408) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 990900780410830918) (lf 1958125) (lf 1958125))) (node (node (lf 6715326495144419672198) (lf 1144008872412823596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447603) (lf 9371927873127721943092) (lf 103916265447603) (lf 103916265447603)) (node (lf 131405666967751) (lf 124806918553656) (lf 131405666967751) (lf 131405666967751)) (lf 2056419)) (node (node (lf 52231030431767) (lf 138547391594592) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150619963546) (lf 9372081008709192351820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118211594469526) (lf 8560081960708442816524) (lf 118211594469526) (lf 118211594469526)) (lf 3293449))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 1144040757645852700) (lf 12416524455) (lf 12416524455)) (node (lf 1597507) (lf 1022408384810631188) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 87971265757210) (lf 1892579) (lf 1892579))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 9371972904725949218860) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698520779) (lf 138003474546780) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 8117423167627042734118) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780629) (lf 1135006071204577332) (lf 10805780629) (lf 10805780629)) (node (lf 31339772796967) (lf 9371873831031705026614) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632368042000) (lf 1130517868833275972) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 15638143161)) (node (node (lf 855771900802187406) (lf 1144052852743716988) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4094009373) (lf 9298140915524447191126) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 720660612304289806) (lf 52232909905995) (lf 52232909905995)) (lf 3227925))) (node (node (node (lf 1253511) (lf 3227993) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 9371783745845017919518) (lf 11745452195) (lf 11745452195)) (node (lf 125907840311491) (lf 1022418280549646358) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 990883188224786470) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 113258757996572) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 927837187193028654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 1022413883576811558) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 8117540273311982485564) (lf 7449927759) (lf 7449927759))) (node (node (lf 120407194820747) (lf 1144016568994218042) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015642742935) (lf 927843784262795322) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 1022438076188426328) (lf 14698569923) (lf 14698569923)) (lf 8389369917)) (node (node (lf 1351717) (lf 1135001672419213340) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 9371981937213971415130) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555816989) (lf 720658413683654676) (lf 53332555816989) (lf 53332555816989)) (lf 3195173))) (node (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 1035914782559698974) (lf 97318390292645) (lf 97318390292645)) (node (lf 7896134315035445444742) (lf 1022408385213284378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 936852087324147772) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182836929063844724740) (lf 927828393717252126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 6863008549512073887796) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1022421580829409328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040927409)) (node (node (lf 33537050976269) (lf 981902375437156438) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 120960776175764) (lf 828750301762093068) (lf 120960776175764) (lf 120960776175764)) (lf 1040509)) (node (node (lf 8412526037914533249156) (lf 1144014369366392860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 1022407284762116108) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 6936768486617095995412) (lf 53332690034767) (lf 53332690034767)) (lf 3408175))))) (node (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1144016568389681180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332690001951) (lf 936830092662407188) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 9371981904228622581790) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646665) (lf 1130507970409906202) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 891817190561988670) (lf 1908937) (lf 1908937))) (node (node (lf 47832447049751) (lf 86870479077406) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 837768493180338228) (lf 12550824083) (lf 12550824083)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857723298000)) (node (node (lf 10478164998020038606860) (lf 1144031962022789206) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124557991190806554) (lf 963882476886474828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106488855) (lf 990879888347725836) (lf 48934106488855) (lf 48934106488855)) (lf 3195139))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 119853210615836) (lf 3288670247) (lf 3288670247)) (node (lf 9371806279240076607646) (lf 1130504671069667342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510338141) (lf 855766398881218582) (lf 6510338141) (lf 6510338141))) (node (node (lf 112161729912964) (lf 3187075) (lf 112161729912964) (lf 112161729912964)) (node (lf 1433647) (lf 9371873825534146887724) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 138001327063100) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 990910676015480920) (lf 1958115) (lf 1958115))) (node (node (lf 1253401) (lf 1026916381478387758) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 9371981916323250487348) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071971074416656582) (lf 1130524465366270012) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1728691)) (node (node (lf 105014166282395) (lf 139647037456480) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124077) (lf 9371909873022863589454) (lf 4094124077) (lf 4094124077)) (node (lf 1549291054346977304) (lf 8117423153333391573004) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3260685))) (node (node (node (lf 1368199) (lf 3408207) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 783713203023888414) (lf 12416589993) (lf 12416589993)) (node (lf 13624729795) (lf 1022431474555158548) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 747687708834709540) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 927837191354310790) (lf 86870478536732) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 96218744414351) (lf 6863008546213539004462) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698504387) (lf 1022413883442593828) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 855780692532379696) (lf 1941733) (lf 1941733))) (node (node (lf 14564139161) (lf 100064618610742) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 9371927874227233570870) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912791199944) (lf 1022438074980466758) (lf 114912791199944) (lf 114912791199944)) (lf 15571026104)) (node (node (lf 1319070) (lf 837756396002066460) (lf 1319070) (lf 1319070)) (node (lf 68723570810909) (lf 1144031961552781398) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825607806998102042) (lf 990879888481943566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927))) (node (node (node (lf 1646725) (lf 3473755) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 8043708244528061857822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412634141899923931268) (lf 1022425977131155478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999206) (lf 855780696961564720) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403111059) (lf 8926265372) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9298122879135705120814) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 1130506871703568422) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 7969930293024530235454) (lf 1958119) (lf 1958119))) (node (node (lf 981871590588432522) (lf 1144026464598868044) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855784546461073558) (lf 9298122885732774887482) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832787653) (lf 1044959922884509788) (lf 14832787653) (lf 14832787653)) (lf 1139548160517701820)) (node (node (lf 88255274378863047984037892) (lf 1144009971319816220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 1144040757645852768) (lf 8523341883) (lf 8523341883)) (node (lf 53332555702301) (lf 792721505279934484) (lf 53332555702301) (lf 53332555702301)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 96218610196643) (lf 1144026463994478620) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015911243935) (lf 1022435872064864268) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232909938767) (lf 828750302433181718) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42333143932939) (lf 3457387) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812916909) (lf 6862999537914772619308) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 104464342827070) (lf 892971) (lf 892971))) (node (node (lf 118207768879251) (lf 837764097751072812) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286629) (lf 9298086853637220974644) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784527) (lf 1130506872911527992) (lf 52232238784527) (lf 52232238784527)) (lf 130857454665904)) (node (node (lf 34636696870935) (lf 1135026961925505114) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 9371927886321861476428) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748119) (lf 6936714439023520940044) (lf 119311441748119) (lf 119311441748119)) (lf 3514795))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 125351037239324) (lf 3825541157) (lf 3825541157)) (node (lf 516153) (lf 1130507969604599822) (lf 516153) (lf 516153)) (node (lf 53332555800657) (lf 828750302701617178) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 9371909854331165917228) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638143177) (lf 124807858618438) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 127554087092318) (lf 1859787) (lf 1859787))) (node (node (lf 3825410069) (lf 1144009971924451374) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 837769592691966006) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074416623758) (lf 1022431477373730878) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7852564533)) (node (node (lf 87421577519247) (lf 1144039658604183652) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 1026933971449806926) (lf 33539064504349) (lf 33539064504349)) (node (lf 1777879) (lf 972854491634925580) (lf 1777879) (lf 1777879)) (lf 3211535))) (node (node (node (lf 598021) (lf 3178833) (lf 598021) (lf 598021)) (node (lf 3154485291) (lf 6863008537417445982238) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 855774099891798052) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5435957263) (lf 98964972404764) (lf 5435957263) (lf 5435957263)) (node (lf 131403384938639) (lf 8043618181331607306286) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 1022421580024102948) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 855785090578890808) (lf 16980484325) (lf 16980484325))) (node (node (lf 50029859676187) (lf 1144014369970962486) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730988573316399126) (lf 9371972910223507357750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761491) (lf 1022435876628267088) (lf 1761491) (lf 1761491)) (lf 1007707)) (node (node (lf 2617548835) (lf 1026907583170199580) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 9372081014206750490710) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126020867820241050) (lf 8117360104038119899150) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244315))) (node (node (node (lf 900812294652477572) (lf 3318163) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 33538393350157) (lf 963857188119035934) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 1022435872735952918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 846777895753318456) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 126452763508764) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1035923578652721198) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 1022425978204897318) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 972881979425620030) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043618172539877081226) (lf 981897977524863054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 14832836757) (lf 7010402336126691033100) (lf 14832836757) (lf 14832836757)) (lf 115457101795695841518534718)) (node (node (lf 125905692565667) (lf 1026919677798285340) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228243487) (lf 9372081021903331885156) (lf 4228243487) (lf 4228243487)) (node (lf 12839492374438441746460) (lf 936836693356052500) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1026933971449659420) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 1022399588314824718) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909873183) (lf 891800697216483350) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9297978762848117375020) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973352521) (lf 124805576917028) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 990899680899203140) (lf 811051) (lf 811051))) (node (node (lf 118208171532435) (lf 1135001673023848492) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 9298122882434240004148) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 1130512370469748792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 811059)) (node (node (lf 52231030431771) (lf 125353386082400) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015911211163) (lf 1144026463994642508) (lf 105015911211163) (lf 105015911211163)) (node (lf 118761685926038) (lf 7010555458514021908492) (lf 118761685926038) (lf 118761685926038)) (lf 3211529))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1135032458745249820) (lf 7046897705) (lf 7046897705)) (node (lf 499761) (lf 1022401787740766228) (lf 499761) (lf 499761)) (node (lf 827491) (lf 936836693758705690) (lf 827491) (lf 827491))) (node (node (lf 81605370723245044590043142) (lf 3359103) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510375) (lf 1035922479141093420) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107553867) (lf 124809066578008) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 792724800190939174) (lf 1663147) (lf 1663147))) (node (node (lf 10805780631) (lf 98964972765236) (lf 10805780631) (lf 10805780631)) (node (lf 846776247694688404) (lf 9371864823832450269238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 101553310987325458780586000) (lf 124807321206846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679)) (node (node (lf 7010483411371519295630) (lf 1144040758115811430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094074925) (lf 9371972923417646891086) (lf 4094074925) (lf 4094074925)) (node (lf 1777817) (lf 6936642382528994508814) (lf 1777817) (lf 1777817)) (lf 3326223))) (node (node (node (lf 598041) (lf 3424599) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 837756398552432670) (lf 11611234467) (lf 11611234467)) (node (lf 11953940561512800755716) (lf 1022408384944848918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 828753601639153702) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 102263507337244) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 918829987938271278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132458639373) (lf 1130517866685792292) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 8117423179721670639676) (lf 16980484269) (lf 16980484269))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 918836585008037946) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 138002668699728) (lf 14698602707) (lf 14698602707)) (lf 2056411)) (node (node (lf 11476983971) (lf 927836086473162780) (lf 11476983971) (lf 11476983971)) (node (lf 138551150198964) (lf 1144034160576036954) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 8117423154432903200782) (lf 1810525) (lf 1810525)) (lf 3522845))) (node (node (node (lf 1812062219) (lf 3457381) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 9298140884738121613342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007486189767) (lf 124805308432410) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 101165807943736) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004497941) (lf 139646903238684) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 9298194936729743179822) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1022438072832983078) (lf 121509793800333) (lf 121509793800333)) (lf 17114718383)) (node (node (lf 33537051025421) (lf 1135020364855738446) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 9371972912422530613306) (lf 12416622745) (lf 12416622745)) (node (lf 120960776290452) (lf 720660612170072076) (lf 120960776290452) (lf 120960776290452)) (lf 140204511707326)) (node (node (lf 125906229502117) (lf 963870381587218460) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 1022399588180606988) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 6494001592850987663380) (lf 16980353229) (lf 16980353229)) (lf 3457325)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 117654187327516) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298414) (lf 1022408384407977998) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364418591) (lf 87970997321750) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 112711552835723) (lf 3506547) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 9371783753541599313964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 138000521756720) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 108862389338182) (lf 1941731) (lf 1941731))) (node (node (lf 7895918115861830975622) (lf 810743599364210734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 1135006070466150452) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858267791) (lf 1022421581634715708) (lf 114912858267791) (lf 114912858267791)) (lf 2056403)) (node (node (lf 52231030431759) (lf 138547525812320) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224218816401005428890) (lf 8043744299713359953998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 8117396131735627300876) (lf 1777753) (lf 1777753)) (lf 3326217))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1144052852273938460) (lf 15637749927) (lf 15637749927)) (node (lf 4765294659) (lf 1022418280415428628) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 8117396139432208695322) (lf 1859779) (lf 1859779))) (node (node (lf 113811198828687) (lf 3473791) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 9298194935630231552044) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 15235022942) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 855775194974240806) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 12416393365) (lf 12416393365)) (node (lf 31339772796951) (lf 963870382258569270) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858317001) (lf 1130522266879852612) (lf 114912858317001) (lf 114912858317001)) (lf 1900760)) (node (node (lf 855771900802154638) (lf 1144052852273938439) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389107757) (lf 9371927891819419615318) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961290) (lf 747685508603494414) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277077))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 8043699237328807100446) (lf 12550791339) (lf 12550791339)) (node (lf 15369543875) (lf 1022420479572934678) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 91270203293734) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10134659219) (lf 117656670355484) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9298086850338686091310) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 1130500274633703462) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 972880879913992252) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073901723) (lf 981896877879017548) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552530086) (lf 9298086856935755857978) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698569875) (lf 124809066037336) (lf 14698569875) (lf 14698569875)) (lf 114852565098911132447113276)) (node (node (lf 55528894275619) (lf 1144008871808172060) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564735) (lf 9372081016405773746266) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 6936651393026784149524) (lf 68725718605901) (lf 68725718605901)) (lf 3227941))) (node (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 1134993975838244894) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486430125394151096454) (lf 1022413882771505178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 972880884343177276) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182836931263069331460) (lf 963857190736281630) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550856883) (lf 819754094670823476) (lf 12550856883) (lf 12550856883)) (node (lf 8117504253868195217548) (lf 1130507971886301232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040730801)) (node (node (lf 51129237020685) (lf 117656670437462) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 8043708269816829296716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1761367) (lf 846764700271607820) (lf 1761367) (lf 1761367)) (lf 1040481)) (node (node (lf 8412526040113556504708) (lf 981886979388424220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 1022408384273760268) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 7010555462912068419604) (lf 69825498701915) (lf 69825498701915)) (lf 3440943))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 981896874993221660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 1022421578413490188) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 972858889681436692) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 13624369291) (lf 3342697) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 9372080983420424912926) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1908905) (lf 936853186835775550) (lf 1908905) (lf 1908905))) (node (node (lf 84022336846697872777953286) (lf 1134993976442454046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 9297996781644673400884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 1130524464560963632) (lf 1695823) (lf 1695823)) (lf 130857723297968)) (node (node (lf 10478164998020038557708) (lf 1144031962157006934) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105016045559987) (lf 9371909871923351961676) (lf 105016045559987) (lf 105016045559987)) (node (lf 47834326425623) (lf 87970326233100) (lf 47834326425623) (lf 47834326425623)) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1026940568519524380) (lf 3825541159) (lf 3825541159)) (node (lf 4228358201) (lf 1022420479036063758) (lf 4228358201) (lf 4228358201)) (node (lf 53332690018385) (lf 972859989193064470) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 8043744281021662281772) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638012101) (lf 124807321747518) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 118757993988184) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 1135002772535476270) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 9372080995515052818484) (lf 103916265447589) (lf 103916265447589)) (node (lf 936862535504150670) (lf 124807186989116) (lf 936862535504150670) (lf 936862535504150670)) (lf 137454121795762)) (node (node (lf 88521357582479) (lf 1035953267547095140) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124061) (lf 981897974907617358) (lf 4094124061) (lf 4094124061)) (node (lf 1549287205854838808) (lf 855760901323079692) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293453))) (node (node (node (lf 1630343) (lf 3440975) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 9371729702649489375262) (lf 15637815465) (lf 15637815465)) (node (lf 14161600707) (lf 1022435872601735188) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 792723705108496420) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600842271574514024582) (lf 94567060045852) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 8043600166933097791534) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698504331) (lf 1022418281489170468) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 990888681353740336) (lf 2072813) (lf 2072813))) (node (node (lf 7969822190145161576596) (lf 1135007170581987382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855654) (lf 1035927976699232310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 124807858077766) (lf 1728595) (lf 1728595)) (lf 2056315)) (node (node (lf 10805821592) (lf 927828389891653660) (lf 10805821592) (lf 10805821592)) (node (lf 68723570745373) (lf 8486529212276024311894) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510733439131) (lf 87970460450830) (lf 121510733439131) (lf 121510733439131)) (lf 3277079))) (node (node (node (lf 1384601) (lf 3490139) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 927828391100006430) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 990888685782925360) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12013723795) (lf 9060483100) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 9371909855430677545006) (lf 11879702697) (lf 11879702697)) (node (lf 121510062301381) (lf 1022421580158320678) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 8117504245614475083838) (lf 2089199) (lf 2089199))) (node (node (lf 981886983952621714) (lf 963883578881130574) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 14832787605) (lf 720654015100207116) (lf 14832787605) (lf 14832787605)) (lf 2089087)) (node (node (lf 88255274414891845003001860) (lf 819754091852234780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 1144052852273938528) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057693) (lf 828750302298963988) (lf 68725987057693) (lf 68725987057693)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 963883575726948380) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866543) (lf 1022438071088152588) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 846764700942696470) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42333143965709) (lf 3506539) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 9297969755648862617644) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 1022438072027676698) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1044939577892864062) (lf 909387) (lf 909387))) (node (node (lf 100615985504407) (lf 963864887183458348) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538930286613) (lf 9371873829932193398836) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232104501263) (lf 1022421581366280248) (lf 52232104501263) (lf 52232104501263)) (lf 129757943038128)) (node (node (lf 52228882915351) (lf 1144034161046044762) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 1026932871938179148) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 738667311011233804) (lf 119311441649815) (lf 119311441649815)) (lf 3547567))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 126450683084828) (lf 7046766629) (lf 7046766629)) (node (lf 516145) (lf 1022431474152505358) (lf 516145) (lf 516145)) (node (lf 6510321753) (lf 846764701211131930) (lf 6510321753) (lf 6510321753))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 981879283209945132) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 138001998151750) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 855774095462613028) (lf 1859755) (lf 1859755))) (node (node (lf 5972893717) (lf 837768495797583924) (lf 5972893717) (lf 5972893717)) (node (lf 846777897163571364) (lf 9297996782744185028662) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1071970524325265550) (lf 1130517868430622782) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800679)) (node (node (lf 105014032031895) (lf 1144039658738401380) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860085) (lf 1035941170838765646) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384969) (lf 720657313769357326) (lf 14564384969) (lf 14564384969)) (lf 3244303))) (node (node (node (lf 204817) (lf 3244369) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 819742000042917918) (lf 3959791659) (lf 3959791659)) (node (lf 55530236715075) (lf 1022401787874983958) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062977070778040484) (lf 990882088713158692) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473613) (lf 98965106622492) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 837765194645454894) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 1022424878559035428) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 972878680890736696) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738724379) (lf 927843786880041018) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 9298194941127789690934) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794259) (lf 1130522267685158992) (lf 1794259) (lf 1794259)) (lf 1007675)) (node (node (lf 11208532131) (lf 1144001175226662940) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1026940568519573594) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126020867820175514) (lf 792711606051405838) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3375389))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 9371909846634584522782) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 1022438071759241238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 855785095008075832) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 126452897726492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1135002771931267118) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301325) (lf 1130512369261789222) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 990896377935134782) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 113258623926350) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639145) (lf 1035930175722487866) (lf 12416639145) (lf 12416639145)) (node (lf 14564237461) (lf 720657313635139596) (lf 14564237461) (lf 14564237461)) (lf 17114808558)) (node (node (lf 125906229436579) (lf 1135006070465789980) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 9372081023002843512934) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 972865490375082004) (lf 14832853197) (lf 14832853197)) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1135020364117164060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 1130485979371716622) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451359) (lf 936836693490270230) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 9371765739143089799212) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047094345) (lf 124805711134758) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 107762877710404) (lf 614443) (lf 614443))) (node (node (lf 118209782145171) (lf 1135001673158066220) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 9371909858729212428340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858300615) (lf 1022431476971077688) (lf 114912858300615) (lf 114912858300615)) (lf 679987)) (node (node (lf 34636696838159) (lf 126452763508832) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029098) (lf 9371972922318135263308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 7231916387398939181068) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 1144039658134208540) (lf 11342766245) (lf 11342766245)) (node (lf 466993) (lf 124805308383252) (lf 466993) (lf 466993)) (node (lf 843875) (lf 972865490777735194) (lf 843875) (lf 843875))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155307) (lf 1135001672419639340) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893214411) (lf 138003206111320) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 8117414160427787976742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163456660) (lf 927841585239539766) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12396644407632502292496) (lf 1044959920871243838) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798647)) (node (node (lf 720663361889681550) (lf 1144040758250029158) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094074909) (lf 9372081009808703979598) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 7010429358823966933006) (lf 1794139) (lf 1794139)) (lf 3178773))) (node (node (node (lf 598057) (lf 3178841) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 8412553054010376405022) (lf 12550774955) (lf 12550774955)) (node (lf 13490495683) (lf 1130494776001740822) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 846768000148668454) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 102263641554972) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 9371864819434403758126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 124805576376356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 855787289602146364) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407194820755) (lf 1135009369739460666) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 1130531063778312272) (lf 14430134467) (lf 14430134467)) (lf 2056379)) (node (node (lf 12013854883) (lf 94564442800156) (lf 12013854883) (lf 12013854883)) (node (lf 138551150198956) (lf 9298185953719744233562) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555817037) (lf 855762000834707470) (lf 53332555817037) (lf 53332555817037)) (lf 3522847))) (node (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 9371927861033094037534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211393151171) (lf 137999447965722) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257893) (lf 1044936279357980728) (lf 15638257893) (lf 15638257893))) (node (node (lf 83417800140907063963435012) (lf 139647037456412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 9371981913024715604014) (lf 12550840499) (lf 12550840499)) (node (lf 130305886822541) (lf 1044959919260631078) (lf 130305886822541) (lf 130305886822541)) (lf 16040714415)) (node (node (lf 51129237069837) (lf 1144027563976278094) (lf 51129237069837) (lf 51129237069837)) (node (lf 833265998702641304) (lf 9298194943326812946490) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118761350267028) (lf 6789095450437302304780) (lf 118761350267028) (lf 118761350267028)) (lf 140204511707326)) (node (node (lf 6641602578041397330052) (lf 100062001020956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 1022401787203895308) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297944780) (lf 6936723450620822208532) (lf 138553297944780) (lf 138553297944780)) (lf 3506477)))) (node (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1035945568885194780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298398) (lf 1130494775464869902) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364353055) (lf 8117414151631694954518) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 94567463469188) (lf 3539315) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709976289488486540) (lf 918828888426643500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270279) (lf 124806919094328) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 972891879459455056) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 837765197128482862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 1144013269855109172) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405666967695) (lf 1130512370738184252) (lf 131405666967695) (lf 131405666967695)) (lf 2056371)) (node (node (lf 10551960982613777399830) (lf 139646433230853) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 963883576398102606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348809) (lf 8117414146134136815628) (lf 53332287348809) (lf 53332287348809)) (lf 3178765))) (node (node (node (lf 581639) (lf 3375437) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 774706003769131038) (lf 11879653541) (lf 11879653541)) (node (lf 5570617411) (lf 1022420479438716948) (lf 5570617411) (lf 5570617411)) (node (lf 1859747) (lf 8117423161029972967450) (lf 1859747) (lf 1859747))) (node (node (lf 783713206178758790) (lf 3506559) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015240155279) (lf 9371981911925203976236) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198019) (lf 16845635678) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 972868785286086694) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 1144013270459334708) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930791) (lf 8486466144289054965814) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448525) (lf 1022431477910601798) (lf 14027448525) (lf 14027448525)) (lf 1900728)) (node (node (lf 855771350710796430) (lf 1144052852877934716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 1026938369496318038) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 846764700405825550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293461))) (node (node (node (lf 1646727) (lf 3359067) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 918821191845249054) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 1130506870629826582) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 1044926383753330726) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 117656804573212) (lf 10403094675) (lf 10403094675)) (node (lf 3288719405) (lf 9371873826633658515502) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1022418281623388198) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 990895278423507004) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073868947) (lf 112159112298572) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530070) (lf 9371873833230728282170) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832836819) (lf 138003205570648) (lf 14832836819) (lf 14832836819)) (lf 139105000063196)) (node (node (lf 55528357437477) (lf 819750793317302300) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341815) (lf 1135032458745249888) (lf 4228341815) (lf 4228341815)) (node (lf 51133398229021) (lf 720660612706942996) (lf 51133398229021) (lf 51133398229021)) (lf 3260709))) (node (node (node (lf 10403045515) (lf 3506535) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 1144001175227203614) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 1022418280818081818) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 990895282852692028) (lf 15638257833) (lf 15638257833))) (node (node (lf 12147925139) (lf 981871589111578654) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 9297978767246163886132) (lf 12282388643) (lf 12282388643)) (node (lf 8707800064226900869260) (lf 1022424879364341808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906709713)) (node (node (lf 51131384569877) (lf 117656804655190) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 927853679867445324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106587207) (lf 855771899526365196) (lf 48934106587207) (lf 48934106587207)) (lf 1024097)) (node (node (lf 8412526040113757855876) (lf 102261024309276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638307647519) (lf 792710506875322380) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332690034719) (lf 8117396136133673811988) (lf 53332690034719) (lf 53332690034719)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p30631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c5bd864105ca01b45608375074a0f4c0ff8b27199707846655037a02a1c0c34390330ea640dc4df902f17ce1d4c3aa8bdd0d621a9c65f85fb0bf22edc5e685250b623d3280ec76d203a25d23d0c8a70f4140e681c860f130601b281cc98d00d940de80a868720661df42da899d00d940be0a1806ca02b40cc3a986a70e0e1cfc8178245202a40d403689bf0efa267281ac7531376266e3be899aa02b1d4c80a90238ef6406e3bf89a0a02b1cfc122902f00da34ae3a98a358ef61dfc4d24917840633a2486d0330e361a9c80a901b146a1a04383864d0e7e193c122803700da3d6c48b86a70e36199402387530eae2434695892f8ef626da486c3bd07720ea448681f5125d245e353871b0cca011c3ab89b312ae34ac1d283a3122e07d449d4d2b9a56339432b8d1e946b40cc3538a35204609143438706a0671a9c3428705206312a439e5023a036408a51ad01b0e7e1a1c3429022875f0ebc51a501ba05e1a0480d502f8e7a051439f502d8ef640b24cac993132a01b280ad0152037406c3bd8753205b1dfc5f05023a0361d4c81147958fb61e52815cf11102540a60228f3304320dc40088f5a8f3301643cc885ca04f14ec812c85b1142213a811c77b135d408635986a71eb601b480fc04105b51f7645087dc935f26b44d7806ca02b1c6c35387570d024054383864f050e0f4a80ec8bd1ffe3fd2433c5ad0b2905a6398860f0a9216fc433886f104622fc1c086910ed9059e0b4801b02cd406e3a98bed0efa2f7a80cc6131745405e14583d6a02b1c6c340873f064e193a809c2e520231bac16b500f870220942e2500d8456078a805c3bf1cfd402618283031f592096412882b10d11dc63a986ed0ee13e363aa8f8c90ab228c42a4ef78a9e3bda425c86f1095401e2549005828a09140364f318e9e053c2ef8f30a00720ac4125001902e3ffe44a887c9f231d3c1fb8f909ffb3c944544ffb8e9e0f7c7c84ff98a9217e42de4f998c6e3e627fbc6ad0e4217427fac4690cb13fce36387609fe3179436180911e453fbe29f85289f63129c0364f038976153c2f785d09dfb1d5c77e839d1e060c0c1828fb09fdb1e6402c4efd8eae1ad413082631df91e463c887ee9fd71b243824fe98dd61c2a7f3c88d0d313f96373876e9fc71b2c2608fc29fc31bac1694faf8eae1c9418183051f5e174a7efc25d0d6d3f767d686b69fb702f42954fd98e4a15d27ebc757081e1bd43bb485f916e217a7eac06903851dd637387749fa704147124fd181ca048a7c9c75705fa3e4a7e7c75705fa10241cc4fcd8aa2154c0134fcb8eae10443bb4fc9848e0baa7e3c75708221dca7e2c11906c9083610682da9f871ba435b4fc1898612fc013465d8c6e19727dfc4b71f45105620a87709f7b08f411b864e9f7718ec31f821891131e4444486989f731a64158888b11561fea7dbc75d0d3222a445b88889f6b210c43787f68f1b1e344334fb3915621827d8c4c71f5f13140134fad897a12e4013478b8f1621827d5c02302c91126043844901da009a7d4cf9b11753e9e31e863f004d210644a88409f4b05540ac80269f471b5c7af4fa1817a097420682d69f3f04641af48018e4a166a3c7c78f10013e163a58f849f3b1ff47cdc8a310f53e66234865c9f2f054471d4f85849a0fbc16f876d1f0a0ac27cac69910ca22544464f9388120e5a78fcf1f0ed93e46179837c9f1f155408c859a9f1b17c43af4f8b8b7a135c42f88b7107d3e262aa859a9f0f217c45b88a88fff22543ff4f858ffe225445e479991261e627c1c3010e4e03a41af4f81888211f27bfc035046e073c0fd4f7d86aa0dda7bdc04504720aec10b409f80620a2c04f40e381c603843934f7985ee0e5a7bbc6eb014a027c364807d04be1ada7bac2f506bd3dce01982f50602040a7b8c03504a6074434081f89edf1c942c94e6b9ede398411a8e6a9edf08c41198e769edb00cc09e806c8cc318ec33086b69ed7073c0fc4f69808e111425b847a9ecf0114129825504313d9631c863d08c93d8e742848d1d1d3d8624d849d09f53d7e3ab82570d6d3916112822b1c893d76018829509e2028a7adc045047601b27acc0df02053d5e20d86f5083d3d5606f813d02053d4e3aa8f3b01423d4612986d71e9f12ec35b4f4d808e12840364f4b81da153c0b24f498ea61c9a7a3c2911e753d1619a83769e87037c19581029e833cec0508f3f8dae0a6a79ec38b02c53cee018809e8fb7229c3ed4f37846e3cda79cc141038d3cde02281cf04353cd615d8f33808a08e410e4835914a20d2798c3830e2e170a797c7510d9a1d82796c4ab00d91a26344875d11521e4440d889706fa1a5438c46898d121a3438c837d1136228c40f4f2b84ee1a5c26c4f298dee14ba793c15702b6009a792c8b710351e2e3c588b89e4714cc25884d69df73bec2e94f2188ee009a13bc6c304ed3c7e78983808c9318d439686bd0c913c7617b83349e3718e43264f19894a1cf20cfc105033d3c2e3aa8f0a9e2f07d478ac63908c6194a789c8b91e2322ac40e4277812209da787c2f106f919260f086489e1b1eac452884c9e1713042aa85d29e131a6445c88ab11153c1e1798382916b22dc45a4f05877602446be4f038ba21c941ce4f0187763bfe04881849dfb174477dc55b0aba009a77cc44509053bde2f885ca9deb180425884690a21) (ReplayFast.packedGroup 6 0x1b943324847854e266c7f289ba903b093415845bb8c7216ea3a3c87b1146211a2ddc6810c990a9e1539035054e1dec3a9901a8a6f16b42c942bb912a21d2153c2a720664054353870b121a20743a385bb0c820aec3438941196619e43a987570ef61dfc29b842d08523284652806d026e0dd41b88c5307a60b948148c99068a2d2a29bc77f03121a1c4a087530eae32a455e873b00da04dc1b88c53184a107401d8c1b054a033405a8f0d0a6d14e620982ea857716ec81990150d0e1a9c153870b121a20743a389410ea61c7c3ab877b0efe14e4654892f083e10843a082bb00da1eae09c83608a731a1c4a08cb30cf21d543a98757085a10a46508ca50e7632dc24a8cdd1836033429c884d114a1eac6708a5b0322319a670c03907c60f8405a4cdd8eaa1d4c3ab806d026e0dd41b88c5307a60b9481480bf193201fc1a28c7714a62d140a88b30995f1d4c3ab82bf0841319e0b38c7698bf0fec6974c578db21962612c7530eae0afc20e45378a7214dc24a8489091e132c6a18d3d088211923cbc8a10f2e01623cac0590f2a078a60bc2bb043124be591841e8b7740cc4869015103a0a9c3a385bb0d0e141c33c892f0901250681788770e8124be38e8c170e82222c2ca45bb921a405440e82a70e8e1a1c81985bb12821d0443b892f184930a642b87c1914a1f02612c877196525063438940982f16c40364941a05e32cc817892f8a1232fa2ddc90d202a207415387470d0e40cc2dd902f195d16ee153890d202a20743a3868720661c743a085bb0b2e222e09b806c8b77141c2dd4877828201b23a3c6a70e521ae433c866b0c6a1d4c3a3871d0d62010c02080470a52222c1d089410e76165c612892f0db6305c39a8ff510ee22dc43888a90c8a1d742268c1f8baa15ca44cc8ab11321c6260bc77b130d250635880410d4e011c294804500861d4c38f8361204225046358c1718ce142c60f49418d62010435380470a522504612c753183f1dec4bc4941928201140208c25068633cc2858c1e984b34642858c249283011c0228d15068633ba445c6b100821a9c0238529008a010c38f888b06c2315c6908d0d1852339468f8c5f0686142c4a04c5787521d4c3ab8c5691171d4c3ab873b11160ea462bc77b12b5222e38e8043008e165c35880410d4e14a46908d231852347c62f850b0b0a25a2153c90d103a4054343866b20661c0c1538d2b0e821ca435c86350e8e1c740368f6d028215dc2ba844d0baa191443988a3115a1d7421a8c9c8f73229c3dc45bb9276352219ec80710da1eca153c73b0e0619e4343866b0e521ae431a87530e8e1c7c35986a70b5a16d403680430082011480c82d506c23e44810892f0dba1cdc101865b183e338466e8c5710f221ec15682a7067a22ac451888b113222ec34c87190a9216ec3b68986a04325143bc894ca03b0104023852ea0331d543a9898b0ef226427c8c92d0ef2248a799c0d70211332e2348be492771d4c49d8b7796ee17e42fd85fd17492dde5bb8bb30c1a2f125bbc60f0c262e7a49dc7550ea624ec5ea8b15974e18645dc493b8eaa1d4c43e8929977a18045d5487d8c06181c5ce481da02a19e4343866b121a40cc3aa87530e8e1c7c35986a7103a21f43a0893b12522af63a085b500d92a3e09c811a931b2f9c5e9860f1785252623f852e925318d40218041008a26344df89b305aa0d8436c872f125225244ce82030bfa2c5432d493b8ea61c7c3ab83dd127601b409c835f151d21f680a8687206621f449d8abd16470dc40364aff87ca0f8457c4abd8ea61d5c547caa316f6255e1ef8b5292770f743a9871f0eae010c02289bf12ae0d941fb8948922f0bc41798afe902b228c40a487da02a1cec353881d0e1619e4343890d2066245c02d8141027a04dc1b8887d1646086c012893b0c821c7429f84650aed24ee43e8b2319520b2449d4983876e0eec547493b8e3a1acc353887d05aa086c012847d0b262af248bc73b0c6a1d543a987470e3a1acc353875700da3d347ad8043008226344df89571366165c16a86d90e5e260c48b860f0a920db43b6893b11760bc45b2c72d1137228c44d8718901722ac405485b9142216a59cc8a50f552c8e3a9871d0d661a9c3ab82d505a6107c05e8595157b32fc3aa875312ea2f745db860d179925d64ba9019177525d63078619175121f63a9875710f9207680a86790d0e19ac48690330ea61d5c38190370e8240ec4ba8375028204dc1b88aa3103a0b9443ec41d195120763ab8aa30c820bac0ff881d10f92a8e1f283eb165d207665482bf103921f63ab83d3157a2ddc43e8b22903b18d43a3871d0d621a9c3ab85950a5620745514b159f521db2551c75707a62d9458a8aab10fb0e8c665481d8e5e1b64799876d117a22e444a88ab10fa20747fa8b5d15462ce412783a51f213cce3018619176125d634386790e8240ec381866b0c6a1d543a3871d0d621a9c4ba902100da3d341ee82bf008626cc2cb85290db21cbc81c901d130525d634386790e8240ec4ba836d1e6601b448bc7530eae10744d9892912920fbc48b49758e0619ac31a87470e3a1ac4353875700da3d34021804112ae26cc494893b0b2e14a436c872f07de09441d182f1130625d41be8ff51ffe208281dc753137e40ec036875315f22fbc3ab8b7b06e240a45a9841d07c2245a81dc753137e)) (q (ReplayFast.packedGroup 6 0x22de3708f8491571b6c77a48a78eaa41323bac7530ee910563a98414914b1d5c55e48a38e9e3522450c03b1e65227e31b8c56913b011460b4877848a21da44bc74b1a4522563a68ff8912700b48064891826e3df2062c0430189083612d820c910f04f47a1486f80f23d2a1c0c74f0701191631a864481ef00ac07b46598c6e19620f2c02d03c9079e01681e683c700b40f14453805e114a04bc029012d02660148098812700a404940958052025204dc0290135042e01d810a821300ec08441078076041a07dc02b01f502be01c80ae816700e405940b1807202c205bc039016d02d601c80b4840f00f41034209807a0822102c03d040903f601580fc88ab00bc22a420b807a082a07cc02b01f121463a78f0688db00fc236446f807e11ba235c03f08d511c601f84708cb718dc32d47f191561fc23cec8b70f391fae44987ea8fbf224c3ef47a591261e923d8c8930f6120e64498850906f224c41c478791421e1a3f4c8a10fd11f1645087c48f7722843dd482b914220da40cc82b1031204641588108ff320ac3fc47d790561f5a3eac82b0fa9210e43788428fa721bc3e9486b912a3f9a406c8a31019209e413886a9067209c419486d904e221a429c82710a520f6413883c900f21b440347ed90da1fb23f0c86d0fc11e164538784905f229c4174783914a1e0a3f2c8a50fc91c6644f8718911f227438c479d912e1c6234cc8910d311e6e447869880b31e7402c47938f3601623c4c79300b1002e3c4800a8f0f1e1c00547858f0a002a78fc3fb0dc21d2c0a782511e3d218645c88ab10c217121bec74f06f90e163a7838486ff1d3c1bf43838e9e0e0a3aec7490eb91db63a5876c8b831d342e045c58e9a17122dec74d0b7916fe3a685be8b871d342e146478c6a191a83dc04720f52a3e0218a8e90f718ec43d504f8a7e413a81fc6c9207d0a9e3a882a6a027094c8094ff38ea23fca7f2c7531fc93ef631c8fbc9f03011c7c04fa18dee3e827e8c0431fa13de63ab8f789ed708dc7b54f5580663d527acc0331eb13d1e03c8f46842f011410b4219808a086210dc0450435087e022821e88ff011c23f4483808e120a23ec04708f911ee023847a8903011c2404ef9808e3be23b9c7530ee51dde3a98776843b011410e41f9806a07e22e7c7550b9d17363aa85cc873f1d5c1cf45d38eaa174a2e5c7550b9517463aa85d09def1d5477b47638ea21d8a050c0310141076631f81d8889718f422541038066040a061c0410185031e02080c68cd318ec334411d8086047208fc043023d048e02181228243010c09050898082031205fc041017d030602080c0814700c405140a58062029208dc0430235193e31c864e8ca318e432846678c76199a332c63b0cc9198e31d866283ef00d40fb41ff806a07fa0fdc03503f507f601a81fc88cb00dc23243978eae0e5a1ccc75707310e6e3ab839a873b1d5c1ce46538c72194a3b2c7510ec91d863a887608ebf1d443af5079808241e2835c74920d53c0e3aa8f028b771b142dd4ce58d9633927fbc7551fed3eee0228fba9ecb00dc7b247838f06002a3b7c7530edd421e05f8081210b020c35b508388fe18f422387268ab31c9c077907e8aaf155c2ac8026a10339ec3198e7ca0ff1abc35680891f4d41f673684371cc51326011801b099141e628c9078a0f7145c222847ca0f3020c060507784ba101c16b50758082011416a4d438c7608546a150738c72193c39f824120a541c6340873ca0df1af40f08272a0db41b430585fd14e941b65e9861714f941ae3a6874b17b9417e82f80470b3141a631f86af03f60a72833c5b50e81419621b8e74a0970dc4825505ba0b6181c3018ba2a0b72ec430c8bc28f570dc43d587448c9b3c643265059a0b64162831c5ad0e81418674a86431c9d252600f84c31291417e2cc8595088e11f282ec54d0aed416e30385fd175141665d8861317a5415e0a181c8a0ab04e409b8740a0a71cf439f814506ed41462b28726a09f1ba425b852aa09b153c393504b86de01b2824c68706de1cfa823ce511be60c4473a50459afe37ac0be8e8aa087010c0228364a083005400b8164a07f1ba429f870aa07b16cc39e410f86e2043c1af503b8dd21a142a08704903718dc36e87370406196a3c8c7911035202631a8808a07318ec6a14847908e1dec42382a71fca406a407c80f0feb22543fa50378cd61cfa81ac4cf12bd40ce61b8bf9205305bc63a502188d2351a80cc6e90e0d405601980351e393fee7158de502de35e27c8c2511ff53c3e1018cdc9a9309447874d438cf221ea69ec27d0d6d34ae33c86e50e0d1dd62058774901321c44048647062e19ac1b3873e9a47152430785be90932254424491f87de0f9448f4d21806e3a0a68fcd7d02de38ba68acddf1b5e064c6f94cf78e7615da670c1e119ed22360f08ce0899f1aec39686350e9e0944178837d1036208445b889510e222343228699099e13346054d0da002337267bc6bd0c6a1cb41da82ef06d2191c43ac31710ea22544074cef849e0e947fd4ce5806200d417282530539338639686350d7a0b7c12683b50c8e09cc439c87311461fca40ec2df103933761778369068d32de355870a99431c942bb4c998ffe2082633c033006a314e17a836d066530961118cf6957b0ae415f839e925f1bac12e840705b5243603182ea90f7) (ReplayFast.packedGroup 6 0x411432f8e59039a09ac029804d0096015c03882ab1006224c0f280f3089e11443c387a3012d197e8af8e890ad21214022823d00da004c6908487091e3a147438e8d0cbe11fc23e857d0b1e141c28e8e1122c637023dfc7a704d615a43df911f22da3a142438e831f62010c0208e111b82035c0389166a23f01540298003000e447a8b6c7a70ad2011c13587bf1f623a0c8af8e8900aa45ec3de916ca2f7014c02b87a50fbe026c22881e48f7f015402b823d0492396473781cd062203f43df81e28f4f09ac045915f1d1201540298057090a3a3c7b184931d0611042b7856b1bd641143d387a30126026c0008003099603e423287bd0c821f7c0f247a78116457c74484931d0615ac2b790451bd600dc2b4805500ae12143dd87e901f203f406a8001000e035c18887a71c2239bc336858f1eb6047c72c83390411200e02980570fb6200c170517586461c9a8b6c0fd06221cec73747a78116457c744805300ae15bc2b59167208a001c04981e50fc21e9a8b3c08b22be3a2402a80530ade15ac6f59045223f024c88f80f8a2bf122c74284991d1e124474180470ad2457c7d845698b6a3a2424c8e8f0cf215a22c8c31103cd15a62da8e89092a3a1c2458e8509223a0c2428f810a3a370474685071ea615f42b484991d1e016c03387030f9a04dc7b68e111bd6458c2ba45698b6a3a242488e8309163a1422084991d1e12142b4917b0a9a3d4a2b4c5b51d12124474185690b6a3a242488e83092a3a1c27385911c22122c74284991d1e12146f580d722ce370428e91748b231c942da8e8909223a0c2458e850882125474384991d1e014c2428137026616440748f53216e197c283851d06ba3704091818922da45ee33a8464a2f34114275917780f202828bac44108f615342ba84e722e345c42325173810a05928b8c67508f9079e02a805703ce03f43dfc7e10f7d45be1a181cd041145b626584eb09ce35fc822916b80e202c404a87ad8f421eb28b4c6d10d6e0a0c32751679bd6015402984cb09d635fc822807101f2447c04a516581ee1ee4084516380aa014c0cc88a10f8e1ec4058806f00e235fc05084ef09ea3a1c2478e82a2c31cec21b8e6ea2bf092412387cd9cde10dc732415381b6054c08487c50f99457603b80c0a2b71c8c1b04f218982174a2abc5572282164c08a8f20a2b308fc0fd51579f8244aa8aac2ef06d20c5a8a9c5dd0bc228227d8c0371f61454620e80bd083d453e2fe8ae0a29b2a641de8b70a2973f342bb51498c06183c5e7514780ea02c2657c2bf195e3cca8a2c3550241450e6aa858318d545062ab8594a27f03bc013513d84a20aca7a9c49b1ea544ee0e681e2a2730a240fc513787460ed41db89d2a26b0afc1755133877a0ea41dc8a8ca26300dc01884fea25f19ac3a2510b8eae442a896c2570735446e17e911a8f731ee43e1512b8dde1ada894c07902c9101620291278dc21db2892c18b1b81448e4068318a2430f2c17b87610d460e72888c3e92221447e3d287bca23b0bc41d1837ea237101c12e839ea23312cc26c45a79fda169a3e7c85f0f9d444608287392221169e42e85a6a22f1b541e68760a22b08541b2511381ca0472888c36905de0d22887c36d220d443636a8760a2170bf4393464783c21cb432351098d2e0e12883c2f50661105637a8414a20b0db43a0510385ea0db4197510184a60a7a87fc25305ad43f612986b6a1f70e3439350f99f821ada87bc6930b7943ae39586c121d543d6335881aa1e701dc0134169829e05a2857c72b215d09ce36083c704e53e1e35f8f86a1e304cc08d50ef83ea193a876c203056140068008346a1d70f0c3ae50e985ee0e623cec79d1151439e13d8336a1cb11042bb481185e60dfa38cc8110e31087611d821ca1c711642b950e182960dfa86fc2f7066143767408e8d1c76436e1c5816685270a4c35b50d9826a046a86bc3a5049e0e0286ac6f70d6d434e12b8396a1a30bdc39350cf873a097421150cd8102031a865c2571ef1432613082631f99431e03d8f3aa18b07ac14d50c38bbe1702860cef70d423e3285fc6ed0edd42f600e8306a173175c0a68efe8ccf19dc33186670d361bc47de90b9042d42ee2a78572a173073c32750b7888211ea85ac54d0ae542ce11e8216a163038c18f8102a15f0f143ae483388a620cc02c50ad8d9a1d7a341c49f09421cf2326c6830c9942ae12e82da911f1e3444750a980fe02fa853c73f095a1d02852c3cb08353ede2588fb6a147039409b811a9d6311a475850a1848a0dda84fc2d705b2096c10d509d8b162154431509b827a040a84cc25d072d425e03f80c6a12b038c0814f879f0e1d72849c10b21231f043c4508f80fe0302846c0e502c5422e2eb84b31129421e2f790698a9e172a826c6f50eed403e37a876e915714cc455500d84a20ecc3ae8ffd0701402e42488648da71b4c3b04ff98da617d43af4ff58a9217747f3c4b30b793ede3a4825107663eda7c5c4b50b793e16072811a9efb12cc2e04f778aaa172a7b8c6b90eb9149e35485269ea7110423f4f4b8de61dba404c72d10113d0e3a7900e9e831d347c546898e921a22799c041210d3cc631c9068929300544a44f0789663cc20b4c74f02d13bee0188f769deb1d5477d4d49847e3dc2691c0311ea5315e0188f408c9b18e43264c178e6a3fd255ec5e72015))) (q (q (ReplayFast.packedGroup 6 0x415c4a9499f993e32541888c3692a7327c21b8c9a8f031b543af8767079a0f3c3a8895112a61e0452a899f13461cfc853868701771d04352863b200e3cc438584ef0a8a01b405085b101762522803c63b0c7e2274172841d00da41548ad49a392a6254435289a30e7a1c1480387069347254c39087230c761a1439d8249112216545b190831346474e6a38d5d0b0a31c24d1cb630d4a1ab439091c70c322da45ad85d3036214ba4cfc3cd0daa1e0452a895312a21c8c4cf83ef07d62b3c596810f13461a9435782e505a61c2c38384ab1eb5268e391835f02263e9c05c9012933f0f344a9895111861cfc85386871282329a461c7a7194d202617287068f03254c4a887670d4a06241f881c5194e108420f82e50e0e1a1464d904b086e327a046c3cd0d4a02343b78b72811b1a94046876f146502360468149029e1ab439091d10ba62f52046c6a50ede02322a5c24906ed023636a808d0ebd077606f80f380f23e9a046c3cf163e0bc48e983a10daa17540798c75011a44741ee81dc81e717541e78b1f05e2474c1d086d501e606940ee808d2239077639183df1696043c0e440f38baa0f3c58f82f107421b54046911d07c210bc57882e51935023631c8be11346267c3ac88231e4a1e343e98183030a03cc7c68ff917aa2e5435d84b3011a20242e181dd0a961e144618780a3a70f3436a81c518ea3e340b351d18d4a1dba8e7c86920060dfa8e6c4b50b81408630c9020a39701dc05051c98de61dda8e3c60f0bfa2d8a5b0cb610c062da23ccc7990b45471634d86a305ad470e3688f1aa383130429551bf8476086a8dec1cf03ed46ee1818261072d46e609d8102a36f194c1218f1aa36b04fc7ac51b39b8e38740cb8e8c8e031c0437e86b6a363010c02081bea35f05747d791ad82ba46ac1cf4faf8e4a3eba8d5c6b504c2098c77a470f8e1e3f944f251a9848207fa8d3d0391a56469611c82eaa3471b9433c8704a34315dc27a8574a33f19ac670519d8d8e466e1e587609feb15343934f879fea17747c3471983c21c62387c77d13c51c36387869b0e19305e31b8c16a3331bcc7e55197820a3872090c13702413ebe2e984c71f5d46562aa85928a2312c4288519382ba3c828c8c23f05d5463e17e8396a31b19d43728704a31722243f74719a2aa0bbc38c5189848607fa8c3d09b0e8146162bd83290e81460e4248510a3031d4c8bfc2f50e4d45f6127837ca2f7118c2dd5179839e085a78bc6d71e2d45b625d84c508c945a60a181c6a2cf0db47ba516382ba3c0a8b0c4c120d143be36890eea2bf0d64393512b8d0e211c036410d8042006c086914083c70c440f1511f88fe11ec7b4912aa10f047c818c0e901ce1c9a7b1c0771e7602848ae80bf1d1f12dc37b866c80130024000850b016211ac41e87b49d0f096c1098e858de20b4a07dc0d701f5141634d86a909fd13f628286a109f9139627c84e50d6d3a0e1818261073920c63f088309c9b0b3433648078cae081a3e0c7c10fca041c1028189054a02fa37fc6ff0df21ada296c83d0f95149e293852c8f271e4c40382e09a430fbc1f083e71661200e2af8726900312ac81847bf820e001c10247a7828207223d0c4bb210d1e0e37a84190eed19b636b90fc8b231e8404c456980ce07222b0c2f506b9125e08c88011f89113e37882150cc9083e36a876483cf137c27886b680af011409980dd00da083c08d404b8096399402b8e830926123c74787031d0d015e0258e650ad200dc02b8e870912125c7428e8f048e3d3202bc04b1cca1c0c7b185910996012c7328485006e15a4023806d047e393411c8e59039a0914737844f1afe3a3c3c1915f1d12015402980570ade37ac2b0831103ce03f433687b70f7a1f943d28207012a0a9403780711b821e1e28e80c28b23012c7328485006e15a4023806d047e393411c8e59039a091473784410f06457c74484650ade19046f585610b211e0e8af856b1d11192e21a8e788ac337ac745917902e638c228dc0eb00f20e340b5404ba2be3a240258d7f22c2113e2428ca719523a3c7b1849709263a1c74184eb088211942a2851b0a2e45a4052409781d61c9a025c09700963934045915f1d1212142278e8f1ec6125c2498e871d0615ac822864b046e15846e0851d10f63e022b0ce8f09263a0c7b180971bd612142b08f53216e1bbc332465f81ae03e2325cf63008e00d42b4848500d915868af8e8900aa15f42c78e8d1c22035c0cc80f90f722282227c04b1c9a090c8af8e89194e32a42278e85090e3a0c2b0864b0e4e074c0fd8321063a39e42188e6e88a3074c0fd444f809639341218569006a3d3204bc04b1c9a457c7448569194e32a4026c56301c61c9c19281028097457c7448ca71952025c6f5804b009a15b42b18e8b030245d473c404da2be3a242b48f590ada38c40bb8e8a8097197c74187a704d6025c6f58451047a39640e6915f1d12014c02b856d1d16135404d87a30f3e1f7444981e50612113c2b4804d0096040c7ac80d50f0601cc718465f812e37ac8af856f1d111146019915f1d1215a47a68e85090e15bc74140978116457c74480f10f7e411404b856b1d05025e3df816f1c6205ec73c808b01e241143d38485194e32a4243848f1d0a3a1c04b8dc10a3a151427684dd0df201fc06186b7071e094c2fa83d6812f1e9c3df808b01e2) (ReplayFast.packedGroup 6 0x2f416d52a1849e0fdc1be529f8816463a93cc2fb24f1440617291009e8715247a14831904a0e0a2d2c78b0ed9168611f81f680ab168402a85a488ab124c32180a11e76132c13384551062079294ec58501b6042a94dc1ad211d4a6601d812b0f2d4a5e78d81f8a52b01ac37582ea83cb08a432181cd03c94a4e061920f21094a46286819901694a3e37b8528a51b189c2868534a51708d40988796a5131b2c3845287826216a2942cf0d0a694a0e35586b50a5d4a0618880fca4ff13bc8bb527d8d361aac14d4019806e13ac036801908c93cb61238f2ca4f7021c04286b6a4f30be401352778dd212dc93ac6c90d6d49ce77a815f004d40ae09a806c869b0bcc1a6902b06f943463ab90d0a4e31b2425b904f242e3cca3ced0af05de1e72937c63d0c761c842c9926d893a11f216cc13b03810b4616c86ab05a149ae33b844e89e31d5427880791fee48a2934c2fd2131499e03c8f3aa35b1c948d64ef38d92091c3818fb109f53bc682d8be69bb33764779850b1de1197e093865ea4cb04dc1aa811aa4c71b14327526189d6028a78ac07124c11b3e3678f14a4a30abc92852618192025292fc2830d6d49760e68204a4b7079c0505259802e003c09f9257895201b292ac075244d494e0c481c2a4a3195c10542a3893e01b214cc2990d460a8a04bc0ed012d452e00d8017001e00848a5524f821614b4237524d894211fa925c5530e4d49260fb91c303f5491e27a80a0a48b092403651138342444a921c6810d8a1c1a920d031023948fe24f847aa47b13ac050434f869e1c9a91dd15d081a47da91cc54f0b9948de485890900d948d6007801700d90c1e0e98306a467003400a806c863b0c7439352318912142429a522f89521512221c44308c920ce01f843d106548b6076854f02d548ae1948f54a45301ec03e86b68bdb1d6c2f651bd846e46f2913c50b01613dee1ad8f7aa44b062c15580ae9fdb062c8a34a0180563fb24f6c02b025e12547f643af94020ebc4f65223887a195c2365221836242a290fc139222548764e389c90c26273a90dc03100d9486628c851f0d6d148e1d183e11145083e1e7820e8a43148429186b6a42f0ae416186b684f31614084427184e21a3413c42098fda082290ac0e5151d484e241801f018548462a685ad0aed483e04082b90185023636a808d0ec1483605082a0a41701fc7d340f3a3f603ca904c36d1329481e021804522b530f65a583df16e530e661c8cc71a160c4c61e51fd824e035c0834cd98e4606ac0d38364984b47f46128cd8a40b0c4c89d4fed9fda1ef407c40bf80ee02fa901c03500620a82900c0730125456631c863f22b130fe09d81c89873480461f830d187148061878311199147fe27780a0a3fb08bc1148cc28f2b07343ca51fb802a02828fcc32b1329307601e8039183947de03b80c2a3eb21ac4108382a3e704d48f8c1a9038131c635286ad0a62149439085cb18e231942848581173a313c2dc8c6ea3df1f4c4114c29821230a42d151ed81923fb28f5cf5900b607728f4c13301ba040a4cac6390c7e26528f3c01b0141479663f8c79062230d28f1c643195547863908594a3bf18e431f824303f5475e0a791d18bf23d962a485be8f273fe47b2408d8daa0f3c046879323ad3436658863319691e4e35286390f261cfc39e87050e0e1e9c8ec814509520a1c6608c950efa47444d786431956139c7b247938c7218fc34381fb0d0a1a94357863b0c7a099c8a88c95005a34344a9870b053a326c39d803109de02841158cb508ca005403b8cab209601b460c84910436049401c80cb192e0aac3c94d0d8e0632c43158cbc919b1cdc1f3881b04063432465c8cd119e01b2464c8c9119601b28eec4e723b7128c23251d985d2092438351d78daa1d7a798c34318a1077601981dc81771c8c31d863f06be0d842098218811b02ec046478199722fe40bb817d18ea46d461b40bb8f0202ec8a88f308d07051403682450d0547561018ce6a2a31e9c81ad0570e813cc61f28ca68d07090414e40bb879e1a9435684cf01760194034806b214e072444890350d0620042928f30a27b1a1438250358e4216bc2ca4f31997a133c3568721132e174c798900714da408630c8a66a00f056c0ab8fa69e6318744d1c61f173d133e35286ad0e4218ec0218041008e26642cd852f12fe40844b840bb8daa1d7c3b383cd079e1a9435786390c7618fc05d8421083e133c3a089a303f60b943858ce5053a13bc2a280a100da01dc2d88948899f18e431f836f03f60b94357829d0062412a05dc3cf0c7218fc05d84cf132b09040fd44cf899e02ec36a875f0ece0f341e786af053a1e9c4ca86d50d4a1c2a4cac0310d4a13bc2a2904b01421c1c8a8854b00f241540db47ab88ca15da267c0bb07ba1e0436a83cd079e0e84391863b0c7e1d4416e828b048a227444884cf20a61eac20981c913292c563968643062d265e3b38b771629265631d904b001a003c4cb893512421b6445188210ffe44f405381b71f1a05aa267c24511220f743b386a50d5a1c8439186390c7619ac39d87030b2a0b94841841d0a4a0dc4825896f132a24d489889210dbe40d205dc3dd0f021b543af8767079a0f3c1d086ad0d5e18e431d863f0e7e19ac4d181fb017600c44cb8993126a339414e86d912421c0c267913112bd268e3a0873f048e)) (q (ReplayFast.packedGroup 6 0x53c53853d38dd249c29e8c6cb0e0d3ff61be8ffd0eb919d63728674a247448c45653cf87624a828ecc24124fa47629e6c203103e20541a353cb8042058a87bc4ab017a151244dc8ad1152226c42f90f69fd714fc7f553c9a062048a9e3d1cb053919d63628674a78b12ac2a253058e9e093c2589304a7870f2c7bc86a323351e6e35e879aa78349ec0b5487390e641ba9dfc0a705b521c679288708ceb19d438353bd8dc612c44445347896a4d1a289c5310a254eee365829ca7731c9499384c50ba54b1696192c50b954ede365829ea76b183c53653b389763dda8fac63723e94c9e17f9326a75f4dfc9d789fea7631b541e78760a75f0ea451853ad8ee63d5c3b753ab8d8e1d7a9d4c3eb07ca2cb29d3c3210e4d43b612682df21d922d645a87eea59f04cc96753a587d627da9d1c3eb07de2b229cfd39f077a0eec51853a1812236127dcc6370dba080c7dc539f956e0efc4eb539d8c3a2ee29c5c41325692c169c58b0507722dc29bfc3bf074e2dc28a6d37f22994e6e0ae92d8a04302f482749a39346187481049a3934629b29c6c6e127194e6617e8407270e410c7d34f518eaa1bac7a8539787de2b3a9cac0b901114e269c49393a726187c30b8ba6a7272f5430a8bb2a72306f40dc938f80fe030a7eec0450eae1b24375911b04ba08440aa935d1fb94e3636f8adaa7170ea41d18b1ca71329fc538861314cd4e1e3758fdea5631bac9585385894216629c1c3e507c22bc29c0d2950e1949c6938903ea6ff0ea41d28ab6a6fb05840af8fa6a6ef0e8c9bb537b91462bba9bcc2470e094dde1d389eaa6ab4d541cf5375871e1ada783c53f1e0d4c36364853f26194dce29f9371896e13fa5c7c6bf171d4dbe0a58e2ea63f49ec98f536d82f635d23fcc7f910d14dae1d383a513ad4da612b929ea1fb1b5404690fc8ca700dc01a8652a6cf0f845235365839e0a729b1c6370db612d443553618dd6108a9afc71d0e4249da9aec2fd08124b740ac904302aa3e9a9adc24d05be4c229accaa105be2b5a9abc6ad0e4d4d5612b83da8ddf1bbc3315353a4f21c9a38ac6950e2a0df2971c151029628aa966c01d05fe4b3410881d10d521304971535186da1d0a1cdc39f07360bdc1ed534f82de36129a6c15d25b94d2e12e840d07354d2617b92d89f6f1afc3718fb6a68f1b8c435431986d20c629a2c045008e19a29a1c6b505391fae10287eb0f8d4d060358218a67f05340c1533d839e0d8299dc1cf04314ce62158e8aa62b18dc98a533785fe4b322e7c4c10b9d4cd62608fdaa22b104c88a533387c209441c053319ffe305a322c6bd0c893bfe1d38efea65f1b94944532d8122367a995c6370db621aa994c5550e4d4c9e1808026a64b1bdc26086b6a64701e40b55321834a070298fc09702d54c760528d9ea63709d40c293198fa61fda98bc14f14ed4c5639a889a9f3b0ac47ce865aa5830be412a92c0a627052c0a88a28a6230e9c1d289daa61f007c0118162a61b12dc2804f4f8d923d3a985c81519b94c2604886c304e94c1e03382eaa60b1b0c4355303848a0baa980cdbf1c1e066474052ff81ca499297ec17b02fa39fa97dcdc51c36066475452f99bb637cc0cc8daea5ef361c6b381991ae54bd612b82f707920e72865c3c921953ebe25a85c489ef46ac7d7839c89c7138c27b86b6a5e712cc2e152f1a4520282906d20d00f20a82977c69b0d5213ea976c3bb076e2a426ffcdff1ccd4b4633b8664a4d3101c9344fab803e3eaa867d0cf073138f620692d09c5738ac0ba8d789bff37940b98e2a9b3b37fc71e816f1b394bae5a983e715f14ba611d8218a5cf04e408e4e85842a3a1287fc29f239643fa972c043008206f2971c0c105b53ef67de821aa5c30c0c956839ea5bf13f428080371f5946de32991b703ed4b7617e8409073d4b6e1728fa09fb71bdc7ed52d984ba10341cf4f07896e1b2482792a70a011a66259869910d6400c4328f06a5af1e342e052d580f2028a969c6cb0e15205e1a382b10ffe205a862c25521894b4612e8f78a59f037408e52cd84b608440ec52cb8cd60b7438652c98976173a963c5cd0b9e1574962c4c7004d4b0e2ad84c50b954b060f581d8a57f1ba429552bd8d96095c14d52bba55a3a0a8fac2510dba1d3c8fa52b9876a0b7c126906ea56f1aec31a81e1049a0f0444487ef04ed4ad6375825305ca1b2c1698f7f05354ace12b918ea563094c36586b6a55f128423d52ad803a00840b252ab81220f046c652a98ff222ca870c2f1075a43828bec2f1075645f2895c68522554a3631d8726a2af18ec8ab4833890e20ca841c04721053d062598f40a5171254946525189324a2a912c22924a1471e03a922496c3471c5b04009819a0022086c0610219015e0198056a5430bcc950529d82564a72943c499250d4a0609692808033128c00c502b808640aa278c4ef09e149560669254a44f033491352238926488a13cc12b04f14816111920481e700c407951d98d9647628b5c0c922d5201e114880683c708b40f151538bb2454a8a5c0ff229544ee111913a8ac30db42b04c178db6305a8c6c6c5231944e611f9138a28b04dc8a248a1824e228244fc72f113d227611c889c910f00cc44352a780ee3cea8bcc23722f14a9620b91c8a16f126c85b507b893a41ea153c69f054d3e0624d8f809ed700d47b552a38dee) (ReplayFast.packedGroup 6 0x1c8c197918f23e244cc685842d1a3947c631c8ac1164e2dec1d294b31991333666293f1026a1c8c8f8835c998b481c66281430e813316352869d22561c1a118ccf9198e09ac602422d845a08c46624c41999a343c1888c40a98b1a9434e870a901f203c39f8035240e1a9434e86850d0e1c2c036905527e1203e3a0880f0e7e530e3818952964719ac591873e901f00d425492070e46050c0368237101d53062758464a97f18ec31e858f08fd33ae661864319d552f609a81c08227481c39182e505d20a2c7dd811306b952ee2548704a9731a9434e8706983f1c8460f4b2396461a7451a88470cd652de352869d0e0a20048254b238cd61a9434e89bf13761c14824873f10022c8a9f8c7230c7618fc1af889d22b5478e8f18c9482271abc391869d053a52d417282e906c210849f88113036641faa5ac6af0d3a0a7417282e91f7552ce5f681e1158152c639a865aa95f2f942ec8bdaa95b08f47dd54ab8e421c8c38d81a9034a1562a29c63b0c7a514aa54c3d11eb2446a9f8c7230c7618fc10c835d27e21082a53c723057e0af41ae54a59946327c2188c9aa94718e431f8287294308fc0fc549f86b60b5a407c1c106ba06a41b041858292061218bc2f10e5a093c0f0906f101e0c5aa4ec4a50ae9482e072920aa9371a9435680690a8204742398528a93349a41e58a3d0efe28ca289c6eb0a25525e75286331d41525635186ab0e0d41de3759076a927098c0ac92dca6ab521c57a94888ff71fc43fd4399a6aa0e62a48cce507b5523e3be8910a91b24f43be8934932726b43be8992a91723d41e389baa91315348855487806600dc9085123a2461d72a42c5ad0e79520e19483768e8f22ac3a38c16a9031a14343806ca58b059c0b1854f003a4b127f7c6e9008e010425b8fee8ddb1bb49a2547f893e12a4292547d9fb651bca0350fd9d5a195c74e44458de2085422290fca58f4b0c79392c68cc719e433145138d960b94809870b014e144aa3dc15d27d151e602180470b3551de7d388a6a8eb028405286cb245143c606e90f08547011c15153bf84024efaa39c5230f224ae2861c4b321850ac636e82b0a7e30d740d78360a79b12d4a0b900b0a29221636e825127990e16307854927e222141c288b90d231a443b6547190be4bca7d7c5491f5d51be24e847ea79b0ac421b93cc9f331cd47cc53538eaa1ab42639352a6af1d549ab85d2a55f1cbc3b650e18e6e4f32691d17d1e264dca64cc7551a451e6e1f190e08cd318d43a7824f0f3511163348665088a4aba158c3f31f22080c64c82b0a8db090c0fc546b860609841cf54638966518aa34c7d31161519e25c943ca8cb093416f8fb8a8c7177c2e094618f9e3c027ccc6db1f311c46388875ca8bf1314225545d8bd21afc857545b80f2009aa2cc6e107de1db2994c7552651515e0dc807f03795156a008a05077e2dea8d5c03500660cca494cb7712511b3625b86cc9e7f095c1e48f3e8f2b00f43ca4395872a46aaa29c4a108f9514636e8658a2031b2c880544f89ba1c12a26c5450e09512e3358feaa34b0af48d254498346423aa23c609175551163748524a88717fc71d54418d9649f43854fb78bd23edaa1fc6eb1e9d50f636493868b4b183c2d28896a87701fc84654398a4a50de24f847ea86b01fc0b1464d8d8a1a0492190710c9a50ce802873ea48b12ac9224b798bbe2de2a18c4c1280d2de636180911e812dbe5b78fe50efa2de2a17c56b0a09219e2a6886680430074010816a856b08e40ea82b5042d50b61f88a048f2b088c3ca47bf8f8a1fa43df542b80e202baa14cf330dd24222a13ca330ef628c2a12d0310235508e252803700824012a10c28b24cd507e09d8f58a72b09749ca541d876a1c62a0dc4b70a7e13ea447c74d211615244474875878221d2a0cc6c925b21c8c8049386a1ab097486a54178a9218347c5541580d20722a09c8230fa617940a78184a39b176c2fd91cca233177c88c53c78dd6094c17293c6a7bb1bac12982e527ba0a7aa08c3a7074a27729e3d3c705a9503e06b8a00a81b12cc43551d985d247629c3c757270d4f8e1dd935aa5c30984970531187524c42992c75526493d3e3aa8f4ea51703349455291819a4a428e3c0cb238d00262448008821b016c08653738e624f8a9aec6c926e543f63a890fc95eb1abc9ae46478d7a191a3cec72b0f3921d635e864703c221d2572c6c90e0d2b765728af508d22b72a05cea91be605f46c353cd85e64f347c85409a54e3d4c9b946cd8a7e1492329c6cd0ca5501e05e8f28a2cb035c8b2540584062fbaa01c25106f950061d383a914794ffe172841ca5130b949444811874e20429fec3a7074627ba9fac44108c922167888fb31109202636586eb10113c862a78f208a2314cc28850f98dd243e2614c12b185144262b9857508be4fd2442d1090b891f6e3ed8884a7f711942bc53d78ea24f5a9fcc41d03754fde2528578a7eb040403650ff84a643fa9f5c6f727d54fce12986eb05ca0b4a9f8d0031182208c3c685490c1e1db434785c4a7df1bac16a53ed9f0215da408c14f10214fae05e82d4a7d317c491c53e7829e4bce2ef92f29a4748a4691447988f2166a7f5c6e91fd54f9636f86130ed94f8e36f86190ed94f8612982d4a7bf1a843548706a7bb472c16a53db8266047a9ecc25705d54f5e37b90fca7ab)))) (q (q (q (ReplayFast.packedGroup 6 0x4fcc1ba8ab919c22c7a1aec0a90e7618ec00c863f0492086c35286af0f1e0b4c1ae8f390e0634321aec6a50d5e0b6c16987210e464a8ca2987031a1a068c9ab859306b91e3e054873b0c76006431f824904361a9439086af0e461a14407870305aa242c3c793eb036606c482f89b88f1f1a1439d880f04921abc352801901521c0c4de91e1083e41d434e87ab07161d843c7912a937b04dc91a92648f571a1412486af0d4a02a4407870320ea18ec00c863f04360b547b6873b12161c8431c863d137a14fc3d549bd8e421c8c4dcd357125232f2485c1ab1e71203e39d87a71a190f4e51a89be86bb24a46a986331ab902a6054863b003218fc124821b07a61cec31d80190c7e092410d880f06ba230c3d38d0d192e0aa4466c7031935230e56583e9148d0d764078019015221c43d3835d1a4121c600c86af0e4618fc31e892b159624b41ef8ad11f4a0e7a407c8c3015318ec00c863f0492086c33583dd083a108c05487a706bb1abc12480190e761e3c1bb869d23361c843918847101e15dc8a59483073a05641ae8fa6901f1a7431c873b1a1a12ac423824900321e3c1bb87210c7a119427385752212520c4858abd137d1e3e39086390c7a01a40a0813d1a1a15d42bb84e708c902a600c869d0c762f945788b4b01521b7440d8203233622045f38a330f1e0efc40e8ce307922ae21e9cbe515e22d2c1f391d486bb1dfc4df431784922502054cb1f17ca2bc44668b4a80af191c438917c803318fc31c8019011a41240fc80a9062e481c9f890a70e7e1d0409c87930e06520435687230c721a7401891ab135a246449e913103c2015c4b14317815218fc31c8019011a41240fc869d0d4a1ab438d836d06e20d741e98705100226bc919923505d6072418b9399127a078464a431786e2006434e86a50e0a200431c9049135e0d741b6836705ba1d841d0880f296e256418b893c901f24fc18b895a87a702a41b8836d00321a743b0808d07a652a498143d380321a143c9880e86df48cc79d435d803241240468919123652dc38186850e7625046868ab881531a7435287070d0a4124054895306da0dc491a909b00321a7435287070d0a1e4c3908cf712a502ee31c863f294102a63d381c9026a071403380ba80af334c5fd84d3199d006600c89bf06ba015a00cc0a900ae2c8c357872300320db48f5836f137226f4a6283d31a520e741dc83a9161126f625184a9183e35948ff801b213526e60188a3520950dbe02b801906da0dbc342813d246a426a4cac2450e0d24be357872303ba0e74a2a490b91ee3db200cc90b0152015c39086390c7a0dbc1b68371003253141e9892f094e1cec3e9d1a108c90f4e14594210fa60f4a485c90b125e02a402b94b905165084981911b07ad24be0548b230d4a1c8c31c869d0c7e34a41dc83bf13e20cd489c87069217015c407c73b01591f4e88d93028fa30ea41de8a9c815b1c842bb40a98152015c59186390d3a48241b7836d06e21f4413383d323e20ef46948cc90d0a02b44d781e1127d1f4602b80a924121abc34e87d1053a0b94485880f137e1f4a485c05706da2c8c35286ad0e421a7431d873b015a1c0c0218041008e24fc4db892d12b614a42cb852312f2261c9988820901f015c51a87d38d3a211ca5b47d180ae0db4591869d12360f4c56080ad226634a2242cce5123102a602b87230152101c821835d8f4e015c591869d198202b61b8912a8153015c05482670d5e4c0c05683db06d60c9c7dd826d1e724b74391838b06b909b65fc8c9b04d63252056c6af1f263ce45fc8ca304da326a054c0ad074202a2056c0ad00ae1abc34e89dd24120a82056c0570d5e1a7405483a1077e0edc5608b2705420a7c1958485186e05ec5fc40a980ae1abc31c869d0c7e02b424280a9132a09040fc8327053d12160a086af0e4609140e08fbb08124b741aec1a106c902a602b86af0e461a7414e891901522bd48c7839d14820d548548c5d184e066469340ad80ae2c8c35786390d3a18fc6608ca3049202a41e480ad03f60a72056c05706e22c8c66082490d4a1ab434e8703108e52047a68af5008224b4294890b183202b44bc40a980ae0db41ed4057998a254c662880f27e2015c0544269992a327c1868ca281531c8c19791e9187227c459383bf1945015e9f88cc5101e1c8c02b828b296a0d7405483c9071647a44cf903313e1044e8148c3681531c8c02b880f022646ac1ea405787ae4fc4662880f240e2c8c3918057121a2bd41ed833301520e2c1ae818384723eea054c0dd121a4c1c3578723073e02a40c1907f226a091c66041838d5a02947798cc081534b3c06e86a50d3a15c405480a505d613bc9bc40a9921a41fc8448f0b26ba17da02bd11b28424fc40728149294e24bc17383a1198a203c9038b230e4618e41ed91ab06662bd47d380f1259e015c0b0857d0b561214a4d906b2932060c5f689b9137a2a1c5608bb71982325464f8c19196a1c0c0ef80a9026234343cc418395ea1c8431c826903062aec5208ab10d721ca499f94690eb909a62ea85e90bc244245c641838d8218e431d87d317d62ed45ec8c9517f2060c25a826926561f423e9c6c10e521d7445887d30305331631d863f198a4fc409a8ccd047208641728f7b07ae446ca59c1a103813dee6628ccd0c7618fc11c821905ca4fc47bd880f0d5e) (ReplayFast.packedGroup 6 0x320e8d5893c98ff31440c58c18988300643fec92f189d02e635786a520ea1c84391863b0c7e18f479b832d05aa0b4c20f80b9036606c489f41fb861208c41e9833d03f61ff405481c506d2327a0fdc1fb02920c2411883d30d5e1c8c1cf83d483f70c2435786a5067a41d411883d30152006431d81fb0ffa0b4c16b8c831e6e331462047fd881a0f520fdc3090d5e1a9419e90750152006431d863f03f647a43fe82d50436019c7ac836918fd1ff66628c8305921ff2662c0330c7e18f403f80df004d07ee18486390c7e332403381fb19893326184833d04620f4c00c86a50d5e18ec6628f3705a60f540e0838b18e93316184823107a602a462091e518f70e2c1ea4c5da5c64c5c4e74c3b8d4a1abc169892f1a6d30ae1278ffc867b18e4352869d0c7e0cf4615946d0e0d30ae19d833d184602a43918333125624b4054895302765204a5c4c23951618e457980a90c7e07f440e8ac2867b30ac19d863b0c7e006410f83d30152099c1e48ac306d2343c67c8cdf08460e2c1128c7f1876316c64f81ab1846032c8e3833d05c130ee0d48c9e98570064054841d1a1e10dc67d4bb5925e1cfa118c23101521cfc34e875f011a02a439186390c7e51b4630833296472ed416a4231811a0cec05480190d4a1abc31c863f03fa2c8c6878cc7185630ec1188c5d189e24bc16a895318e706ac0e24c5d811a0b9c62780a91232246c3428941193d08c631c808d015218fc0fe8b23198e0cec6158c3b1a1e0f4c40e873f0c7218fc04681fd0152006435286af125e317411892a705a9317604680a9057e308c62e840d07a1317605480190c72107c541838b18fe062c64f94bd18b5313e054873e98772bcc0f08a8a98572c8c49e893f0152429c39f87410d0e01b40a18c9e964702a4591874120ae329a591c33b16460da40548019127e2b0c49e840d0e7e24bc0e28c1f8e82325ca40834302723142591c3d3011a0f42497c63b0c7e1f4611e821a87a70cec3e88d1d0152342c5918369003202a41e98ac3081a071465143d38e461abc1ce8d0b125e18ec8d5832f06620d7479b83d296472c8c62e8019083e06a46514b238152342c00c863b0c7e0d0c671821b157b08f439f492f8086011455e47d18fa224bc04692ed13e20ed44ee492f925e2c9c1db8a3c925f0efc1dc89f0901f3154639865718c91ff663d8c4f068631fa3e8c0190c7602a4391832f1e6e0cec35286af0c7218fc3e8805d008224b40fc82e505a91f46054872306620cec35787fd073a203c3ac83a90fa224bc8808ad0901f1c8c357833b0ffa0e7400c863b01520cbc79b86a516462b445bd808d0176529416a82d30356107a3fec7fd101e2c8ea08808d2801203e054872323560064357880f15a20e5c1ae8422901f02a439191ab0662037c7d3807f003218ec1978f370d4a1abc16a82db017602345bd840d21e20b64400cc9f1e62325a3fec0a90e460cc40ee83bf077a279488089dc87a743c455e433b803218ec31f82a5043e1ff420e8ce704060f4c19d8d1d07520e945f7808d157d0cee31d863f00320a9410f87fd083a339c10180a91a1e0f4c19d83a1280620843fa880117de023455f8a3b27c63fe45cc48018c76006431f82a5043e1ff420e8ce7040620041e947fd81521abc39186390c762c8c60f839d07421ff41018beb1476203c046828b25ea2fbc59287290d720bbc1b48c7f180a05dc0b79122901f307c59187230d5e0e74a5187fd040618ec31c8beb054a02a49838abf103a2c941e5863b00320a9440780a90d3a44ac39f481d86d2078466347fd8c7618fc00c82a5043e02a466f83690e461abc60f839d185628ec4f886dd0792277440e87fd1f3640dc40d4c2b8c7618fc00c82a5043e307c63d80a90e461abc1ce8b2318560a2c5fe817702de33d461d8c618ada1d02615cb23054a18ec31f8019043e325c613d3070391307e31d863f00320a9410f8c1f19ce108c0d28c96983f0a9405480190c76203c10189b506ba108c6878343194e52f46304b23854a006431d8b23101e080c4da8c1f06ba108c67d90a9055630aa60fc019054a02a43578723073e108c60f8cf9068631640d48952983f1c8c357839f0c76080c05482ab05be2afc97a8b2506d2308c5dac1ab12a52c8e31d863f00320a9410f8cdb0c7618fc00c82a5043e02a421b8cde957b31741a18ce2900318ec31c8beb04a20bcc35687210e521ae47fe85d50b9618eca5743d396de080c56840a990020f4c3c983d301523c624cac995195926f612287211eda15d24dbc6390c7a47724cacc970cae3302400c0a9136e1cf21e9c3d300322654400813d2905265605486a50d3a26524d7c63b0c7e46fa400c3d3137a02a435286390d3a1c143838801048a528c3d380ad028a478c4d749b99a72190c66843d3937202a4352869d2976051405486a50d3a18fc31e87070ec2091491a9233108e0f4c0134a4786ba4b624dec0a90f4e33024dbc3d3136d26e6054873c936f02a434e86a50e0e1c1440088472009203e4a689b7040624b23d5d1e319811e3e21a8c9a86bb05540ac8fa6815318ec00c863f0492086c33586a50d5e18e434e80a906ba26844d28be116961e3ca40837523be2c7c6708ab9011a0b9414d829d05aa472c1ea903f24751e3e34280a90c76006431f824904360d745a5863917c226944d0866b00da)) (q (ReplayFast.packedGroup 6 0x494c913402b805601bc0018f3b013e099c1488c7d18f208ac44980f500b1308e0c98c231a8a354406692550f6a214c31592309847064c0b98c45188603343118489250a495259bc7210ae925d6391872126ae2294352856b09ea164c052808d0ede25d400c462d8e461c849ab8c930c5a312c0b98d6109ea308a316cc931a8e299c6a98489019a1c8c39093570d5a1a94053852915b215bc2b885931aba35843168b590f6a214c29a84cb166d2d6606691471fda06249678c70966f35846a98d5d0c5a2dfa56cca670c76141c7c087ac94cf18e431e84a3298102a605388a50d4a1ab431d80a914ce31b403c923d0a563e043d68c6d15b61c8431d88a50d4a1ab40538079247a14ac7c0859b166e172c933808d006e2d64632814317462b646248add8ede006256ccadb0e42166c933808d1896351c0bf8d2728424c8468480a70d4a1abc31d8d3505ae0ab456e85e115b1312631d88a51f021c842cd86ad0b9625d63bd8974974735846a2858918dd2d6635286ad014e14ac39085cb12d22e745d185e1189235846a88c6f0332228453187c7034a0d743d887771a622d6494883fb003131b605388a50d4a1ab4390863b18da172c2ba8143038652cc0d28777198e332429785ad1ea5332600c87210c763e042cd8b7710fb21f44cb4cc7989635840be8c1098db029c45286a50d5a18ec4db852b1f0231b43d6c7ad1aa6142c6a34c6d914a15ac31d8f810e42164c6628c65136e00dc4b486a50d3a1c143a0913d062d31968e98c6d0b02160c6324c6d9a8216246364cc5826a444a533c0a9014e229435286ad0e4218ec65e8c370fa614ac6588f810a1a32b4533856b196a34342c98baf8b022e7a59bc079248d299e31d8f81186e1f4c6588cbd0d5a1c842e58cb902fa188c5338bf895b7010c56d4a678e42299c4b8859b15b7039456247d38c7218f425189b708ca32e4275817d17f11e6602d81c089331c8431c863d094e1f4a054c0a9187e32f2054c8a50ae202a461f8cb88153037c45286a50d5a1c842ea85cb0152077403c8047208251e491e816b0a4a1eb47e5896912da183c00c40a9914a33142b7863b01523e0456d850f187e32b2054c4a30ade00e405380370d4a1ab439086af0d3a18ec29780471ea615f42ca813323d201b411094b3196a2fe4310802901920604651922b065a327c09887990932330479680a919360a7413682d5192e0aac5444adb8d5a1c842ea85cb24de331c533c6a50c7618fc5cf8997175e2e9c308801914ce1ddc3c18417034a2b6c10f8b370406325a663c621187e32d2662c6ad0e4217542e588a50ade029c352869d0c7614ac2808f810f5a2dfc31086231a992dfe5bf85df174d1eb6286850f1a7d024e3d68092995701048794c5b81ba3e9a505d1531416176c2ef8b929417454c51885d7141528a627780a4940f28a42f18a06971717942f38b8a989f2ee450d85e7177531063908572987713bc611c0a5011a17da60fc04119892ed631d863d28dd2c8e554809117092b1631f863d0062516a4a0c239057a3eea452ccab1282344c4528cff128210dc689494d857e48824a0c7a7195524be3bb8018914b0d9c452873e91871df400c48a5848e0724034806100b62502438c72329460cc48ac481d85224a9a3fec077013d0cee137913a840b089c1a1820484631ddc0fdc76b003102ee1f58ac481531a94357892f293e52b200cc0190ffa07ec1ee86a50d5e006419d881d11860b6c43880bb046202a439183e912362424525839f06d2482c62d834519bd21c635286af0082011416d481d83f608c4452833b03f60f7443880bb103a1abc391839729220cf219dc23107ce07ea05dc23103f60f9c05d81fb07ba006443888c2817707ec1ee80190d4a1abc31d833b1e6e0b4c17280ba867707ec1ee80190d4a1abc19d82e50ffa0b4a19dc0190ffa02a43918333065e20740fd83dd0d4a1abc16982db0082331419d491b87d20f7c52d481d846207ec40e88a587be246a40ec08d046207ec1ee80a90e4618e431f93c303fa0fa4452881d19060cf4525491b83f610b411881fb07ba02a400c86a50d5e0fa41f3842f14b62b4464f8cf9148e0b6c66f81a7068a316a452c23103f60f9c611481d8d5e1c8c0fd83dd073e08c405483e9114a207448d8a4112320d72452c639135a0cf454143d38e7e1d0409f9480867722941eb4231803208c419d8b52846300641188639169a02a4391808d152e02ec1e98cc703c22c0464f8c3f06650f4e21681fa846307ec1ee80a900321a94357823115962ed416942318032252c4a681fb07ba1abc3918d2107da0e7c1ae8a5283f702a40fd83d3206a254a0fdc01903f61a741d0876104622d4a1e9c01903f6252c4a680a907a6328c39f86870d0a25021e9c1fb00320f4c5a9801903f61a743af8c4f048e528c4a5894d01521c8c3a08685205e15b4199899f16010f4e00c81fb06771dfc5a54231877e27ea0fdc1fb07a608c419d8b2315f21dfc5784b2381521cfc34282470d3a211c00c8a47164626fc4a08c1f193d2c8e51a869d05ca02a439f874129461c8c895813f06660f6a523c63b0c7e08e410d433d948e011435286af081a407c52341fb8152006435286af067a332461d81fb083e310459141fb83f60cf435786a520ea1c8c0548c83148e07144a94cc98cd6313a523c723148d) (ReplayFast.packedGroup 6 0x128c4db8a6708ca132c03780b5181101be31d8f811ea6299c4db80a700de04340d085ad23c102a605388a50d4a1ab431d862d0d5a1a940538529114a0254253803711b602a418b9067114a236c7d840a9814e1a943578247047a340467682d50556278204ac6a50d3a1c1202cc02b114a1a9434e8059012a02a438286390c7a128c4db8465099602cc05ac22122d502ce5338039014e304c24680b51802032c11980b301ea04d4a5940f594ce2fd407a8bf301f3049ca0740f594ce2fd423386a50d5a15bc60691e10b0a14bc50740b38196128c533803717ee02cc5fa818b1fda1ebc3dd87c503bd02ce5fb80750466032c2468039014e010c815813520fe035406e8bf3140204b46028f5b04822ff45fd82ab039a02cc40387ed0f6502d653384a3014e00dc05a8bf700ea03d407c804f01621ebc3dd87c503be2fd4021907f10ee0374602812d17e503e653389b7181e03e4152818317fa0abc60391f317ee03d403a8bf5182216e42c48152816b299c23386a50d5a1c8405a81a117ea166c2978c110b12283a07cca67014e00dc5fb80f500ea02dc3d787bb0f8a077c5fa804320fe035406e80f917e503d60c98c10816b26dc03740a988ce02d406480cb0152299c3818c00816b18e431e84a708ca132c23380f50f461ebc78a80a9136e299c3818c0103f602d4110c18900dd07ee15282ab295a2ff2054c6390c7a129c23280a70d4a1ab405440f58c7218f425384650996119c05386a50d5a08840c4916b03f602a62948c0b09ea03d446d921b048e08f40548d03055633c20fdc1890f8a1eec31e8639094e119435286ad0e4226dc53385cb0a7e08bc5fb81df17ea06a43bb8c0703f630420efc65f01b62fcc13c81de845f1a940d08c110ede3322110cf3920ce071a0efc56f181902a631c863d094e119435286ad0d5e14a460584f511b603d44f080a92435025631c863d1962128c4db8a6708ca2fe4265802900e2032404a916b0f461e7c0c48b3901660a940ef94ad192e0aac46641df8f7620ac01c8cc1091a077c65a856f186e197c6288221193e04b411a8796844308841ab89ae844333042468467132a325c23882af0afa451465341df891a1fa401c87210b3a49442ba8c9f23f23254117929918a20374878926506720d5c6539225192d016601585310d5a119c35280a70a5201640ef88a5197215ac6868a1283bf016435684670d4a029c2988529005622940ef849901ea119c35286ad0e42172c6b08a110442283c2cd8a13038617f40d4892e84431ab439085cb142235843528ba30c1e184400c89c703521dda0efc8a500561ab423386a5014e14c429481df044215ac3908593198a2132110c6390d4a1ab434e863d0fb9077e35684670d4a029c2988529114a236c01b869d20fe213c0ef850110a5077e45284670d5a1a9405385310a52236c01b907f109e1c84391885b01aa033401c856b03be32349ab85931aba284450781930c1e271c00c94ab0eed077e452856b13aa18e450a84670e4218fc2c98a0f0b02312c4f6822103be07e466b484f88ce1c842b780dd109d216e35686a50a52023450b86a50ef62b7202cc02b00b1214e39086390c7a527423240598baa1ab43528531114a18e434e863d00b21f762808465094e1c1202cc5d50d5a119c35280a70a6214a439087dd0ba2284450985d50bb201623eec6ad08ce1a94053852924ce02343ee8a16909f165c426cc65141d1f762ea86ad0e42172c50885d9142515663ad8ca2815308f416a406f81ea070202cc69d0ebe285a015c8a50d5a1c84054802b18ea15645338cb1093232e42e88173186e15bc02c84cb0f6a32b40378cbc8f6b029c426405994ce32c405386a50d5a18e431e8465093602942948cad011a016224cc56b0ae2126439e455998ea2fe408981770ae232e2015c0a9114a00ac2ac8571114a029c2ac884f0f6a216c35689b70d4a14a442988a5136e15ac449816f181a302c3ee8c10912722944db856b188a312c62387dd8a161f7242dc84f0ad61c842c94853981205bc621484f936e213635286ad0c7618b23dac8a50ab226dc64480a7190e142c3da47dd8b02189c5cf47b5990e1ab445289b70d4a14a4644856b191a1c843da8593175e324a3dac6271925016628580588ab3415c3908c3f0ae903d601b87210c7218f4034806700b6050c07a8464822b176c627410d8d5e1ab404480370e421c8c38d863b0c7e011c7a9907f021a070c08a85570ade1562086c143021900ae05388a50d4a1ab431d8a67005618b62958f80805702a401546238c462e9c2f08bb081eb442407a46238bce176c5d440f58e42117c2ba813b246a040a02cc059170217845be40598bbe17a45d4402b8d5a229453386a5014e14a456c87210e464d5c316802b0ade15c42c980590f6a132c3ee80f5032649543d7885b109a356c2dc8623174d21362c0862700a91f7669f8d411a8a189c5bf47b58e42164c39193570d5a1a9405385290f6a34fc6a08b591e1a4a2a3dac06f01eb35346a885810b722e72037c193019a49543da8853251648c43118d5a80b31c842c986ad0d4a029c2948c8d190e322464785810c462e7a015c8a50c5a1ab453386a5014e14a456c80390c7218f44ba8b37094a050c23284cb1846321c6448c35191e0334311848902fe14d4640884f109a214c3ee8b390056))) (q (q (ReplayFast.packedGroup 6 0x18e434e863f01ae03f40378c190196326c89c87030f56044c04680a509de1d7a089cc7518fe18e40db8a8081fb1c84356800701ae006c39180ef23fe174465c8f3b011a31d4015844d0c7215cc07f9259022603f414891f91efe328c1b0880102f227e207ec0070142132c79d80db009e014c028802b089a325407e828b1936032c60c8465195a10f4229882d0f561cec11e8801192e07343e041138c7208845eb40fd9e761abc1748c5681af31d4003802b0e421abc39186390c7e32c406680d31832326c03b894100de4a9c89c87fd192e03bc0468c9519460e7422a8cc10136329c1b2834506f62cba05bcc951282325c0e6804f00a20c2489d87d90f82123419c8ca7057e3f9420e406f806218fc31e8caa800f01bc06780b701ae47845da80071a0231640678d050b0a00ac21e80c91842326c35287210e4602b460f813b18fa070c06d8189035603f41e98d08800f035c05b91e1176a01bc064802b089a18e431d87030462001c19c8a470f4e314460c8cb51982325c4ca8cad068a16146538bc7057e478c91091f90226287a003c23100de032400389410f4e3062003c23101ae1c0c05b91e1176a013c02980510056120c3d38cb5192e2654656843d0b0a11bc927883b000e0822241c23101ae1c0c05b91e1176a01bc06487230c76314460a880f12160d946328b3e8463035c05b810b8e061d0a06bc0b700de033c06480d1005611343908cb118d230bc681894119e2042c68b93f10686035c09d857681af353463486a50e421abc39181c70356068c6a985950eee035c696410b928233c46a68c690d4a1c8435787230282242c0e38d2d06ca068c1a28d530b2a1ddc06bc39f0b062ca41f28018816f02dc03780d120ae32c205bd057095201bc06780c90056113431c863b1832326c02084650e0625044ca873f200a00d43d589a680df035c0c4806f1812011c5fa8bf900561a9435687210c7618fc31e84830afa1654085849f17e611f445085070f921f1c3f087b109322fc429580cb18021c0c60982312956069444e8063006a2fdc5fe8bfb00ea079405b8267054a0baa118cc110d4a08c224ccc1117f21a940d582318462301a241cc110d4a1ab4391871b0c7618f45da84832106302c2958fdb00d6127c0d58fbb181a301c5fe8cd90b06189c1a28b3c821730fc5fc40d780de30245fc872101ae03de8b4859481af1c8c38d863b1faa420a037cbf500561c84233843d01ee2fcc06b8c110b12166c037849902162fc40cc850f01f9042e2c4802b087a2fe402780532152423c28380fd08d6066c41e8c070f960b240858bfd06863ce4602449980de1624015843d0e421c8c5fb9357031e03f453685fb14d501be2c4802b087a119c5fc86a50e421c8c0c480fd00de2fc40d581a307a71ddc9ab80a9003102b6015844d015903de5fa8499005610f45fa80f7181603345f88c1f17ee036c6088509031e03f207bc4f517e2032c6008c110e06304c5f8803308ce00ac35286ad0e4218e4287859b0a5e2e844b4864301ee0d9c1e944f597f204ec015843d08ce2fd435287210e46307c5fb80db09ea03f4608859b26ae02a40e1801903561dda27acc1f17ee063c60844998b12304204dc24700621c8431d863d057e026c9268f4d027e1652246c04f00a20d143e040fd809e014c07e44658a3a078a1cbc7210af108ce015844d1372195c675422f8e660bcc1c241e38c7618f493640fd81fa04220efc43d08d5041e3f5810681fb1f1c41b846a81ef2fec8fc8c0481eb010c62d40d5892a14d481285a281371a94356852523ed0266391863b0c7e086410d82c906bd01ce06d8c2880b3329c64a8941192e073406a8077186e1c84357872318a203bc1b2834528421f046518335072e1edc3ec8313240a03dc1d88afa805700ac45287210c7218f48a88c190082016425189b714ce119465c8bf9099603f466080990136099c07a8cb50aea18bc60f91f918ea327c0bb807303be4a1a07ac09b006e1abc34e86830e7d026e31c863f03f2090439f409980b203f42518a67192a08bc2b78c370fa6026407a826c813315bc61b86390c7a11942658bf9006e08cc3de87a50fbe026c04c80cf0006326c0f19423193d08ce61b80410d5e1a7431d865f2502314464f94bf02721a0c7ad899513b108be02c80fd0e79077e2c8885881fb299c5fc86390c7a128c23284cb136e32e439087031936033c0ef80fd196a15d43178c1f18ea05dc90087a9104e17ac110c5b9197907ee1248f6c81fb299c251870303be2fe464d80cf0c7218f423284cb0ade1cec61b8c9f0fa604b404d87a30f7603f418491df133d077e31c863f04ce51b4136405980821a7402c809481eb508c39f4059894e1e4c02c85b52255016631c863d094e1194265879319620104352869d196a34343a084950e1626f489584f5024a2fe42d480d1204d00ae452802b00b218ec45285071f021eb44528c3f136e03d20a9c12722c9043661c88ce81eb1c8482b8574816b141c30393888153141c303899680df30242878c1080b318ec2838f81195a143c65e402b8056229402c806f195a02a43da40b38d4a1ab429540a98c7218f4656849b08ca132c0238037136e299c65c8bf9197a3c548b58193033206743d4818918ea3144653882701ca4b14a5f838b196a328c31085ec80df229431c863d0152) (ReplayFast.packedGroup 6 0x4744b181c71ff226ea0e3d00f20350476807898f006e00cc90889851342422c3c688b110c6132c4a587390a921d3447a81c7127a04742bc85f710d2400c9d88919233a33bc4ac411da01e263c3a68037006648444c2854912961ce44d0908b10c61e3445888f5038e175c01a8725023a15ec641873b0f4e194411089ac838f0bbca2e89bb0ca626b40b6c63516c9047680788f5131e132c2fb900f0ca626b42af8725006e00cc90889851342422c43487d50bae0184018803500c604741348f451232320c0f092aa823b0184031874106ee0f2c9d889591232053c77f400fa01e2684007877f1375003e01b80332422403c007848d131d003e80789a1121201840e389850c0a003c08e800d0b6e0ebc4a5823112b205b47cb448d8a9e120e2f8857888eb37bc6c1816f1c6d11be0c9818b1c3911966e3818f1b71113e72483131cd910e61d493fc87a738c48928e10875f18148cb4397a39e16fa1abcdf1269e38e216bc31b0ec108868308eaa83870f2c80a40938d8230aa038c0710192024ca1541b5836a01b40e183d30442521c00982d706ae4cd4a18847f0e06113a1abc415130a263c2fc89a0844306d403681c307a611d4110835685af02f437b841305ae0b4435a821528f90d5e3a580bd0dee104c0098035006e10541cb821508fe51f429392830d421ac425786ad096e14c416b846f05ba3394381865108721aec1d7835708ca07843b483b508aa093c5b092dd1f260e340a483db0ebe1c9c2ea8547090609c404888e50c062372241c7ef0fee217c42185c309ae024447044558c6a22243f7906e86af0bd48d58357039206f21cbc0bd0826004c20a92a305a2092c35a825304ba0b74a3e8b61089e19ac633926b08ca10e41cb83af875e243a21cd1491301088605e841300264cd4a18847f089e085411043d3836a01b42418439036a01b400981c30826123408c83d31f1e115423e448d890606d4036848d12ce180c4b7448d8c0e18644be4483836a01b420a897708ea261430089a088eb06d4a43806c887310e44c4860712d511be4af85fd12b9119649e89350bfa24ca22ac44f042a1cec1b144398bfa184c4b743d38232165482f872522290ebe48c860312210e5e32383ab10e5088638182d0838706d403684150386088491b839709823bdc4818779120d0e5e47c8607120508860da806d006600dc20a8397134218141104397836a01b401980370c3a182c908897c8463059488d41c3836a01b420a81c3131e23fc3058988838706d403681c3046109a612986d5240508c60198037082a24243088221a42226120e1c6170bfa240a0dac4150082011c0e181b512f23ca426082071322104c91b85ff134906d60238415038601140da92370826125c4c386011349082602280430e4a0d92103c04500821ad435482da8387011402080430386081c104841305a20d8c8d882dd06ce052411089690c1e25b40ae88db129e0e9c1f2843910523c441b6911d12610886303861912fd082610488fd0c3223ea104c61d0c3e25a2103c047008a010c2cd87250aaa0d9420982070c2e187c4b6420791f6184c48041c3808e011402086f71e52130494182db0826070c48085fd1209070e30b860b131506d602380430c2a186c4c88f89130d060e24d93f481fb01ac23a821881af030c00f801d0102020c330934108f902de0aa830525b102ae014803923d9026e1f883e315a101d67ab876f083d01662b18726809f09fc8634007800e4544628404980561134620400b81fa00aa003c00b000e00ac226872120ae15da005cc3f000f001c015844d0d5a1c8435787230c721a7431f80d700b231d406d800b196203340698c191936010403b894100de472c95391390ffa325c07784fb04ce3254651839d016e15b465a8049048a3db422a8cc1013612846538365195a165c1bd83450b0a2ca2024cca327e209a44008afb0766279a005c05918ea036c06b80070e421c8c0058017003603bc79d80ab00ea12ac0fd800701ae016463a80db00161c8439180ef00363cec3ac80491936032c60c80ab192a005c03a8183192e07340158465195a10f405084cb009e014c02888010f8220b42294075805611343d58074830712ac11e8f6d013102ae00d91ff19720a442ac4075800e1c84356801b23fe174465c8c750c7201d42f385e1179d01d665c86390442289a024c01b23fe32e463a802b089a1abc39186390c7e44e4381809f0f56328c1ce817901fe0eba005cc75000e00c4015844d0c7218fc0378c1918fe032c03a8c9b22721c0c64a87ab0092002c0238bb5093a47840db900527e2200452840498c7e18e489c802b089a1c0c3d58c7500de31fc01886a50c7618f40228a4703062274013911b036a295c4e683b3029e328c539828b09e20292005c02b195a10f4660804900a200bc64b8995039a002c3c2883d0fce488c055820680b3001c015844d0c7218ec31f80591962070c562806f008a011c60c80cb193644e438187ab132a26a20e1c02b000e0164658927f01be03f2089c02b24fe03f6226839680b3001c02780510c7218fc02c40d7800e013c02886390c7e035c07e8cb100b303340698c19193601bc60f9139129a016207ec00701ae499c046802b089a1c8493f80fd01be15e207ec63b158a01bc0228047136630644ca80cb1199035e003802b089a)) (q (ReplayFast.packedGroup 6 0x347ad47f3801a3d32013c00d004d01b6006806c8fd71d5c3aa81668fcf1b842d247e1834a07123e9c2030fa51f7e37393608fbb1ca47b847d9801a1c7c182830304ae43e23e9cf991f524dca3e5c7210e3a4f223e2c00d24ad195e32b91788f8318349e643858e620e123cac02d0f29169639885a48f7b1cb443a47bb8d964f1a3dbc6cb27b91ed63ab90d48f67176c5c540b58ece02d23d8c3eb12351ea60ac939483bf121c0ef47a5844649723d1c63d28cd1e7e2a694788f3b04f409f87448f2f1d243ce47938e9a226a3c8c74d268d1e1699c8e668eef00bc419475987be204237bc28924cd0f0e1e383c313e102c61df80b08d9f44141e5910f0ada1d8a34cc00d26fa3fda34bcf7300b11a0e2a685ad0ae919ee3188ea28ccf422c80588aa8a533fac81f853f096e1ba431e863b00564934226852926ba02fc17292a68cc700347f5903f048e14fc37484b70a4a49c47a687210b6241542ca46619fd640fc123853f0d921ba425b84fb089a00ac7df938705d5195e00686eb1e6e19e4404864d1ed5194e1eb83db071a0cca15ac2f51fe9003e36482d7207218ec1538d2b2346003c15a8f690e01193e83c90890182151404086eb24e918b628380b5271217ec53b4621801a49122f6d0a9018212dc90b40b187720ef44e840058f6220dc058800508d517ae28e80c08ba30294050828f2451170e2a68536862f003439e83170e8116e605e86f7081a42aa2d4c6190c3e29aa2cbc6dd2961164693586668b0f0ab41558eba8ab337346e482a91ba914d629a8be70bca28f229ac5e30bd228ca28bc5870cb91116006871f20123f7a10ac21525461112011c01f004605aa284ca7f149e0fdc52a44f1835e4bfa266c12b0211120e006806d200a091c39f4061801a3cb4a1940378d8a1a04327403590222094979403386be22741b04031801a010c445400f8d921b942a1867b0e0900367f2800d2036003a009cdb31bea0abc6fe400f806e004c006800f006600c401a89bb124e13c44b0850909063c741e4891511e21b0c12682df01224f8c5ff8c030fde4ef44b99199002613c44b08037090600cc01a8f1d079224544788091001e249c16f850900c200c40e08d788907004c4aa8509006200d424183a1074a0a6448a4483802600344dd89550a2e251c266800f124e070c24144cd8026003c49382df099a245228bcc67006d142628484cd8d961332284c00f121913d612683b126121e447c844f18d9213360098846806f003401b8fe5127912662a485c2890742fc4d840378026003400780370b76120c4dd892713561dcc39688470d962454a3992b903c20ed44aa87f3081620348aa894689073f948114455a55209da158c3df21c108c63af86d507a1070e12882b080273f9400689a1001e24ac019803700263fe4908898f12c6261484588650fea08c449e93b1038624644ac88f528224d6a118c00d0026263c7fc8963134200dc0199211130a422c434900310ca1fd432989ad001e24ac29192b912b2445c48c40658636414a031c74d0d310036031800d0906194c3be87670e96003c01980371fe60e844c9892111ca1b840099211131225f411884b30e623c7c95b8951222e2442008c6bd08a90036006948f09061d9c9d8948c801b126424186530ece003c0188267121a018c006892511d224dc16f801080c7120c3be8ff912bd00363be800f001a018c0078267121a1df401880351b120244472400d8932019400644998906003c1f7891f03862472032c00f0efa018e16f8920801b003c133890d09061d9c030803100c6019400688c9123a0046048919d18ce10746ca400d89063fcc1d0800f04ce1b1c8d3806100c6019400688cb11da4674633872f11aa2214468400d849a1b8424186c70d7a18d40078267121a1d443a58031001a004401b93e301221fbc6cb8d95180222242668643095e36646cd86f90d6e0e2413244978b9205aa246d44f2899121637286791a5640e433191a304fa198428b84dd28990b5e372866284430bbc0b641b58d8e19e416b873e801f003c3b38033006e06d490884850ca63fe4009899304621df44a1897d12be26242a484b319ca523c47280910bbe08842de948d10d246748018cef12a1121600784838ef6266a110c061006200d4031830903c20da41bb8d8a836b003c0da877b044106d60098ff918ce018c0308065036a003c67286c7291e1d841e8911b02921df44af898928c62392110c48319ca2454633893903c2211c364896119ca24542428c67006200d411094911b1912166338939074249a41d18954890700dc2dd89aa81f300ec07c42698cf21cf2118c23112fa17f44bd42318c06183c4c44221812223c20e3c03b2125047658a86488027153c01980370905003e8078033002600dc908800f023a153c2bc89a10baa17c42f789bb11ea258c35f84850b760244a4589ad0e521d7445788a910823c94791897709824cd4790853128fa05240ae84d71a86256434b885112950476807898f006e00cc90889851342071c4b1908b0f1a22c443282bb10c6175c08e8c67127a15243a68019090a16ec6a190eb135a26d44dd872d0c8e4c543a886c70cd60bb43af88030e79071e807811d18ce24f44c78037006648444c289a10bf200c4009803500ca1b3c4d6848526ba350c0f0897708f63ac44da411da01e) (q (ReplayFast.packedGroup 6 0x32fa4d8c32300b125061358e5091e3360c0ba8e36864b361c71d81751d0108d61928726807300f401c8dbc845308a411a8e5491c7397c1138e76903739d41138e5c8a5b079c05144718b0a09e429684708fa308e410b418b9b7e38bc0c58e0e8d1f44dc4f483a513a111be0b881751add119668f8de887ff0f4c0c8818d1b710006155800087f326c471d431d863a11bc232431d9b7638240cc8e3a836b0db48524151a76205444738ff306361cfc83388ce82a343040a88ff306361cfc33581b5063a0fe417c82fb05ea3f941f983ff0efa27ea1ffc3ff0efa28ea1ffc03707fe1df44ee43ff8e6e4eac2ea874f049e33bc41088231ffe1e3440d877d13ca28dc47b89cf0d7a4d8c50c8829017a0ffc347889520c6288a1ffcfff0c6e19644788467141a14fc94743f38efa28aa0a8c189038a06241fc83f305f20bec17a82f705da1b1c7f981b527560e8418d85d50e821cfc54787d120ce418c7c6816707fe05442ff83971c1238b47148549068627d21ffc8e3119d0c862fe8a1a863b1c7c3918725063a0c849d88f2f12810fe617b89ff0efa3f9450243f588b2009a1f9c3f505ee0fcc17a89f307ce0fac387878314090fd61f982f507f20fd21fec82709fd0fe61ef83e10f06277a1fac3df05ea0f944fd43f385ea0ffc1f983f907fa0fd44fd43f9939e0fdc4e143f385ea0ffc1f983dd20990fce1f983f907ea277a1f9c9c107e6270a1ffc3dd05ea0bdc4e289f307fe100c387904d1409279e0b5945f004d278618f8f5490f721ec8d349d98a924274a0b49d5867a1ed24e6c1410c411116391844485671fd43ff88f104ea45ac15949bd80821f12039c49500e504be09781311bcd0c16967830521e126ee02081450c4126e615e9292936f088449749b58de24b4210dc1d7043526ce2da85b31eb24fea4d8c62b1c6926be62e8a5a92f71d9c4d0897a935b0bc41798b00935716d43a249a990fa3ba2488c069020624424bdc97b155d269e50e860f1449268e571860f15d126864d085fd0c062a9a4d0cab10bf22ab24b1c9631dd1267e5b385f916d9266e0b78dea9303025c4c04997a8ae05aa4c9c98f13964f5452a498f931e27fc0a68b68931f052c0a88a2492df25844b78a7f178a18445ea4989808a08f403649858ada461a1c0c14f075a4b5c1c041d383a607f24c0d0bd02d525f60bd8df292f7183c55449798d421a6c80e4977a422060c2e1497592ea17f43018b1092eb2c643078b1292e72c7c58d85f9162d25be4b6939d14e125b630b93b492d7487430b861f1421259e3078613141d0eae6bf8e7902f637aa02bc3ab00ad258e3198eec92bf1b641d8494185f251b439f45098a120ff44af426f84de190c49743b1876225024afc95f169525864b0860b0c0a17fc5de496192c229dc2fc8a6e92c3180c2fe8a6a92bf0fd45b9495da70a1cf24acc95916e62d2c1f98af092b325645678401165925661fd83f71591255673d862b1d010d1e1008733068d20362a48396823b18a4744405785e2015c8be866b1042207c3a282bb101a0d9c08e495189663d0a4a7c6090c0a2e924a5c94714d229fc3008a6e928f268c30586070c06298a43ecb7710f902d605a85fd0c1629924a1d233246a05aa43ec87d12522f524a0c24f0d86018a49ec6c311e124e659882ef161124de16390790d6d198ea36832e8a53198c29493d2926b1ba48e049338ac23dac629493185f207e2497cfe515761df455943a386da1cfa1bec2f107460df2464c4c5119115ce3938573089a00aa495c0df02c9249e0bd8d7a924b249410b445788ae16cc2bb492584762af232ec34d0b121972490c24304920cca48fc77f17b90846414821125452476178816c9237180c2fe8bba9233119c16b49158c06183c5e94911a7ee15d2487c32923d12436001832f05f2085a3dfc2830f5f48a492d453b80764a742459090860b0ad48f4410781a614ea057c39d1d061c8c182889280070bd41974001844a1efc3d780af0002000c083490b87f6449a484c4b30bbe16f2483c23f065d240e24e851d0a890e060a78380920319e469591a3268a1cfc39e8717895205140304381917e208c1bf87170701162e16b867908ce1cf42ce858a90f719e46958d4310f6414a389c733169d1a4636c92ae87030e5c1c087130d2108de11b933a91ff053c50c44858ea21b1c3af8ff3090a469a43dc247047221ea368c3c90da120c6845814f106123f6792883e91f702440a79413070523e63bf8bcc91eb1b0c3fa884101223caa478c74d281923b6408844a91d31a0438248e5a3de0e0a368c1f51e2e095c368920d25e9238634090ee83df07bc8b648dd80f2058a3e9c4010fa52356395915491a304f484a40b994161ecc5e9400d801a02e207ac00d01e90cf6006833c86bb00341ae48cf801a5202466c00d28ed232600693528547003415148a5801a4b1a1cac00d07291936006864c913b0034a0c489b801a4422449c00d21f113de00684f6911700349934885801a3c9a43bc00d277121d60068fdc90e7003457a485b801a46ba42cc00d24f1214e006927290a300348d6484f801a3cb2426c00d200d211e00690c8907b00348ab4557801a155a41dc00d228111260068448906f00348254833801a21da416c00d201120ae0068efc905300347e04827801a3eb2408c00d1f9920060068ef48ffb) (ReplayFast.packedGroup 6 0x2f1e3ab90fa977735cc0be8dda975f1d5c1c6835d0e4d28466b3817d1b5d17ee5d785fb143217f450845fb8bf6181c5154baf9466284c3098a2497530aac6c94ba79b2a0abc6c84b0196023cea5d1c91b17b92e8635a81d91051286e4bd89a1157110c673a84311d0127064e08e7492cf2e844b38a110c32286a5d0ca231456183450c4b9da2ba02fc8e592a7096e4f5a5c5c44d00560b3c16384e2970318f431d86ad0d4a50e25bfcb951712183c5c24b7d997a11cc65f8f62934f39a40698ea288e73aa471d81771b0d0b8e171806c86430c84519847314450c864d3847306412aee7408e3b02f23aa24e9cb7d13a637c40bc8dde93a72df44e98aba96fb37a44e98e7e96ef3aa471d81731be50d5e1ab8b771aea05f46ef4b7782ee05cc6b74b6b926207fa5b2c01d03aa315a5acce391c36063c7544b4f9aea35cc0c78d86967f052c0a68b6a9673037c0b54b378a061ad40ec8826965f01042414b298bee2c662a785d2962b1cec3534b1387ae0f54148833294cb0a441998c7a8d4f1a9c5324ae1926e3cca118c23107a92996570907c93bf38d44ef8dec8cc7198c39f43078d561a6c14e8a65060d2c46181802693a705fc0b98e2e877b4c444e983bd14052c0636b82850d6d2bee63f8c7495eb1b5c12a829c951b44dc1dd8a8c95c310cc7304a61857e422252bca571cfd1ece05c87b294bb02e41ab49b18e563e1a33fc3290e7d17a609f87530ede1a944d845e385160292032c72700ca1cfa2eec5dd0bc629842ec8a5c8b0f19fc03645598b0e15642f48ec295bb0e6c1eb4ad98206425400d8f3b13dd2b369618faa800304a4000465f8cbe06da563c179030235d210dcf3704360cca54dc3bf07762a6a08fc139023d2b1634e86ad09f527be34e86ad0a0524c6498833093b702c44ed83b513dd282e41383f50a1d24c64988336940f0e2c1eb47b39416281c51245e9855e3aca05cc7b3017217a42f08b88957b09544524abb82e238e2559c0dd27b52a9e19883370e460a52000c34300012a067338e7f086239ca53bc2f9066500fe01f803b1c2929ce101865c94df04e42cd428d851a34f2237cded02f63602232c46508de4db46ef4a6b874e0efc52c4a678772280a532c69b0d561a949d3829c94c7016419189d094af36140ba8e38847f08fc47f4a519972328c0bc8c748b0f161c2ac49c59cce27146f24a4d865a0a72523c2390435289e34e86af0541287e2a792c30f424fea4d8c9b12129285604b838b278127b613f828f0d6d279634e86af053d013609f804c893f127c4f28d6f030237c24f2c17f25fa361224fcd7d25fa37a2149c49f09010a06140829293bf05bc6c049d1827e42524e2c17d1af12706734842b1d19267e31a863717d524be3d88a4d07ca294a14ac29524bd23b635093428a1f23b4013430f861e378c6f3830d1bd111467518dc30a1e3a62227d24908a2113a136c7ab04da24ba1a0c341068a39522eeca5f14e2177453e45e38bae178c53a4415882a267c95280be933f01dc32f915c87ff46f48e18f7e87a7149c25f847e832f0f4c1ff8dbb032e38224bac33f1c1507f60e981fd089f18fc393430f889e0c3c1888e4a82a716140a948e38d46096c1299296845308a44714205839a08120f4c1e9066525ce0fc833291ff010403647f3847e091419944a7894e11048b846a7886a41f216ac25f210a0b5208fc01b023d197e3c180c28b37039408f458f85520ab46d8441b8592106a24dc1af1fa111e6364941a81ef03dc4e044738c0617e4515440192ea25ca08dc8a10f72197a07bc0f70c5603dc31990571abd03f638e81350286165207bc7550ea2355408d80f70c0617f423980fd02321002239cd550eaa1d4c35886a70eae25bc43e8b611fb614ac57081ab18bd03f66aa80f702361d5438e86b10d4e1d442cd859501fa14ac4ef40fd893e050c3aa871f0ea203f4200c77920d903f60d58f9f0ffa3f1207bc11b1aaa1d543a9871f0d621a9c3ab80fd133e2db42ff85fb14b62d7c08c852501ee11cc4e240fd9aaa1d4c07e8d2f01ee100423c81a5191627942fd88fe88031d543a9893a81ef35543aa87530d621a9c292852b035625842c7871d01ed03f608d87530e3e1ac4353869f07ba1004292852b13a23f6c0d3835f06ca050411d87fd05461fcc07e849b08e6353c6ab81cf1a763c6c8a18cd50c862f224e8cd550d621a9c200852507ba046c3aa87530e3e258423994bd138b0d7c1b281410ff910066aa87550ea6100423c893b8bfe511a23cc7550ea62712200cd551276046c38f83dd0e3a3e7c08c8fc50282166c2ca823b0545046e6aa89d1023627b40d18c8b034e06ac6978d550eaa1d4c3588fdb080211e41ef8b45029e27ea23ccd55080231ac3aa87530e3a1d5c598899f068a0d0423c8cf3043a3462200c7550eae17f450a8b2b08022b3250ac3f707f62b1a4facb6d07be2d124f6cd550d621a9c29589d193a217ec30389e58ea61d443aa891e93a335543aa875113a2277e3bc905893a3046c3aa87530eae2eac5af89d111fe322a4e8c75316761d5c5af81a507be34ba08dcd550eaa1d4c38e896101ee35543aa875312c21ac435381350236006c0728c8b13a20304292858f8b1e18a46a749d19aaa1d543a986b10d4e14ac61880b5032627163168a689383270465949c38d3a1ab427f49c18c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7a121c24316d507460e894a099371c0c39e4c97856e1082649c6330c523a8a646c18f032a3842645c6291c750d660738359024532265d88b4915de1f4c5f14a13942628ca4d1c9a315e12ce603c8b389427287430c8a1298d7251c5e28a7f0c362eca600c54912112e3e35c8b8e845f2f4c5e18b711692053c1174b2d99162f9a284cd7d02ee38ba201c50916e629542018b2c8a6b14d45ca4b5d86863afa4d0c12b134127b614a891d923a02924d0c1311c1925864f692a68ba317444f6891da18e079a0c6ce3b031a3872466c71f06bd20ae2a08f6c875b0eb45ae4733825238620afc04902bd1c5639887331679173e54c8aaf155231ac1f2936b02d1149e29f80c288bf1d3c48e438587c62cc2135c26b1c95057e3b1815e8607117ca4b415f870a149c415815f02c24b0c01383031199149e21a8c350a4e10d44d0914d12c20e1438a8bc5180228cc2e78f071747499c55ecc671b3d1c563bd83e51daa3b6c5e187150b9e3b7c0d785831c3d1c565e187151761268621a8c35070a258455e8527086a26845d1877b178a30065d98c01216e42ea600ced905ae332a0f6c1ed006d2e8e5f3905b1dbd2af63aa84c1157a31fa4d0c3a91911149e21a8c351342149c21a83851746300212dc25b287d30065e18be70e2a45845d84715956e0f9436f9373117a22e4788871521ae4c140a48f03172526861c2843513422e8e3bd853515371e845ca49a1870a258445282550866149c21a8be720b63a024b0c43512c229f453f49618a4e10d41c289610ef645844d049618a4e10d45e1896117cd26865e28bb314fe186c74049618c3a3a02293d3af086b10d4293491b86ea30021dec3bd26222a6a318c37506e618c2430c8cf0e7910c62188e688c63150c036462f80d21512293cea90c523a9224dc255004d117e318862f1d3d10d63128ba288671d547f1438588be0e14646891b08663b6c21a8edf16fe3b7c50d80a5265a0c8221acedf0d96095c3ab896f10fa4b6c7c987d9015e434c24d920d1c3e45e42c18eb720722cf45e0820315c510ce48d939f191a117c1c288610d961f6481d90d3086610d47398e67106e0b9421182570eae31fc25f86cb0fb2434c81d80af0dd24b6c7c981b128ea483414f9179184240e423f85270e061e7424f83211d51246e22f8e7f191a117c1c28ea9123621f44b0875706420f141e3840113424bd412b86cb02aa48340f58892991b117c1c2866110c321f4754445f9926117c6468860922b3c1c43e486197ce2f4c5e1860f1d01117e1c28c9308bd188e39888630f1a215445f858b0d222f8a22fc75b0f661d5c5e18bd317ce28c42a489150e620eec1db8179156e2c7422f90cb0c460f7425a886127c9324e64b875b12362e8e3178ea688bf1b2c23c9277261a116422f828304b2216464d8334870b0e146498ca91cfd246e48d8ba3179932ae3be8bdc99531df4a2a4c9399260e14654877d16f532a61c28c97070a324c1d3877d14792e8e2fc8ba2993703fc08080271842431264bc62f1cf9324e3bf8384991f19e49a84c878ef62dca1c2cc87191e39fc6468bc316e22f4c5f383e5220a2d241798384991f323c6438e7e991f323c61acc3516e5323e6468bc3163a2f4c5f382f107ca0e161c2814f146132363bd8c8b990617845194c879916321c7544c8b8eb62dc4644c3a71461321e64083a91319320e3bd8bd499032d845b943119c063b341888eae98ff1b2c7e14c7d8bee31c4953904e98f74e945194c7989ba1a7ea1e80c28a0b1a7c282931e83d30be40f44c718bee15ac9ae409d813a282a637c1e70e1531b67008e3f02de3692635caaf0bbe2a7a634cb950bbe2f52633cb9501222ae2605cdf31b0e05bc71d4ba99b5638140b78e428f231e4415482ad1ad11e465d48d6c8b1f163c6fc82ab1b6d1e163c28e7289ab007499b80c289a300ac26a84d118150ace3c882b298bf4dec58e4c5b91da0a7412c850e979f094c40486eb179d316636680a498971ba42974c49895a12a438644938056124c2438d4a988f1a9434e8707188b1cec4a94c43965e26f43854c4187ae30e66188c20986b1dec5b84c31933a1dec4d24c2f98420f6a615c77d246d1de63bc88f298530b9c0364c2387ae3086174806c983741947344c1586d20ac2609c4b1256d290e1f283ef1485304635086a90e15303e22685ba94fb1dec53e4c0d8d0241ca604c1bd071606da602c4dd0e15300e1f0940298030dcc0364bff808606da48bcf1312151de63bc88e68e27245c1fd940320062304348871312152ff600e93ca94d31aa434d942f0a010b063158ea0856f0adc16086b69393064c6e0469f8d3e1ac427f4877898e21da4e3ccbf18ee064c60d49ad997e31dc0ca8ca892db18b44e4460b938e28643058a12929f0394894462d8c5a28cc30b8a248c5b17fc3058a2a816b18b49c480b514d11f6639187d89273182c4a74901935a24e22fec5fd12d9125e043849688af154422b46578d8e2402309c0450cad16a630985a88cf7189433d4bfb844645ba07dc12701f51b3637486cc80c312a40304bf787ce51924e4c9c9139e17f44e5493ba71202d449d4bf5a216509204dc3ed01352c069148b0097e70f8ca164bf1837a4b94072802697d70e2c63d836d08392f5e953828524312b4e5698ad50bbe2ba2569c5e50bb62b4a5e7c98905a5) (ReplayFast.packedGroup 6 0x14d45d142b39f4216e40228c28853f1cc408f88970f1a22fca2c8a8928c62b5208fcb89155e2ba4079d459116a4f8a032cfe520ae03cc30c8065143a0c84512811f14661cc447385b50b66509c1658c2913ae278c2428ff928b209343708a2f141222f431b893c823f05240328a1d0c3228942a48a330e620c8447380f305ba06242da85b3184230a44eb89e328b2093437083ef117a22e42d28fb30baa17149d5868b0d264e7c1594065823e03cc82b85b50b663fcc9d58ff90bc6157c2b6806520661d44597829e85970ba461088ff17fd019608f93ab0abe3fcc2d985b50c3203cc82b82cb109a019400c84cf00c22e02032cff305960192426c87d197a01923f3c38b083901963638ff30ea22f1c1e8931f0df60192149c3ef0fcd047e149861920d603cc82b85b50b66047c4268891261a11cc52e87b316fe26342b18a570d7e1dec51a8c2300322f546148c21221612cc4d18a1b1696248c5fb8be4912321dc4678c211fd6029243bcfef23f521362fb884d18f9047e2d985b505261864079905710fa30e443b836f2092047a43bc4730ada302a149c61901e6415c2da85b3052621dc638930d0f663aa43d9898d077e2dfc4488925146a3082448c2cb2742286a165c2e90596308243bd26722ee21367f78c20852716cc2da861901e6415c43e8c39273e3a0414983db140e0e8c9728a6f18524e42408ce31133635fa3c2c1bb112206da34fc41d272118d61ea83d705f207ac199461981e6415c86086350c32509a31ac5b51632131c3568f210a9e1d5443b829f057e030a30cc54f0f4216cc30c9161258641a435086a9289a1a044d98c31119118660ae80f3199a1e842d985b520ae15b431a861918820a8a31ac5b50b661e840a4815d0baa15ac2dd8635186a1a7c4ce84828d3f2e3c3bd902d15e21ca41f0900c8c6b30a402394308c3316d42d9856b0b763bc430c877b146a40b45ca8bb3185218d43948fb715e115be3908cca82df379c6bd816f1c590a8e4be8e8081e7415c2da80f305461d449f493ab0d8e3fe42af856f1836311c39d829f0e1a1c1c28f922e8adf21f462386e90e0e233c020829e860f2aec3c28b768547509c153905701e60c1c2b7869f207e1b24151870d0e0e1a944088b7714c62aea408c56d09de302a151c73b05451a7e2fb869f157515be153905701e60c1c43e8c470dd240fc2b785f70f6651d45318a56900710dc7334785997a298a34fc5f70f662ddc6b08cbf14c515be3d985f70dd2297405286cb19764bc2183cf2116321e849178c10853f06ec0db915f210d03ce82b80f3060e43047fc832118361cec14f4307a84e03ce2d985b520ae03cc7f990c11ff20a7c34388cf0597250c1c592e4854721f460d429f8d8e1c3438386e9245d0a4620e81bc81e7415c079939f05220a7c1658925207e0a8a165d39f18fa0a8e43e8e80853f0a4407985b320ae1e8496a829f22c241a42a28c10853f2c542b687a102ba16cc2da870d0d4e48bca4a86e90e0e1ff44bc93eb106e256420e83aa852303cc2da9057140e0f5c1ed92e502ba05641c6835d05220a4c38693df074629bc60489bd06e60a7c81f869e853f1ecc3c242938e762042148c2a7100503ce82b86cb01e60a44353873b292a0a7c03c86cb1a560a9c2d985b50e1a4f7ca4a880927a245dc275853f01860a6c35282930af246d40f8917f05450a4e40485b30b6a48b439f8f9323b20a8a148c6cb162a1c34a4a927f053d03ce3658d2b01e60a442b791b501be0cb41e48021004605aca1b801500f2316a148c29301e61b2c15385b30b6a415c0058307207e21f4a0582850522146c63786eb059640fc8fb80790e1a13ac2bc873f0aa22fac3fe81d917e10c1e36582a70f660c1c39d884d281621f43c286e9142921363d9851b14ca1e12183d3df292a45dc63f884c852703cc82b855f0bee40fc43e829305961b2c2d985b5292a4f4414e86a5060e0f240f88942860f2f1c1ea4293854e49fc28d92d30d4a1c9a079c2a720ae05742a7829307aa45d42a782a702ba0f548bf8a6f11c2055c2d98a1f01e61724958841d037a153c153917f0d9616cc2da88a700ca0c1c3438c42924b1ecc96a8edf1992367a408c5b30b6a281c1eb83db25ca1d5c0ac835d175e298c40881e900d9213643e940a85971cec60d406587461cfc1b9806485270064267884c81e70f542d98079050a0a4414b8c5301e6146c0b58b13002e246a079ca6f00f215ac2af875502ae17bc2e491fb01e6472c35b81bd083a4c9416586f125820a4c4f3411fa54e3cec08f81b692470a9c81c928d03af075c49242a380da0a8c625892292fb25f46c34ccf90fa11ca30ccb630c322dca43bd2e50a9e332c3aa8877037133363d09177014201f458c42998e4a0a62665c723109a4d5a43bd087163221dc4534cc996fe024450d4cc79bae3b347628e251d7a00060658000855f0ab41578eb4998b1a945da852e96b71a8435487048d6321f476f452b8d6214aa30cc61916b526668e28fe892e32bc41f08b72928b2f540a78b72924726644bf8945134a25c43e98922831f38bc0c78e0e831b06347464cb38b06160470a4c8d991a38c40cd8e08995f36fc0c98e2e99531b1c65749e5a2160bf414c49c3805611344e14299908e0e7a11ac9e5046a0a622b9c7230e4215ca649c24103ed2dae6498ea70c56)) (q (ReplayFast.packedGroup 6 0x4eac7f9887b0baa0e2c21f846b053e0cf49c38207015212bc2e0878d117e11fc1f5869128c62e4223fd46316650a7e14f868b0ff2173a235d3ab0baa05244898aa9156a0d7414f86d9015216941f58a92887f3fcc1c5898b17122abc08f835d012202a45a183eb1b4d02a63639387233a442c824844920e207fc99b4055a5aa052436387570ed621f40548b7f12f61ba436180911fe640ec32b838b071e301c6d186b7097e11fc6d0858109162ee402a8857106a077c2359119087e51c441f445b80ae445c179c34700ae019434482f3099e116c17b857f220a09a496c862288b70f6c9a58fcf0e2a116c00786238ef62adc5f18b4915de144e10188b6899f0d1c344805700ca0524267910504d2144c3bd8bc317a62f8c5a485490db20fac2d286230baa19843244513a20a05243d9877b17862f4c5a48549112e0fac31144cf82920bcc1a3868900ae0f6c28986c90a2e469c45a877b17862c745e98ab715de1524a2c8293117a22e42ea82bb1f66133a289c3db273e17dc49242f3868e1a2402b825705e64bd496e871508b6003c3bd899d163a2d245f1889d07d62bbc3488203261622ea22dc77b17862f4c5c98b490a920fac311890885e71a240a482570eae0bcc3bd8bc3133a2f4c398835d24ee2ec432486df096a21943c68849117e51649b98aef07ba144a0f6c1ed0b76116c01342f38f661dec5e18bd305262bbc37582e525b60bca344c77b1319196625a8f95282d0d1e02b815d27d2015c0ae8f0300ae05740328f21068e0bdc9cd910504d222421a3c05702ba3c8432c874b00ca0d1c1ed934b1d064e34344877b12f10d1e12b84f5269a1c543bd8bc3163a2ec45778b4907de51641b482ef0fa622ec5f18815068e40e2344c681006e324c3a246598ef63bc2324cbc317a63ebc5d845cf97723df45c2457f8e2a323c45a44e3867a02dc20684e3270d145e19e80b7081a50f48dd8207104d13d60ae8757067a02dc20692b109c751ac1fd446388c646da267cbd3122a05242e284b5176214fc364904f254e4dc422684630c922f7a1b2d2e906c9121625b89d488c3102417e8873208627921fdc4c7098a0fea104c40910e6442c104885087f7081c013437182ba46c442d4063a7c61fec876405780ae3fe402b86c700c601945b9837119022d8c39884cf0f1a22fca2c8acf07f61d84882834d07a10fee5b993a90d2209a45b74371a182015a1a6c6eb08260b9480980bd05e74b4c9e2880882d315249f34063874e015c03286c727563e347fc85d500c626945e28b95128a2f542a492f310d21f5480187591dfe4ccc5a58ab915e21bac40482e50e821c2c1b8862080c7015c9d585d500ca09a436388b500c64ea41a693b10b9e0fec375816917822ee45c2863712bd05a6127816916862e245e882f3279e1b64410881f20061fd47ff881511824c243b682dd086e1c1c1a4866b0b1219621fdc48505be25f40b48b3d09ea2e121a6c05727524eac2ea8ff30d8e1d441e8808d07f622d424286e1114620848018fff11821db4200834d167a30545e0434d8dc21db412881690afe29cc5a1406380ca015c13493ab0baa3fcc88287410e7a41c41e883710d0a0d3449184850dc20944230816917822e145df86370d76018a230c98b106d0fee375880905ca094c95886850e161514a3a93eb06cf184c476434d88260b945e7422f84621d8a108c41304a608449eb4057a6fe015c61a40938d92413ca0486cc80af0194134809317c62f9c4ce834d00ae44145a483f7045e153c39e866b0d0a1a1c1b394311ea615dc080806c86cf2f9c5e18ef117621a447d48c1680af2f9c5e1806504d22c741b38b4907ee08bc1ea8517156e015c6918bdf176216ec7a9943086cf2c7483883d517be4e2c1f28057156d0d361348be315de0d348828b4905623e441b388210e8a3ffc87a434d97ce2bbc1fd826917c61cbc36c899d1786138c39e87410d0a20da049c065069a44143a7877b134a2f145a583df08c22d2c179826917ca1cd439486890e521ae45a582f300322694375854f133614d40498ffd1572092c36582e510124b4c99293c488c340b434085bb0e8a118448d474f84d21dec5f28af11696070e1588437038515fe5768bd10c1e242a1a6c06504d20a9c1ea834d0ef62f1458f8be505e21cac39a857f16960f7c3a7868997aa2cb42a486888e9f2c7c39582f1003226942a7851713362ae429a80928aff2c7c838873d0e822f849c5866b06ce1ef455c45178dd61b2c17282531012440414d91df19310d363a789230ef62f1400c8b1f17ca2bc4178872b0e6a300c1a68821103e3ffc98a873d0e82151c335834f28a215fc769434d96961ce4480874f15e2256412888a30dba080c410881f069a3ffc28b931491473e444518afc933717bc781825b21c62212389c2011f3119768bd8be089c72f8c5a48aef18be0944101871310423ffc32e407d814a3cec48e84e509c61b2403e84fa92fb2ba45a181c317a125e655b8b9317622c745778c1317bd25c612e93d89247248c4b8493d91621f745f048918ef624f243bc6e90d9621dc448912b27a124f66448bc292474e0c9cb4917a7021c12470c6eb05ca4b4a45ac7310e5e2f02426c3fb122e228a345cb8527c62b8a08fcbb90e62047a30cc3cd2259133e5b18b5518022da2242cacf15d22b4c0b48ae28597) (ReplayFast.packedGroup 6 0x2c84607911887eb173c1fa8ac117ba2e6c36180910a9217e48458f4110ca14c415d88410fea446422685bb17da16960f08647259609c21fac5cf0e56144c45788a90fea217c13b85490bf2179c7c3889523a21b04349814907ea118459a427795622e341e2846704ee09c412682dd1f422baa233c1db03c200dc5ec438396f62b04178824f029e0e0c41291d0878b169455843c388ce0f0c1e28a908bcf2b044d88aa08bbf01040238c4a8b9f179c2ed8bdc887f10fc56f45c59ce638b40bb8d7a8aff3f24382406395622bac5ed8b450afe018c5c645c186ae0e2c822445b8d8618dc12686dd08b516960488b8c8b030f9c54b457f95d60f9c5a2454b8e6a1ce45a8453584060f9c1778369102d0b2e39c8220830b2c9c1db860d0a9209743ab8b9b0bbe242443288691ffe1f541658ac1073602440c242cba7e60b9480992b10596472c07788ed0cea3dfa295c6d7179a2edc30684b50a9226fc20680b7282e17142ea814925b251ac392882d088a24443788481013a1ea45054513a1d6517455044cf87ce1b748764499952e2b2c9f18b3488ff11a44248fff0a2a4efc7cc42758db609d2231c463121111ae43a93f288cf2c9c1e08ac088c71fe49f1445ba3164f8a21fcaa527c62e0a01ac14f00690f1e551895687671ba4a3a91cb0a5506ee0de859b03750d1e79b93e0806b0f7c01a433d826e421a05dc3ef01750bce1f58b2a8597094c17293f31d0a08047cc8bee84eb11a431b85491f161f0432c8865014e092c7ff871305b509ce48d874084d3441434b910e82db0f141d98b0280c71b7403140ef85ca404c9f992b123963cdc47640559fca0152032c73904060f9c8008f9880af03fc077405580ae1b1c0b6805514662874398874b11ce01947c68ff9222e1d7c1908a251412275c2ea854909661b0c2de826910ca1e3451788bf0c6e1b643b6945910d631ec4f1824b10e602a496e416d80ae01545198a1d0e62239c03289ff0d8e05b41f293b113ae4dac882826913ee28bc95086d91042400c3ff8fff118243b43b689e314260c84a18903b08ce246c897889e82db01544ff805714662874398874b00ca27ac17883e526ee3fcc13483d1145e43041908a25109a1a442a489e311761bac172816d248628b202bd42700ab0b2c7fc82cb00aa2f1402b82f315720cf417b9163068e4b64578824d05be2cb45f383c704e61f7432e4273965a2f545f383c70d8222bc45482bb0fea217c13a8273282e022c0ed8bb326ba00dc2268be10e52512c322434780aa2f1402b82cb05e6458c5ea8549165a2f9c55c83c7003226940a4815502b20d1c3ab887d24ee413c13092a7004e11649ae43478b7e1e348bd893c867b01545f382f315721b041658019178a015c3ab8b1f22c62f5459690af1152217ca0b8bb3068e49dc130843f067a2d2a21fc6c9115a2f145ea854917ce2c7c3a4873905de05b42318be087eb1ce43cb4347965a2f545f38ab90d8242bc454885f282e2ecc25b8019134a1d5c0aa81590d9249dc827853f04c24a9c1fa84fe867b0bf4204839885e701545f382cb00322f1402b82f3163e4bd4368814902ba2f845ea8b2d0d721ca41df875d1152217c24c9417095e2ecc3748fa285e70b2c02b825700aa2f9c00c8bc50eae0f14395916317aa2cb42a482f325ba2d2c39c82ef24ee21f43c987dd22f640b2179cbc517aa15245f383c504ae00644d28757029205540ac927710fa16fc3c688b10fba07b481642cb80aa2e541a38bd509661d340328057178a0b2c19e8ab918ce0bcc36186c7003226943ab826917ca11845a58bf715e2097405b840d270e51ac052889310fa2ecc77c834988d236a21a3c05700aa2f14165833d15724fa4179cb95029205745ea8c690a920bca19ec057222e0b2e02a8b95178a015c0328be70a6a1afc1a38ab918ce0f1c21f8bd50bee152416582f7067a4b6457893e3263a1fdc4219119089a461219ecab90a6a0cf45ca42cb887e17dc5f38ab9078e2e541ed82cb069110fe5f38ab9078e2e5435f87490a6a05747908bb309620d2417b939b15e209349f186e30fde1fd444488af0e210d2655c8be7163e0f6ca2e934b115e2bc43fa93e2868f01545ca8bc5134a015c03283470bee0d2497a90cb079206940af434980aa2f1402b8b9500ca0d1c5ea85490bee2f9c1df86cb04ae1afc29a89a5163e1caca2e8f87115a22a443e881510be1f64979814925ba0e645a583dd0e720da417787970692160c6ac434797ce095c0ae84f5269a4bd45788b4b163e1ce41f3945d115a205466e8201040640e45f2433d82920bcea3092f2853f0cf4206943d040e227202ac2f31ff2015208fce69085e3a3202ac29f00aa116c02b82f3233a1b1c032887b08c2047c21f8347016e02943a0873d2136152c0a08c0a868f22d423583eb08fe03cc5718aed0a920d1a23fcad50a262e42235c74b16662b245a386c309661b8412694590c6e3c2221fcaa9153e2ad4549854907d60d1e484878b0d21047e1a3805708b60a7c02a846117122abc08f8b43012210341f580a51b4d0a7e02a845b05e61b1c1a3874b00ae1d5c3b5887d0ed22dfc4bd86e90d86195c230843f0c1e12cc4bf8bc1167a2fdc14f8ae2887f1d5c4c58bd11686018c574829f867a097405b840d28d6224a02ac45b00ae0bcc1a3806525aa01540a4919d0d8e))) (q (q (ReplayFast.packedGroup 6 0x2a3211dc16d1619081e9088f810b8507f62cc905f09421d0a031cfe500c507b607d87b923f9061e02784e4830b15d4270857682df04ec84a415782ae20420b4c62b0c663b3a0abc42f1ff502be21b816e80cb18bc0e4406380c6015413880650efe2c9a032c27100c6015447c806300aa09c4032816902ae018c02a827100ca173c3bf89bf17ba15240578b9b2116218c40a8855030a2be40f682bb0d961f6481d818716a64bac39c8cdd0b1650120c3c409021e4124036418584e2018c5ee8019081a06145db92db057502be032827100c601543bf8bdd02ae173c835818715f207b4057845483db2edc371823b07822fba0c3c6c90a9226fc00c80b70a2e50f424283db097a081c0f6852b16a62fb4165886282af018c02a827100ca055c0b4c5f9123d055e03183d500aa09c403285cf076e1dfc4df8bdd16f615241c182f1029e0e5c1ee8aff256a1bac326406584e2018c02a88f900aa1dfc3aa83b704e200640318055137e01943008bb709821e842a78f2117360f0c8c9814902ae0f545bd82f102d22b0431492b10d9631fc57f903b04aa22140c38e791cfa10741a785b518421a9a0b4c24f11ca3c02032c27100c601543d08b9b02d205747908bb704ee2be40328ac103fa4f8a032cbb704ae1b2c9a68b5305de0da40328bef05ae1b9433c91a3093a513213bc15d062905a603187a1076e0f540b48f211d0206943d38ed7085a3b220b4c27100c62dec5cd8055176e05a457c85230dc6208442488ab0a2224645f7416984e2018c5db8b7b07aa2e6c02a8277078e05a45608ff111fa45f213bc6eb096226fc2098d4317de193445586db17da4ad44258669158109c63be805484130e9c1df8b06840f102423541878346415c8dc90e5189505a636586eb04a60b943db90ff0536073c7bf841307fe3ef2031c0550efa018c0c38b1b162e1524200893f02d2006426c9117164a2a447fc8b0b0cce118ca318b0f158605247d085b90152291c96c41fd9f6a3fc2031c77d00c6261c0b480190d8e1d449d584d9222e2f2c5568207177a1d342fa8b870966116c5739387015202940fe8929017a3e8481d82b307a616d464d41fd955a02445de946302924b643928c0d179207f40f08d8e840f445c55684d917961b1c261820915ce2d040ffc2df049a070e39b8270830f51ec0b44063876e05a43be86c70ea24eac7f984d9222e17548608ff90386081c374827700c6422c432886310d21fd47ff88150faa07fc2a58499061617e40c3430b95162afc2c08f0e83ff1ba42ea801908120bf4230910b2092410c04b864d02920e3c2af81ff1e021adc39e8ba115162afc33582010b2d018e5758ab1078a018c36182df049a11840a4931a84ef00645c6896517322a8456b93590e9a1cd436e824d04e22cd4230864d071e2e5c35b84af002109c636e8534840f1754494820704e2422c43288410fea212426b843e84e32bac5d58bdb156222ac9f187f11089081e5c68b8317322b5c37183c083871df40b490c127563fe42ea911709b20edc00c86c70ea202dc206825d270e081c25780a90a96070c2dc8893237a51ac01b8149133e09c41858ab104ee4c64780430b8a9217e43a685bd28c6218c4db8a9684e32e345508b35172e1d342a4872d0e31070e00c9387095e1034052825d0dd617544948ef9038609c418581870cce2afa185cbdb078a0d22138cbab030e2a920e1cb8d17062e642a485bd0db611fc43241698efa3fe425f81c3162e2c2458d8b0b074e05a40a7886920064ccc1a68ac283871df40e18ff9097e0c2c5568b67177a053c5c384b305e20edc7f984d9069a2f2c573852323ea208c35d878d1792473412886e91749070e3be8ff9097e1b1c7f984d9069a0f440e18b5712b62db45b7874d0a92422c39a866710c62d7c374903b04a22dd411083671661094601b82872485070e1db827105e2138c27a85130dd240ec22f8251106226445ed81c306ce2d1222fcaeb125a2bdc2a481690e6a218c22f864d15e5144e494851289eb0bc41db85310a4609444108831109213d2298caeb0cce2bda271c271171a2b5c2fc84e28a272eac56f84e38a92053c1f083968153445c9d5911b2216157c05444c382ba138a1a6c6eb0d8e3fcc1e8880905ca0d3434285450e1512fe2f8822e84234f5c26184bf011a1d44108888b249513d64558bda89b31b9432b43c18e6a0f021ffc6770b2226d485b83ff0ca10f0623483c089af22ac7f88abe878312d4a0b89d910ca18cc8c1431584ba103427a839a84770b5c33c9039054e40f439f847b0476414c22382fd25190c2e1e08b8716ce2ef4178824f11f509c62f285db1719061e2a485db0782422c0488b7910ca21a429887f50faa1c2c0c382dd261209c434a830b062a223a233c17b1db911567f586870d9240fc25b89d505d502be364853f1fde1ba43ab82571f7e0d744e180af051640fa1fac6c511d10d9e41b904920ce01b21a6c08d0dd21d44a3a80bd27ae0b941a6836727c10f0e2ea916085770f0c02a85cf07ea2f3458b8bbd155a2e1c28986c10966024445782bb10821fd426b84d90a6211342dd85a517910fd61e180550b9e183c1fa84550bf2179c1c190eb0e5622a47c3885f23ae2d5a22acb6d17ba2ac45c6824f0a26119c22a460f878610045938b1b15222c2c361809121163e1c43287291082) (ReplayFast.packedGroup 6 0x4fc00684ad197213443d988d90d32308a005c00700150066352869d0e0e311401d4007807615b40038019009201ba00cc0070e7e1a943b7803b000e12b439180ad0666026403785ad001a006404a808d093217c41908d35085a346a04ac095007502b6352869d10e21c2a04cc6a50ede00ec0378247000e1c8c199800d0d5e006404c808d07a20e7c89a80b327d217ec65e4099895a025600685b50ef230ba037c953000f00ec39d863b0c7a00f42d69437092612a403781450ffa30940068639012a018402188ef11d6001c407823301f2313204ac03b0e7600f404a806f0056113435786390d3a0a7413640958d4a13bc51485e327a100f601d873b012900ee3a080ad007648ac04c873d0e061e3c651403b815a02648fc803d01ea328c34e8761144e1abc391803a81eb04f41948103002e188439e4099815a343409e800d11ce2182037c02b089a1c8438d863904820c9c227403d8e7a04f438d858b0ae500ee1ce83bc805f018c0e2400d8d4a00bc006876f003216b4138400d838a18ec31e802f001a01bc04c85790b5a50dc015844d0d5a1a742b68503183e00f425486a500761c0c297944c807718ec31e802f001a01bc04c85ad286e00ec01e87210e461c6c31c863f046a198c2b6869d0eca04fc254873b23f21ff407a409980de0034017856d14a207743cf802f001a00f431d863d286e01bc2b68a5103ba011434e876501321bdc38180f58056113431c863b1972328c4ca87ab0eb62fa204cc00d00de00bc2b68a5100f21abc62b91f9294901be006802f00de00ec1948099007901be017800d0b5a18ec31e9437005601bc0ee8adb245650848bb8f47008a001c2a584cb044a1ddc656406f801a00bc2d6856d0c7618f4a1b86a50e363fdc183876f0d4a1ab443e896f0a5e018c07f806e8133530c33f400d807a00341b281130b010126381873e801b002c01785ad0d4a32f4006876f003209c434e8f8d12dd00360248cbd206618ec31e802f0b5a50dc01e86a50d5a1c8c31f876f0032003443e896f0a5e501c02081ad03620d7c1ae80bb194d0036352876f003200bc2d686ad001a01542b786030c0e01046628968801b1a943b780190c7618f401785ad286e12a43568723243e251c2978041215205841ea891b0e7e0ccc3818921001a02648ad4049805e00f42548a2909c202342da8876807b00bc2d6803d00aa1a943b788c2807b00bc352876f003216b45c08947197900ee2b68780805f1d043d38741015a012460f863b0c7e47e47aa836d06e632d48df8c1d007a00ec61280f5005612443908595000e00bc5da8c64807700f431d863f015a01247aa836d237e32d41b991f90e0600ec07ac043156620ac937403b844600ea01ec0ad0092307c015803d245647e451386391a1a02cc07a8c9519462fe41378cc081eb1a94390869d28a61dbc3b0859300324e7c02a89471a4d012601e87210e464d5c65e80490af100ee01584910e4218ec31e8595000e00ec9268c65005d012605686a50ede1d041948063078625ba01ec0ad0d4a1ab4390871b007a307c0ee8adb00be011ca3c8c650a5e15cc4bf84e11a1900f63a087230e424d5c0248c3b007a08b405691f90056113439086391a1a128402a859501ea01dc0598cb10f56306465e850d175912863578723073a1c849ab899318e900f61168049015a04f4391872126ae09242c58d0d007a11f402a403d815a47e401e91e9220643c2116c0490e461c849ab80ad0056113448783290942018c8ff8d0d0e7a00f639085950d4a1ab431d863d249a1dbc2928c65003245742c38b9e805f00ac017803d0b4d0896112822c8b1713bc8fd8620845b08b467c41618d5a18fc31e816110a5161e3d685a9186500f60958c50807700f401d8c548b03328c63a8171186d08961158225198515e66518bf902ea31d22bac0e511b90a26144919082f332ec63b8179194905ee6d7817b1acd152e64f812918a114d6375909e8a6345e453b82168a5729fc1f28a54899b1f1c26640fb8f7203ea289c6c9180a1ada288c2f5210d142638f80eb278114163738c6e89eb38ac731436597f2328c0bd8c3686bf0d941af44e594223712271ce6f0686396200dc01d002a006c12c889289c313bc2a244d793421ccc73844c391e239f2250c01b213615da000ccfd185a3444674800118c50c5e2cc804712ba0c5a23ec867290a170c250803080c7018c23e8867290a044612481108963484425385c28307060c2c9449987160f4224ac40d090b0974808447da0c6018a23ac257218d11ae2a693ed1edd118e3f4880488bf38846e98ecb1d720004760445b93be18cc23a44558d4632da21fcd7302ea382221bc18725e110060ea936487ff15342bc43d3a1664cbc10f43c3a3d2219a1d6cddd1bee36d40008dfa85770aec736423b8eae4dd2111ce451ca6088c723416d82da0eb411d4297850a0a5c35b43c18b32011c41d41779b3a0f040bb81731ae10f066bb817d1bc1044608c811106ed0e0e52b8ac70a110d3671881731bd504be0978e9f09223a42097c495091e3a4a096c12f1ce204b46f743498b6216bc03643158cfa161a185d1f727f102c60588982859725d470642bb924e379a135cd7d04d6398a159c1cf16c902ee1f280ba83c7008c23e849d1f0214140f189c284130edc10442778a9a4fb42c94255874e)) (q (ReplayFast.packedGroup 6 0x278c1da86e1049a0b7c2028011117228b47d985d7215904160c18055038a2874380861113ee14ac4f58105224114ae0c18a1d0a921c04308911110263ecc2eb93aa8307418c3a8854d044a48442d68ff920e2060a226c7510d8e169a1d8c96f1c750e0618e83051a290d9671d80f3014a35d4591861104ef2e240488aae844342fc7a5827681e702cc7f28a7e816703cc53e8ff3079e292488b8a55275617543b3852b139617d42f88a5f14e212cc1c080b30bf903ce1d88a55147e1d9c3a589cb120a29f47f993ab09b20e841e585d514f6292439785f50be20d9452f8a710e1229b425985490b7a03cc4328863148a11340548a790442293a226c9cb0b7600dc8bd844d03b623d452f43b194fa28fc4e593ab09b229ec31b86d90bea17c452f83b114e11c261b2896e8e0301544e546ff81ca4362378c96b243a28ac30a8a1881af240c28e86c901ad01ce2c1862700e51b9603b84df0af21e1a371c30900c51b7e04b93228dbb472c26892a68da306e40db91f7058e0b3c0f340078d96001a1b3d03b06cd02d649d80b4819303246e346c1829e176c7b242038e6e080a35fc9f9147a288450b87d314711aee60590db05450f861f783e1140910de3bd88f684071b741018f9c830f124c54740f9886e061c07c46b981c6261235bd0550c7903ee07d88a08d5f06bc18246ad8926048a34cc34f20c517762a685dc83e707cc01b41218246039c09046918d223f945c346918efa2e120d2c1a525e9031e8668691018d175e2ea8fe686c704ec88342d186c60b4405dcd210175142e3e6842d085e3982274ca330bae28aa24dc18125ed02ee05d869884b3096424d44db89d2136c1e94005819a142c002422d98ba28141168b6c895b12b45ad947e8d4b1fcc175469d940a0f7c4fd400d9456286451d8a2308d20032090d0f102420cc2227c6cb089d1a6656583df15a11a5e1ba874085e70f94179469591c21a4e2bc907920251a4604183d2874f0e9c9b7424787aa091c1eb468fa61e007a345d089059e185a147c3ab051e0a8a059d48520c60924059401b829a053c52c4007800e006a344c00711a119f600387ae8a13001c2844513800e144a282c0070a09144600385108153001c054423b800e08ea0c3c007030d10de0038436852f001c14b416f800e05ba19ec00706790ece00383b28cef001c34b407d800e01f2077c00701dd09a600382688ceb001c654466d800e457a334c007192d096e003825a8cc7001ca1f45d1800e1742330c007123910ce00384328cbb001c63f4659800e45fa32bc00713d9194600389608c9f001c63c42b7800e0ada296c0070a5919260038c6e8c8f001c5eb4645800e2c0231fc007178d18f600392408c77001c9784639800e2b82146c007051918be00390868c4b001c50a4295800e0a52140c0070501188e003931e809b001c0264621800e298a30ec00713a10b5600382d48c2f001c49b460f800e2602306c00713710c1600383048c0f001c9e045fb800e1efa2f6c0070bd90ad600382b48bcf001c3da45e5800e50f22f1c0070c9d17760038f4880b3001c02c45c3800e51d22dcc007291116be00393288b53001ca1445a7800e224a2d2c007270d165e0038f508b23001c93d458b800e3a3a2c3c007264916060038f4e8af3001c9584573800e4a4a2b7c00724ed152e00390d08a77001c90c452f800e485a04bc007012d14860038520869f001c1a74525800e1c02286c0071fe9140e0038f6289c3001c88f44d3800e3932268c0070cd9128600391808927001c8184491800e1bfa0f3c00703cd12360038f328907001c453447d800e4142071c00701c511c60038efa88bb001c7c1444f800e3d7a1e9c0070d6d0e96003872686cb001c2a6875720c6219c09b8bf486bf001c885435d8d461aac382432f8ee2472413b43078dd64a22160c45d03f1007e00f8025098a2002147c19b1c1d05860b083aa84df11948e58dbe84db1b1438442558c2e053486e42478d96094c1728a4d220108f617a8360846b04040a34105867204147e88e1c846738cc71a84d31ae908b60a689ae844b001c09e90b10e4d08566b98e1709a6384a0eecfd70e1d067e1f4819e82c3058415141d187ca27ca0c8c35b27c210820c6cc8d031905ee11e821a82c306740bd8dbe8227044c0b08195033a36ea0b0c1131c7606446e341139d1a272471840f5a39603d418e410d8c3e187450740f9851e029207ad1e7024502ce23e9062815b1f441e9402b882600aa04cc6250581025612a868e811b16bc4ae406f8d961f62030c27b03a101260788464807b1a84246403b825614ea015c253042900662458470801b18344ec400b93ae0e944ff4007800e415c3a087a7000f002c00c80070076003439186390c7618fc39f866b0e0600ac02080b3007a0cbc89c89c30b5a236447388df11de1d1c46d403d8056016c00b810300324564005802b000e0034086402b807616d400c800b0e7e00ec256848280170064003803b001a1a740a28761007a0184473877f11e5001e01d802b089a1c6c0038019001604fc0248ac513de1c0c145867f15b1012600c800b007604fc31d863d0b5a50dc3568049095215145978c4a8093001c34e875f0032002c01d813f00921cfc33f824524563fdc2d98b2f23d22bec65c87850bb9012601d80070d3a1d7c00c800b0bc6) (ReplayFast.packedGroup 6 0x1d7c1cc47278ba20e0c0bb8329085a17122e8cc3f02ed10ae763842b1da1006e00d8a7482ef0d5c0bb8c7318d905de1ab85d1028210b40bb41a7834e52f22e8c1c906ad170e29d91f68a5f1bf42e184df0ba100162448004890f472c95386d709be09fc29d852f23ed114e93191da887b10f4243845283d316d429981e900b91c8e2da805c8e4301a42999066858312ac02e4025804a0b0238dd20f0a491bfe8e480ba8947091425180308343068437f47199d1a38446bf81990a06370238bc2bd21511c4e07986ed0e26071438b88108e27071407987130a06044a389c7570eaa1c4a38bd0f105b2063238ac3f107da0f8c1f48af116e6446c5a54713931e3212388c54d0a951c062a686830a9647a2376cfe500151b868319071044a25da005ca330ef6002a171c2e304a61b5c14d861f83e2017230dc61f0c36288a2bdc57b0aee153c2fb46cfa6aa0dc44b3400b801628c22bfc57f1fca288a2aec55d004d15fe3be8a1c8a47148c502447f8a7e1ba4364857f207d113617282532775104652581e1148107fe7f983cb00c61b3c1e58063079a07fc387825d0dd6103405b911b053e51ac226877313ba27c44fd844908fe467c51b41ff8796018c1e681ff082210244ee89f113f60b7c12681c30db3136451d41ff85320f2c03183cd09b20d7c3b98a3b13f627740ff89f08d9f1df400544679b5a119c70345df8bbe25ba361c14d218509b6340826c8d8309cc03485448ceb1b1c33a86390e1511fe39f873d028a4284917870c84971b6c995824b08fd1a667f28ad10efa2b3a347c54d0d3119362e084e5033a502a318c28503cd18760b88e8081e32df45bb80f1070118660bf93008c2b0de404d9366869b0d3474546119c6205c46f545fda762018a2f9c09711b908de7b38237054117c61b581f100050ac61a482b08bbf018c190459588aa1654a4a45dd9cd2033c6c3448d8d561a8c24645d7a21e0c148b343659fca0d944e744d180da1342075c54d20c608943414015802a03aa127c015049d113600a844c86cf00541b34259802a09622dec0150d1d007e00a801e8b4f005438b4273802a09ca2cac015139902a600a80a8862b005418a4349802a0d22108c01504210a6600a82988aaf0054318409d802a02722a2c01510c114ce00a891a82bf00540af452b802a30a2287c01518410b8e00a82e289ef005496f44e3802a2e8225fc015166d12ce00a850e88a300545054449802a1932037c01500dd111600a8444886f00543e241fb802a07ea20cc015119d105e00a88c8880b00544524395802a0e521fec01511350ee600a85a6876b005427b43b1802a22121d4c01510b10e9e00a921a86ef00544274341802a211a165c01510790ac600a8556838300542244197802a20da0abc0151065040e00a882c81ff0054414406d802a209a02fc0151ed9009e00a802680bb0054036405b80b60d04271405b85963842022c0150ae203fc1fe4043890617da020c059066100567f28a350029005e02a80f2802b00544ce8fe5032d005600b8045002a01740b1805b038201040218fe505610176860805b00ba011402f89430082010c1d481b6808f1b9c1e94045808e01148ce8062808b467402290c1208101161bb805b002e011c08181c1002a186479d804502ad0dde02d805d1fe60e2c1c383a706ee4eac3a887410abe0e921d3c77500b60704020804305630c7402d805d00be0ac21b2c77d01e50ac661580f2808b01744b8804505d5065e51a877d137d011602280410dd60b6a023c3a9008e0e9c7f988f2808f065c1d88047082e0d92023c3b1008e235c1d083a711e6016c02e805f11a60ed446383cf11960da41b281970dda106447782b10e1d0ed646983b1008e235c0cb8cef10421ffc1b286ed083223bc267870e86cb23dc3be88e6808f065c1d388f300b6011c02e805f081a10241e683cb0e1e234c46388cb05be09340e183648763065c00b80151e7a23140208043063908f61b6823c832f065c1d4c05b0391065e0cb92e51189065e1d388f30082010c0c48799032e4eac0c49041074e23cc023804100be17242f985df11ce236446d85450a6611421d3cfe5086d0d9616b88ee81d703ac588816285ab265c0dc41dd896e0772127c8590749077636b83d2836b17e436041838872060c1048a0283070ea41dc820913d1052e16f8ec4818f0c1430e859481830bdc1e590ce811b05442ee4075818e0b54060401183120de40b38011038a002c0a583a71c6201d42d68741220a06d4807841e80eb002c0c4837902ce00449d881c502963fe41b2401186f212fc0088379001606240e2814b02ce01d4718401186f2002c0c481c50022052c0c181671c6206240b381c51c7607748318355063a0104046883683bb06240b381c517720ec430a8f4b173d060e1bc84be820b01fc98040118016052c1bc90c10afa3f940c48167038a0ec2005c00b002227fc08289eb05e24ddc0c1870107c6015450e90c1046228944c985d50c222032005d10d001504169d8800b802227fc4eb824f0016060c38083e300aa28748608ff9144a264c504861112a10046860801114661dd44fb8ff91412445c4eb86c3144a12cc0088a330e9a07745fb84d9145d00460088ff9141100460c18a1d0e0228943088055038a0fc474687310a921d34259911713ae0414367840713d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e21b800b05ee1c343ab80410e2210dc005805905ee467438586c91fca010c0af4059886e002c38686790d0a0bdc22a839d1ef21ba402c91050fbe06bc82f842a80b310dc17b870d0eae010639d80408017080c39e80590015080e00581010831002e7f2800a80c30934101400b85ee0cd421b800b00c20e72005c2f7066a10dc0058f7900c31aac1fa80608017002c17b833109e2219a005c48905ee0cc4278894d066a10dc122815d00160ddc37b8323067a0d92122c489051209121bbc2f70662467421b910f0e76108c5ad85e50085091617b8331066a091421b92bb221e1cec3ef8b5b07ea113c0fc42898912253417b83350662467421b8e3d08120ddc144805520720c8c39d870f16b64afc3bf86be89130bdc198919d086e2dac02a8b6b09e225340799301220a108c470939e801724d40ae8c6b00161bdc151446f8eae41e42d285a8804b009401342af8f222e9c6b542a9855e372c1548dce804b009494b445980fe17ac2cc42638eae0ee41318026886f10dc1ba810121bd0af615e8603229d10de21b854480b31d5c17b8058886f0bdc25484370eae0162122c245120d10de299833088572dac02a4415827e057a1f5c88d146d074634e83eb03a1100e387840307ce27ea201c3ef0e1d0ffe20c870c876f0edc1df8b1c87fb17fc36187cf217108962b38224878f152c2de824e8237018c0e340fb81f61b8c08d43c18c5203ca1bdc0b106c6082204dc09b0c2a296a0b4c63302d22d7471343779c7a10248bc436ba5f6126c980436384ae4eda1b0c6c909fd0cf633d92fa808f1d4c023432b816a302a191c2a305c718ac23789548597062465f8e3b0c3a0e0215ecaeb0bf22b9a150c6cb05410ace28793d0855710bc734429b8bea08141078fe5147908ae3808866838f1bb47f281c6841f1df437642058efe1bb20e3c77d13e1069e0b8800282ef100c389417183460712098d10501a624ca094cebd1d8a0aac6eb4127824e3ba43148ee4824f18cc3158eec8233156c225402d8f3a00b2084c6111cf103f62e0849e81c70de41e340e18a7e193a06ec3f11485034e09f8676813b06b4a1d407d852e2a9a01ec6a9007901ce03f85ec80d724c4340873e80bf16cc391403ba0c62aca016c377086e1d1200dd0c700f9000e07092a70006006c145802d0a0634cc2178d06805b00b40d38cbb01c200b4953801b00c6000c865881d0076017c02a806b18a60cf2035d2a7034e083c5898511027210d202fc0e10036018c016803b00ee472c1ff854d08b2093a01dc06306461434031832301ba069c559805500760164181403b903a4a9c8e586d70c8e1b9426a809c805b0384953801b0312000c8e592c9037200ec05e805f1c7e34cc7118eef00d600b443e8ee70dea18c2035ceef1c4634cc95381892396415c01685990dca3b9a02fc0e100ee018c00181b900364a9c145820f2196472c964803b017a415c0e487a7027618d43c183c110fa10aa01dc003037203849538063219647dc01d87a71eea1bfa01dc00303720384953801b0312472c36b8e3f1a66388c77786471dce00b682b80731dd5006e07092a7000644b400d8503173a1d4c3aa8c911a66349411683f114d5006e00d80e1254e000c896802d007601ac02f8753017634ca035c0e1005a00ec8fb92a70036000c89686f3017638fc76a8171187e380202fd1cb23ee12dc953806303921e9c09d8aa680771bac07091cb25924a9c031820f000644b401d8753192234cc6928d6303920deca2a80fd16c100ee95391cb0dae018c01d84d101c6018c17d87a7066100b6031801b01c24a9c001912d1d16274c01681b88077431415e92c0805b4a9c8e58ab30266153401682e30dfe47da016c06b0b560ff200dc0e1005a324471c801b0a0500b607092a7000644b401681a71d1605e44e98e7f0a0647a41bd8119041e333455d841516c25152016c00301c200b428181791e722332016c0030372006e03181c90f4e0d8a001c0e1254e472c36b80770262006c03181ab03664bd40bb8205024e47dc20e8ea91c3600b42f889d3021200ec29e851f0bf6017c001403b8be20bd425b86d7288a3d8402f8360805b036c19c91cb096e4a9c36b881d050a0a2c32286471c9e148473392ef1d4200b41158e9b01a6162401d84891d4a071c2528125025223fc1b58e7282134a9c2f891f723961b5c1a981090566243410c80e305060b2a093c0e1239604c400d81ab254e018c36b82bf058e049c14d89d306562a02093c0e10262006c0d591cb0366081405e86d117160afc16492a704ce207472d8e1b00c60c247338e951d42393c24780d30f2a04a40938e73065237c2102c0e10262006c0d58cba8037140c5ce87570ea61d54116877b167e006a0bbcf4b0cbd04c60708c910a0606ac71c4109a396140c20991f7096e1ba432840e181c2174471c40e182ee17441c18cbb01c20ca434440e18ba217142468ea502ee038465d813107062d6430b8ea10d4632ec0988599093a1474084413183660c12084c57d1d4a04c465d85e30312018c0d9832d1c36166482f8e4f01b6042432a87c90fda08145fd80d71cb51a8e21a80168c2f386c2398b5900e5081615282c9040a396a246c5d119760e0c31081768463147c30b848d0a75038607085d11d1503862e8817707061c9c21685c521360384118839f0d46) (ReplayFast.packedGroup 6 0x30e00680830056430420686d50ea21bac30340838056430407f400d9fca026c860910d079e0f342ef800d05ca047a038c3cd079e00ac86087510c1d00360e2806302363fe4006402b818607142fe80c3038a020c7fc809b1fca430406181c500aa445c2bf800d0e1e082c1f9908b10d2400c3be8522801b026c7f290c1038a01541f9800d0136071402a80710efa026c015857f00aa3f945068a3b0cce084450c407181363f948608321038a01540e887a70efa27ec1b48ecc801b0a9404d857f1fca430419081c500aa062413383dd035606a420987a707e615243be8a0d140a27ec84584e906d21ce443188691ba22054801807119ba0df4100868d001a05a47a040c383f61bb40618fe50136430488b910d0afe1df45028a2b05e2136451d81dd0e6a18dc44786670e5a286451b86e904a1030e7f2809b21820444061420b8efa2832006d3b1222e08bc2ea809b0afe1bb42ce8fe50daa43043be84d914761cd400686e92076017c2da8687056507ee7f2809b218204469d891170bbe018c0fd40c98e7e40f40cb40c3a762071a04dc09b27620444433409ba22e026c1b280c90dda030c860896d041608663be8a04841743040b381c51f2d030e37690c1018627f2064c1c501361bb488b80c88137430404d80ffa22e059a04dd10d2762086439280c71fca0f3410581c5046e08e440881cb01fe026a063c751018d08e6210841f01ff4f5c17f830101fd08de860832a84170f340e2872521821d441458285014202d41058c1b069e107a050c0070ade0282064c5ad0e7a3d2c3a893ad0ee642fc5b580c90956417a10ec751074908663a8850c83f707ec71d420b838a430405a82ab03c907ee116877d1325079686081c5016a3a320eecff9141903d618d8740819707143a88b9d019603d20ecca19147611a451141d58c12182a0e6c93918d5072e3d8892f07e20e120d9c4230bce107a08ec0bb083a037608e8e8c8137037404d417f85e627d2088c5ad20c6044439e41538a9a1d440a2c5ad0dc102561d0910d012904f62088a82826f0bc41cb4129a352462439f40c3831207141bc816707c61d440618fe5083e108437586750ea20624065c31d01931a3c35b40c3838a059c71887730efa08b205fd19508ee155478580a382b6093a041d3b1023501de154812880a70c9c10e81d880a3079c8bb401b863a0a2200cc01b003239740288cbf00a639a40658dc700ee020c05181530a4d020e0298e690196371c00c8e5d00a232fc8e584df0a7e134c8fb405380a232fc297401980a232fc00c8dc7019614bc7344019803204dc87e805100ee1e1c375805100ee04dc00c90fd0f0e195483d8cbf0db900660288cbf00a6006405f91f70a32020c18991f700ee1e1c62c40bf80a232fc05f84871cd102fe029805100ee32fc15e82dd00320b1c4e040198032020e0288cbf090d00660288077040204dc73480831d1a030c8fb80bf0f0e4884283818903663a7471d8e1d01b600647538145137a09040ee8e508187014c0288077197e0b1c15e40839cd2014403b8201026e32fc1ee81dd1ca2090404193f31fc24984471408380ee3d748fb87870b860a0c62c405380a232fc34d86ab0b860b0c167811e80a3020c6c380d11d4603242ee8137197e0ba417286cb0dfa15cc29d851d0a8209ec13e82b31ca23a0409e80511cba1bbc11b4051826e3ab4029805121fa0cec3ed86708107361c0688ea30192177409b8cbf02fe1a8435480830a3218340618e5d054a0afc74682e70396199483d41cb9b0e034475185dd026e3ab402980511d3a43f433888830fca201c10581cb039a0cfc1a28e511cea3874251929682ff361c0688ea30192177465f817f0a7e1c6a0bfc17f1b0e034475180c90bba04dc65f89030a4a483c0f28e5d04720754377821883cb04dc75685dd1b0e034475180c9197e149490785071d3a014c02890fd03ca19c44418835244611b474b843b23b507966c380d11d4617740648cbf0a4a483c28381371d5a014c02886410cde220c41a922308da3a5c21d919108a505fe6c380d11d4603242ee8cbf057214920a9c077059a0b142964137826e079473485dd01964a9c6e34137826e371c06581e51cd104de00d84ab197e07942ee8077061a47dc28f8519052e3a040a98323026e07ec6f991ff02fe3aa20a9c249086104de65f81e50bba006c18691f70a3e146414b8e81052a394403b87871d3a02fc0c484ab11fe04f409b8e1d064626ec0fd8ea702a637ca191c1e50bba006c18691f70a3e32fc28c8313852e10c2186c01b03ca17741298077197e1be415ec1e701410796381801b9d46269c06680d11b0e0af415f8e8d061a0a2c740801b03c90c360668ea301a24a9c6c342bd9d4603446c380cd254e269c75180d11b0e09fc75180d11b0e32fc06691f70ade0eca09ec313061a37cc09e8e74826f3a040d981371d1a07962138e7483bb032c6e382dd0bba01dc4d381dd247a3a5a0eece5d0196371c16e85dd03ba099c95341dd9d5a190c029805103ca1f8c43686728037006c75180d11b0d006e00d80cd23ee1ba40ee40cd9d4603346e341dd8036269c65f8ea3019a371c8fb8077260609fc0ee80a08037269c75180cd01a232fc6e38d8705860b9400d42ad8b1a1962144c1b706c909161a9841a84070a6c2fb4059855a0af2020c3fb0ba5)) (q (ReplayFast.packedGroup 6 0x150c3ab81e7088a0e7c84c80af016e01b4018870705a63a1c4c4840107b614cc080817a8063003423c86eb0d92111412e839f0152150c84c85810b4a1d5c0f380af016e01b4018929b05ca14ac30683db097e0cb419381e9028d00c6006825d0dd6404c0de849505b608341ed80310a56084c099821a815f16943ab8693001a4b841ed81c10a9502a60418543032e419c20c80c8811b003408a8c4f0bb22882041c6c909f613f447084bd1e75018624992e680bb017417b848280bb00343ab82f70a1a4bd42fb805d269201542308083001e00343bf877d15f22b045a992eb17de2edc16f944b00c1020e006906b22f61dfc3be803d001e2be45608bed16a64bac25a8bef049a0b7c35e8fb880bb0034101875705ee14340e2800d12de38ec019814d007a320c5e9403d801a1dfc6554033801a03cc3bf877d150d00ae3bb8e9c80230c9c057400d9fca00cc01a90c1005602a443e800d20ae31242998c1a801b43040198ff3006a00ac054887d018601541e593ab00221b1c006910500ba28a401e81c9018d017638586eb017610744b1403d8e4200ca01ac5ad0d8100ae01980c300561c84041808d1fe60f2c9d586c7001a10640e48035122e14cc39f40358376483c86087510a4a1374264862f05a900ae01980c3011a3fcc1e586c7083a1bac173802b0832017438284a9193500ae01980c3010613647f983cb011a10743638751056e3be4006802b08e21bac15f8f35218221f402a93ab006a01a41ba803d0e06030482b91f302761f845d4863302d2376459d40c1805643043a8842b0ada1894605408d801a412429c80c0810700340468083260d031e60d8d871cd20c9c4a040c3818600ca01ac0330ece00d4061c0a9218200ac7f983cb02ce071400687510186107c210910508e2188411b40c39fe60f2c06081cb03c902a6390808d8d8e40ec29984190e7d020e3638721207614ac20c9018806b00d4041815304e100d69d584d9006a09c2041c00d204211fa01ac75120c6089410340338056018c04180f30efa020c0158063038a003401a808d006616b48388128806700ac03181c5006a003404691bd1cba13647f28a85275600cc34085bb1ea643f2019c00d03a646a4019408d9fca00dc09e8e50806700ac0318a4b038a1d4473a8c1b06d2294c35c86b700664cf482340838022020c0158063038a003486093ab1fca00d4046814d0bea0f140528d86806b3f94015800d1fe60f440318034811b0234015800d1fe60f447f28063038a430471d8499255a3a3408f83e907da168401b8e5103c22d340548af2811b3f949d5802b0776430458d8b1f07fa17d45854083805600441dd83f10ece00ac03181c5001a43043a893ab1fe60f4412a877d006a3a3424c83870bea143413b80cb1b0d00d686087088023003486080111fca030c0158063001a3f9401a80f30efa290201acff3074200ac03181c5218200d41f88254806b00ac0a690c100c600347f983d11fca13649d581c50d8e1d4455c8abf0bea2a840a98aad0cce510c55292ad1f56025c1314011a33a3fe4015800d21821d440468aaf153e2a649d58ff301062a4c1ef80350022151c00b821d0b5a03d2046c00d2182031c7f2808c818f1df400680c71fca2a72063c7512756020c00680c707ba0f7c3b98a96818f1b04015814f1fe60e849d5800d0ea216b42af83a505da0dfc411878d036a3f9455640c3955e02363be8ab0805700ac04680c30afe16b41e1822081870234107802b1446031c50280ed0536030c36940ed841e00ac0a98a22818f0234006837907a23fca046c08d041e1d440158a2302a21432046c02b011a15fa061c54d0d0618fc0ff80c6812b16b4882402b80560f743a893ab0ee6030c387840307c2030417e835f012a11f42dd4095838e003404a866b0abe1cf2061c6ed0efa00ac1ee90c10ee628ac2a4874d09b228ec39a8637001a27742be83212756175436386eb089228dc35e827514320d9c8608a2b0e9a00344ee83dd03a227ec9e181c70e5a507204ac3ef07d62772015c6ed218202541f9802b0ee5025604a837900561bb400693ab1fe61dcc1e8877d13ba03044fd8cef10461e34845829b14190306006875101370e8c3408130812b0254376802b0ee6086204ac095038e1bb42fc802b001a3fcc04d838f0efa1dcc74689dd02e2507c060870f184e052a060c00d0dd60b6c3d391bd0621026e0e386ed0bf200aca35800d0ea23a342b487a702de07dc188409580564f0a038c2310d1500ae10790c100563f94515402b80563f940388149001a277438782df049a15f43a886c709b228ec04a9121038e070c4fd8409038a1adc2d4801a812b4eac7f9800d0ea210741e88083a20a157c32c4071801a00ac7f289dd02921bb42fc90c100e22814116841313f633bc411878d21160772038c6ed0afa103420381c506ca27ec06083af038e45141b48e74805700ac2ea93aa8057152437685f9001a16fc434900300563f944ee90d7140900ae7f286ed0bf215242df88690fae00ac38788650ffe00344ee8071081227ec26786d880e343040e28e3b21b63fca015c40d081e101c1b2819f13f50036006802b02923f9404d90c12762445c04a822f0bbe059c2ea80550236018c2bf870f07e60a4c1f08549026e2812006c00d0106104c886807100561d4406180ed0749) (ReplayFast.packedGroup 6 0x3274193807481a305740a8806301a21dcc0ed901311c2165c87b880881a305740a880d100c61dcc0ed40d181a241340ae8177085a39b40a8806306da10bc731842d1cda3a043b58c3d1d02255431485a71cf903460ae815100c6068c3b994150ad2076c8098177015230fc03540a982ae1654808408f802a0c1416c856d042203cc840907903fe13b4038824c805313b4038401585b20e84281801507062b3403f80df004e058c0b280a9129a0d8c01490a920f23f5c2e58f770ac6057a014c09903a9005616c83a1005201fc2b6892b0b8e00545b583c70411005603f892b0b92037c0b190a90bd615c412e8119002a124484c879d01dd00a616c83a1060a140c014856d0986023c0ba8b4f0782361a047d07905b20e84281856d098607fc64584ed01e601c4020402985b200a41d08503011e0fe46ba83251c6a03442b8856d025e08cc26180f30256160c02085a301aa2174283883914c2041c27a408f85b20c142818175169e361c6c0862b01e500a616c83050a0635cc2818305087e01fc06f81650302386c2e38029078e3d5201fc94d06c500a61828503087e060470d856d1c3201fc06f81650b9200a40b18e1d09ae051c854908f0bd615c422c825d0b0e141c01f8e151966384c276848b0d22077c248808f106a08a43c44147887e060470d856d1c3201fc06f81651c3a385c31387a10ae208540a342298a0610fc7358717045104ce13881328133026412342018dd215042568b6a82df052c0a983f702dd07360e6894a828f08040a341e783ce1a641f7812884a31b0439f84a90a65093e3be8110849b093c126842f1cc5093e214824d8c963992124c8031ce5091e33d8ea884831dfc11ccfe5046f1dec55c423182ee152c08642258c0a3f4a102c77f0ef62c7a100c3bf02a1076e0e380ba832738e46e281931d51076603485b104e5071e17a848282a30814376877d02a1067e0b3819f1c5d05467f28150823f0c5439f410385f60be41d4844108a103be1c5800b1eb102de18e838b06d502861129097073d01d637586cb04a6238433e844c80a3095c3ab86cb11c20b942bc807500a227ea03ac75720ee446c203853b20f25124367811e80a30b9437586cb0eae01449f993e1081a18e496940518d960b9469582e50672095c3ab80751e6e014405093ba80eb0b9451d87370c6e095c0a8874910f22204405881900ea165c51580b70a2e062420683a107923f840e382010e560bbc1b4823111320d2c2a480fa816f28ec3ab80750b16286436d85970af2040c440881910fe212c25782e50dd61cdc1b286f107d202dc9f080a70a2a14340ec40b78672080479b8cdd1e7e071a03ac881103221e440582e514761cdc19c875702a203bc1ee807504023cdc66e92bd0792071a03ac7b70f760e841e481db11aa071a028ca3b0e6e286436d83390eae014403a82e50dd61b2c12b875704023cdc32d93bb0cd619f4183407585ca1bac365807527c1014617286eb04ae1d5c20680b701de3f84268829f04023cdc57a80510cb619ac183405785f6015a118c2ef063106960d290ca845f3f9443e4115822a2e543bd8146822b1dfc3be8114845b49f4a2091d905824f420ccc1991b81089612e90cc844310d4376421da342027a10cc41f0bca108a109c5410a6508460c78e8084071d542ae824e8113097c044400d801a080a107c00d13b5010e0068042841b00341bd420b801a15ea104c00d076d07fe0068b28830700340c141fb801a091a0fbc00d202d05b6006816c8163003405841f1801a08220f4c00d0b9d079e0068afe83cb003497540e3801a038a0f0c00d0c6907760068c7083ab00349cf41d3801a2c4a0e8c00d0779070e00687b28383003458241b5801a281a05cc00d017106ae0068398835300341cd419f801a4c4a0cac00d20d505ee0068bec82ef00341eb416f801a2d220b4c00d1639054e0068be682a3003451e414f801a2d4a0a5c00d16e1051e0068b92827b00345774137801a2be2099c00d179904a60068b7a823700345f74117801a2eda08ac00d173504460068ac0821b00341ed4105801a0f6207fc00d155503b60068ab6819700341ea40c993a617cc24f40c7820a058a062c50f0a560992002c585000901063b989ad022606242818041018a0324874818d060a11945f98e8c8083031406489ad02260624281818d060a11943b98041018e0484785862c818f06244d680c50bae0322062ce811cf2065471740418ee626b408981890a06063418284650de20ed406280cb0082031c0bb40cb821a186c50c4041822e15542e992cd008103264d681130312140c0c6830508ca00340e3843913b644b453340c78312075204fc00d0bed01ee006809f051601ec56e40c3a28a4b3c88340afa20a02bc0f8805e818304ec20a40afa20a0db417a8333054e034a054d1bb17f9020e06290970319013e08988dd02c100260278454800b001400484cc806300347f28a970ef62a5200dc0830d92169425e86eb04ba16043d184450eae02a423c81e7006210342078639016a0034207840d04ba1d5c0e2801b25760e740059101004e039406f849f0066276c980401b838a436c239801b0dda061c21a4031801a097437586c90b4a16042228479073e426405780b700da00c43d39449187e404c16d81cf0ca500c600686c90b4a02a4375825d0b02))) (q (q (ReplayFast.packedGroup 6 0x61c073811b060a006428181c5001a0d5c110400d81ce046c0158029030e0032014c2fd0cda0482006c11b01ce0c1400c802b0a96007c04f80290a06071401c845b001900a62738029194206aa01cc02b0236006428181c501ce0c1401986ed08ca08c412b81330d5a2044197871480571c9409080e701d2046c00c8503038a0c1400f854d02460184205896f18161bb400684348033071408d80e7003e00cc089810f0092102c1ad83550056064c01c866d0a9a25bc31e806101e238ec00c8ea71036049437680d91402167c046402b81ce071401981130092046c336801f013e132c0e280330226039c024835506b6102c08d83050a9a0d042a8855f0aca25bc31e812d00d204c4605813709f203342708e97103600aa098c01f0019012600f8131001a04c4019811b038a043c08980e7027a1f2c099838908ea0122099c11b003e039c0c3809f038a0c14099413d8236007c09880e7030e027c0e2803302260c142a6813d026704cc8d08c0a827b00cc0e2811307120e447f290ce8267046c00f80e7030e027c0e28305006615dc8d0818509e6139c1e9845b0dce06cc9c941318236039c11586ac8237071401989c70ea6007c08d80b5197d046e08d851d197e1d4c38e801f0a6e25ba08dc75701ce007c07b8993297a31da073c0e7005e07147f28033063a0104210841f059208f2073c033038a007c07386c9063a1d5c08d911b0b51046e3ab8033063a010436480711fca108c10c82bf1821039e04f81c316b1007e58c81c50982007c0198041063a2984076401f803e03a42e680e70976010a00fc01f098e009c08d82ff0905046e3aa83050982048c54780e2823312ec26383a9066607bc10540eda0f23042047c08f0232384206ac097074a11f4036886f06c102861c5838d07921b2c3ab846f0a06028435485a905ca11349f9826d1efd02de1ee80fd23d202da067c61925f500fe1c587570a0600fa050c2570eae19742bc80a081971b2c3ab85a908de2382063c2ad030d022e04f85c70eaa0e92027c23701d901060c681b9006500be0a8802f0081011e3f58033009e0584072808b0e31010602380cb01aa01040a881f10fd600cc0689435013a140c06f828e808f032c06a80410fd6054401981f1008e15d42819300808f011c065815101aa01040f88bfd0066031c980811b129a07c47318d7d019e324c122826b1c96395c1118fe50842107c152833905c2118c3d2411b808205440f880cb01aa00cc0639301129a1a9a063c047008203540a880c703e2027484684f1010a046c7f28421083e0d6c9f7411b82a2032c020808501aa059c24f85c917fa1fac2d08525061e255408d4047808203540b381510196031c24f85c9261e1fac09880e504b204cc36580470cd104ce06a8041261e096406593b68263032c020815103e203540199301286a1fac04b40c782a207c406580d5008200cc8f480df018d04be29286a6823704bc0b4410782ce1fac2e380c8820b2eec70d408f823206746dc40418236010409e815101aa00cc098808f026e04cc0828285020e070c8e58192820f04dc019810709d611e405a8cbf01e104de277809e826304f408d818303ee04dc6528130811f046c386808f01961a9a047c11b0e762dac047812f0196046c020818301aa067c019413d8236054409e80cb08c904f606a811b23d2060c019813d0196063a09ec0cb026f046c0c18e808267046c0c1815101aa00cc1c189d302f247a4281818a823700bc0a840a78cfa3042047c12f029501063aa815101aa00cc7818f212472032c0208133014e140c530808f023609ba099c15101aa00cc1658133038218240b64133806632bc165413182a20354019818f195e47a42818464825f3f940978c83190e03540a882050ef604c480188b328ba2a6a098c79b006504be0a881f101aa16dc0b3803302a2053406581c51c5d00ce7f2803282573f1c095877f0ef62bc2095cfc7026e1df409e4129847203b2090c1ab0532152a05fc755017d046e1d0820c8027163c00941078ea6041a08cc19b033101eea10807a8187030c09040578aa6015a07dc18901f502c6058820e822f064420f411187ba0b42087c1890701041e364850481e71b2432440e38f4212c439e40d580c60542068ce791b7e067474040b386a2075a04dc06d0bc9005e00b809b0efa0fc4059409b8ee600cc15383e307da0fa404d86eb0d2a035409480d1029d03563b982a700660fb404d86950dd60fa41f1877f16e62d2c068d269020e043204dcaf10efe04da028d167220a0ab435b4017802e1dcc04d86eb00a20354071877b16e60f7c0688b4a81c7052c1f2815281ab1bac3be877f0252038c068c449054e054403180af026101469a4825d00c61bb40d4877d00a1026e00b877301a21184079401782a21dcc03180d50eae432c00b809b01a303443be93a281a307943bf8af107ce2d2a00bc0d501a205240318189006a005c0ca803d00c6432c3be877f02221bac224817b0d7a152c2ed810704ba04cc2fc91d128c6219408a85e526be003c25781170496046a083d0cb0eae112409840d580c60344217842d01e603540bb82a7020e1df43bf812901c60bd40878268820f0a9c0bb80f30dd6018c02a81d904d21b7c311817f02de1b243bd85e1013e2af2079c1e70efe248a06ac06320260b940d18e611cc6) (ReplayFast.packedGroup 6 0xcc00187eb004a3f440138719001a1b2403980ed00e1003600180251fa200cc08a8091006204a4112824101fd002601584228007007400681c500c6069400180251fca107405d81c920ae04d400c4003854e00742bc800d00060714a0a856900c6069400884bd09720ea400483a7005205041984009801a071403182a7003a0044375800905ca1b2c14e81eb0392134409a8056802300340e2806300121bac00e82e5282a0a9c2bc86cb000618ec14e81f50886415c105400d854e00dc0068063003a1b2c004800300764edc14e80111ff500ee00e803d0d96002401d83d3006e029a01dcfe5003a003403192f50d521bac0ff803a807b3f9400e800d00c64bd400480250ade00fc375830b007900fe01b8009000600fc0798356807f00242898037803a003403192f505ca3f9401b403b8006009405d841d069900de00e8003004a4ffc01e80bb00f6042200ec003006e0074006806302ee3f1c8a8805d06ad007600680370006018c01d80a51e761e9c00e81770ad20bdc199917b03f100ee01f803700763f1c0bb403f80c600dc00181f705ee4b64352403b8092418c01d806300a2018401f803b000637fc16f804e8093018c01d805500920144030c3030e761c32028c5570149012602a8063006e05dc17b87570076000c199809900c6029426f86570df2094201fc063006e05dc9a4812a807700dc03181771f8e017201bc003007611944e98a29006e00fc1b98375054e0ffc07c929506dd00fe0018037066e1cfc3408242807715a401b80030f4e01aa01bc0630019002600186b30d5600dc01d803f0012119201fc03b0d561acc004803700060e8401d81770712005c408403b806e1ad435586b3089e15e401d82851fca00f60018025083a02ec408403b8d6a1aac227802f006e1acc001846504fe0a0c03e8375045900de001800d00c600dc01d803f007900ee01b8003007500de0068063000600dc001800d00c600f43d38c2720ae0cdc6a48742807f1e9c873403d8b2a40d201dc6b50d56113c01786b3050209f42ca905701ea0cca01bc1770d56098412e82f70ad2309c921859512e500263308008800700340318037063e000c2b382a7074900de6308003987e009401d8ab3000606dc0064003801a00dc8e580031fca00ec78180550bb600f201dc2a701d500de0068063187e0e0c194803b001a018c61f8383065200dc98690632592333a01bc037001900ee2f48740806f00dc61f806307060ca4012803b036d00de0019239038500a62b49415074e04ec01b4025811a0124028910f005e49a43ab80290162018401281c500661dd401f804300f2499c854853f09ba150c15180d1032e02d41ca812e80f3018401f8043011a0144024910f005e1d5c0128079255a035203cc061090500fe0288049221e00bc3ba808d005202c401281c5006600fc24f92d5254e4ecc980921f02bd0126012802902ee1d5c0868049001901460148051021a05dc3ab80c280a300940e2805101a61fac044405180a2018617e82f5005d01460468025038a120c06f816722e64a7c2dc835f0ace057a024c1b500a100fe0128033007e01244a7802725f20e2c06740498c9a127a01fc029004a00cc03f92a702ca03f4072806080530124012808d0fd600a401981c5015e00bc95982fd09061c241d2886f007e02dc2b386ba8093009404687eb005200cc9b4802f261e2ff40b384a10406171c03c807f038a0dac02486af020d0236012800c805302341d08025001a00a41e487750716028c2ef8025038a0252051c025011a00a4006838b0eea095c0e283a10866073404ac0171d1900a601781c70051023604a85b9005d00de3d381d2804b028c204949300c602341e48757018e1b141b6856103e600dc340845d039e0092063c063011a028c20483c90eae24cc061c6212209028e0468063015e05da047c1dd10f90236031910f054e018c881804d220902262b6817880b3502c4e2904500b21392041cb6b0ada0262040c6910c0618045c1406980d2074203ac7550b8e028a038c033004e17942948082808f05440e5841f008e140c1d540698af21072030d40b03360412024c18902a2009c1828160808300cc3ab93010a1a3f4201cc6eb05ca045c809402b8d96094c03a82e511c21a54038861327dd00a60b3800c804f023c8d9401f9c1e395c1d6834303d9006600c8041003e00340ff809f06e2131c262802f00ae009c0148069028204ec08c40298392010200fc00d0f4206fc4338055003e1b3428e8126803f062426588670032010443e8e251c823bb406d801f1dc609e42c287c301f620bc701843d0ae23b8200fd0b7282a072423d813b088e15da00cc0410032390477781c90276380c0b981508033010400c831720ae010200cc773003200cc0149239003e0152014c041003200cc0df81a702a1007e190808d0c0607a200cc189001b3f940148151001a00bc08d80e7092600640e28305003e00cc015811324ca00e41ac80c312de074c6054039813e00bc2a6905d0a1a0ad410e818502060224212402b803e00a404f81510032003401781c501ce046c1828503181625bc05a854d20ba14342c984f302060204290402982a2003408d80e7092600640e28305006603241ab8503022649947ec81d28033003401780e7023604e4063863c801b046c073802b0052)) (q (ReplayFast.packedGroup 6 0x4e37580010eae144c26d801a8023001c002800100160154006800307160e3c0ae815905ee1d5c0128013013e0044289805301c21be44d581ba801b0004001815d000a0034215401380023f1c02a80050006009421a8a6f18124e3c049811480230004001815d1f8e1d5c1c7856f10fa1b240aa8159004a026c03684510256087c909823b09024a5403b4007800a002400080050006002c1c58772800b000c3f080010006009461f80050f4e001c0b881c50ad2018c0d2897105d60bdc19986eb05b63cdc8c68f6a800f001460887a7187e0004001802502e207142b48773257e2664031815d025614c403b906310f900163d39057021630fc0008003004a05c40e285690ee6121403181a502ba14c4095926700ee004c157817d0ab2418c81c809f012621f2000c005000600046668b388003000400381c90021001e00380050a9e3f9400b8755005e15b420282f90749004600387a10a9e1d547f2801700221b8402a4011800a020c000802f08320942003c003000a037c000802f02d6021c042807f000e0a9c248948500221ba42a08213023e2522008c0110172001c001800501be05ac0438085054e124400a8001004a52142cd8c3f1fca005c16a841d00d207ec358401180060004012800501be05ac0438007010a0a9c24894850b36149461f8fe500222b9200ac005005e15b404f85570e89001e001800501be05ac03f8087257e0064001800501be05ac0438007002a007438e801f0b5a42d43a184a70b25007e7f2801701ee015200ec003000a037c0b58087010a00648318007002a02e47f28741009a188415081d10d610066001800501be05ac0438007002a02e403f80851fca48ac44389e10542074495f8d250a1a1ac200ac6c90a01001e0018021000a00bc04f86c9008900161538003000a007c00a9177000d0056375800100061b2400a85910cc6096c385913d0189001e00f80051fca005c0038019013e4cd42d680e280331a0c003cfe5000e001400e80170002015400c80051fca001c00e910103a2007c00b802f0006027c03a895508ae1f840b880a8803f00147f28007002e00bc00182130aae45dc032801d0546127c00f910100aa02043bf8f05049d007e001809f0b8e051200ec02f02ee0c9c22640059fca001c0178003004a02ec20e80050426155c8bb8065208a0eac18d808a800b3f940038017005e001400e85af016640e400f80bf08d5007e7f2802f000e0dcc1a4401d9fca001c012841d017600bc1b980170002000c2cd8055024e1e9c39d870d06ba0bac2199390800b000c36f801d0d92001200ecfe5000e009420e80bb013e1e9c82240059fca001c00a8003005e025c0b5807f010e4afc36f8373004a008410b9039083a02ec00b8189000213dc1b081e314d211f4103831b0b3621f44d48e251bae3b8c0028466802b188c00140078e82415c00b80070b5a000c00080250b3605dc36581e1005e00540e9851b050a1c7c39282fb0772105c2bc841d23ee06f200ac017000e16b40018001004a166c0f08177031200bc1848015003a1d541d885c90b8e15e405d841d0ad617bc0dd844b120602b402d8e1103da37aa00ec017000e16b400a8003000200942cd81770046077491f85b305ae143c00e87e703621bac1a3844c803b000401794570752187c1994015802e001c2d681770d96078401780032816101411786e9261a142405c80150491005e0e28008800f000400380170033072424f4017805e0cc417c82fb000610149914007805e0cc417d871f0002000c01284970b5a166c00b9057000e4b548e585790521001e0018001004a16b42cd818900aa00bc1988017013e0be482b856b05f6125c0ad84b30b66001c38f833706120aec15182e3120606f420e80690a5644047b5801e802f16b438f80030bde1b7c04790570545001e2b585ba800300bc0338375000205dc0358101005d000601286cb1fca000417280bb27fe00bc1ba8003000e1bec1538017028604fc00a86230e4a105c03e828d0755005e34b802e802b0ccc1438330800f00bc1ba873e80033f940178375000219e44d540018b6a00040048067000600940038055002a06b40d785350239005601783750469004600480250dd61ba434f400783b200ba000c02f06ea019c001802503421f840a1813b02e207143b9821b0312044400092c1002207f400382b0802300bc1ba81890ee6044422f8cc70c520152006c0f70006304404c809f0ad6157c1b0851b074900260128009083e0024001800d01be50d401290f1004e00ca006c009004a107c0068009005e000c9878bfd02ce00cc013807f04050036001800917fa009490a809d1f0a428c7e88575025a019c2be800d002205dc0e58039042e39647448e6f009635fc6e082270156217406e85a280230094004841e801b000c00480250fd6011a004c0030fd600940068009000600341c5800b01620094008839300810046001800d07261fac2818011129a03b4012821900850046001838b00160f7407e80ef1eaa418c060400d80061fac0198025002200648788f5520c6009c00a80cb002e003200cc0330022000c0128019021a028400e8026803300cc00880030fd6009400c802b21a601bc84b80270006009400ed0551f09006600180b1002e499c1d5401180160e8486582f700061fac00b850d001b) (q (ReplayFast.packedGroup 3 0x1400080030792002a001c03500060004002800b0716001c7e38025001a499c00782e700261c0c00881bb037a0dd409c874280230b9c0098001000605740ac80bd10fa0042009c00500be10aa008c0050002000c38180112816038404f4011a45600b2007c00700020154001800500160e2c1c7815505ee1d5c01293070b3606ec9c891a504021a9411f808309c61492006c00700023f1c02a8003000a002c1c5838f02ba009400692670026003c00884cb013e10d45378c09271e084c285400f80060004002800b07161d5c0129039001e19e416b809f0cfe035c02c4013800a0004001815d1f42004c04f922f0869) (ReplayFast.packedGroup 0 0xa880050002018c7f280088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30631 : (runProg 6 (evenMask 217) (s30631,get4 s30631 0) p30631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h16 h32 h64 h72 h78 h96 h106 h111 h112 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30631 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z4820 u78 78),Z917,Z917⟩,⟨Z1571,Z5982,Z1571,Z1571⟩,⟨Z2406,Z7141,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1107,Z5045,Z1107,Z1107⟩,⟨Z1816,Z6254,Z1816,Z1816⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R Z7450 u16 16) u111 111),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u106 Z482 106),Z4092,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1277 121),Z5326,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,(R u120 Z2901 120)⟩,⟨⟨Z672,Z4598,Z672,Z672⟩,⟨Z1471,Z5661,Z1471,Z1471⟩,⟨Z2194,(R Z6787 u16 16),Z2194,Z2194⟩,(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z4874 u78 78),Z970,Z970⟩,⟨(R Z1603 u96 96),Z6054,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2455,Z7260,Z2455,Z2455⟩⟩,⟨⟨(R (R Z276 u72 72) u78 78),Z3854,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨(R u68 Z1854 68),(R Z6308 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z7475 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z544,(R Z4226 u112 112),Z544,Z544⟩,⟨Z1319,Z5407,Z1319,Z1319⟩,⟨Z2016,Z6548,Z2016,Z2016⟩,(R u121 Z2942 121)⟩,⟨⟨Z732,(R Z4670 u112 112),Z732,Z732⟩,⟨Z1500,Z5719,Z1500,Z1500⟩,⟨(R (R Z2263 u42 42) u60 60),Z6849,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7367 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R Z329 u72 72),Z3886,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨Z1164,Z5192,Z1164,Z1164⟩,⟨(R u117 Z1911 117),(R Z6342 u16 16),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z7655,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4328,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1347,Z5480,Z1347,Z1347⟩,⟨(R u120 Z2062 120),Z6634,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R Z4734 u78 78),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨Z1517,(R Z5797 u112 112),Z1517,Z1517⟩,⟨Z2319,(R Z6937 u16 16),Z2319,Z2319⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z5000,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z1752 106),Z6198,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R Z7423 u16 16),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),(R Z4018 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),Z5277,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1955,Z6408,Z1955,Z1955⟩,⟨(R u53 Z2821 53),(R Z7773 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z645,Z4506,Z645,Z645⟩,⟨(R Z1391 u123 123),Z5551,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u106 Z2164 106),(R Z6690 u111 111),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z882,(R Z4773 u78 78),Z882,Z882⟩,⟨(R u32 Z1555 32),(R Z5842 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2358,Z7057,Z2358,Z2358⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,(R (R Z4842 u78 78) u112 112),Z941,Z941⟩,⟨Z1591,Z6002,Z1591,Z1591⟩,⟨Z2410,(R Z7173 u16 16),Z2410,Z2410⟩⟩,⟨⟨Z225,Z3801,Z225,Z225⟩,⟨Z1114,(R Z5066 u112 112),Z1114,Z1114⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R Z7456 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨Z1982,(R Z6482 u111 111),Z1982,Z1982⟩,(R u120 Z2908 120)⟩,⟨⟨Z705,(R Z4622 u112 112),Z705,Z705⟩,⟨Z1475,(R Z5680 u112 112),Z1475,Z1475⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4881 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6064,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2460 64),(R Z7294 u16 16),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1134,(R Z5158 u112 112),Z1134,Z1134⟩,⟨(R u68 Z1862 68),(R Z6316 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R (R Z7483 u16 16) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4248,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,Z5422,Z1326,Z1326⟩,⟨Z2026,Z6562,Z2026,Z2026⟩,(R u57 Z2951 57)⟩,⟨⟨Z737,Z4676,Z737,Z737⟩,⟨(R u32 Z1504 32),Z5730,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6866 u111 111),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z4945 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1703 65),Z6154,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z7400 u16 16),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),(R Z3982 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R Z5215 u112 112),Z1172,Z1172⟩,⟨Z1919,Z6362,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7694 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨Z1364,(R Z5492 u112 112),Z1364,Z1364⟩,⟨(R u57 Z2095 57),(R Z6644 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R Z4743 u78 78),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1531,Z5806,Z1531,Z1531⟩,⟨Z2330,Z6967,Z2330,Z2330⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3741,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨Z1782,Z6210,Z1782,Z1782⟩,⟨(R Z2665 u123 123),(R (R Z7431 u16 16) u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4026 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1221 120),(R Z5285 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7784 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z649 u78 78),Z4520,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u32 Z1395 32),(R Z5559 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2171 106),Z6718,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u64 Z3219 64)⟩,⟨⟨Z892,(R Z4785 u78 78),Z892,Z892⟩,⟨(R u32 Z1559 32),Z5855,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2368,(R Z7072 u16 16),Z2368,Z2368⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z4851 u78 78),Z954,Z954⟩,⟨Z1595,(R Z6018 u111 111),Z1595,Z1595⟩,⟨Z2414,(R Z7193 u16 16),Z2414,Z2414⟩⟩,⟨⟨Z248,Z3809,Z248,Z248⟩,⟨Z1119,Z5087,Z1119,Z1119⟩,⟨(R u4 Z1833 4),Z6280,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z7462 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z526,(R Z4162 u112 112),Z526,Z526⟩,⟨Z1302,Z5382,Z1302,Z1302⟩,⟨Z1998,Z6500,Z1998,Z1998⟩,(R u57 Z2916 57)⟩,⟨⟨Z719,Z4648,Z719,Z719⟩,⟨Z1484,(R Z5688 u112 112),Z1484,Z1484⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4887 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1617 32),Z6080,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2468 64),(R Z7298 u16 16),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z303,Z3878,Z303,Z303⟩,⟨Z1151,Z5171,Z1151,Z1151⟩,⟨(R u53 Z1874 53),(R Z6326 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),(R Z7549 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4272,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1337 u122 122),Z5430,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2030,Z6586,Z2030,Z2030⟩,(R u57 Z3011 57)⟩,⟨⟨Z745,Z4702,Z745,Z745⟩,⟨Z1508,(R Z5736 u112 112),Z1508,Z1508⟩,⟨(R u124 Z2278 124),Z6888,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3692,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4960,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1724,(R Z6174 u16 16),Z1724,Z1724⟩,⟨(R Z2610 u122 122),(R (R Z7408 u16 16) u111 111),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3990 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,Z5234,Z1176,Z1176⟩,⟨Z1935,Z6374,Z1935,Z1935⟩,⟨(R u117 Z2786 117),(R Z7727 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z615,(R Z4394 u112 112),Z615,Z615⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6658,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z843 65),(R Z4752 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5818 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2346,(R Z6989 u111 111),Z2346,Z2346⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1097,(R Z5029 u112 112),Z1097,Z1097⟩,⟨Z1790,(R Z6222 u111 111),Z1790,Z1790⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7439 u16 16),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z440,(R Z4042 u78 78),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z5297 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨(R u117 Z2845 117),(R Z7824 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z658,(R Z4528 u112 112),Z658,Z658⟩,⟨(R u124 Z1430 124),(R Z5570 u112 112),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u106 Z2180 106),Z6737,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z901,(R Z4798 u78 78),Z901,Z901⟩,⟨(R u32 Z1563 32),Z5954,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 Z2380 106),(R Z7078 u16 16),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z4858 u78 78),Z966,Z966⟩,⟨Z1599,(R Z6042 u16 16),Z1599,Z1599⟩,⟨Z2418,(R Z7197 u16 16),Z2418,Z2418⟩⟩,⟨⟨Z253,Z3835,Z253,Z253⟩,⟨Z1123,(R Z5108 u112 112),Z1123,Z1123⟩,⟨(R u4 Z1838 4),(R Z6300 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R Z7468 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z538,Z4186,Z538,Z538⟩,⟨Z1311,(R Z5390 u112 112),Z1311,Z1311⟩,⟨Z2007,Z6512,Z2007,Z2007⟩,(R u57 Z2929 57)⟩,⟨⟨Z723,(R Z4656 u112 112),Z723,Z723⟩,⟨Z1496,Z5701,Z1496,Z1496⟩,⟨(R (R Z2240 u111 111) u123 123),Z6823,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4896 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z6114,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7303 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z321,Z3882,Z321,Z321⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨(R u117 Z1903 117),(R Z6334 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7600,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4306,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨(R Z2055 u56 56),Z6602,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z754 u111 111),Z4729,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1513 32),(R Z5789 u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2299,(R Z6902 u16 16),Z2299,Z2299⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z4977,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z1743 106),Z6186,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z7414 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),(R Z4004 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,Z5260,Z1180,Z1180⟩,⟨Z1949,Z6394,Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z7750,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z639,Z4418,Z639,Z639⟩,⟨Z1379,Z5533,Z1379,Z1379⟩,⟨(R u121 Z2125 121),Z6673,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3158⟩,⟨⟨Z859,(R Z4763 u78 78),Z859,Z859⟩,⟨(R Z1551 u78 78),Z5827,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2351,(R Z7028 u111 111),Z2351,Z2351⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1102,(R Z5036 u112 112),Z1102,Z1102⟩,⟨Z1808,Z6238,Z1808,Z1808⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7444 u16 16),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R Z462 u42 42),Z4078,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),Z5312,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1970,Z6450,Z1970,Z1970⟩,(R u120 Z2891 120)⟩,⟨⟨Z662,Z4552,Z662,Z662⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6781 u16 16),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u64 Z3267 64)⟩,⟨⟨Z913,(R Z4811 u78 78),Z913,Z913⟩,⟨Z1567,(R Z5970 u16 16),Z1567,Z1567⟩,⟨Z2402,Z7098,Z2402,Z2402⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4824 u78 78),Z935,Z935⟩,⟨Z1572,Z5983,Z1572,Z1572⟩,⟨Z2407,(R Z7142 u111 111),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z214 65),Z3793,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨Z1817,Z6258,Z1817,Z1817⟩,⟨(R u124 Z2706 124),(R Z7453 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4094 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),Z5329,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,(R u120 Z2904 120)⟩,⟨⟨(R Z675 u16 16),Z4616,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1472,Z5662,Z1472,Z1472⟩,⟨Z2196,(R Z6788 u16 16),Z2196,Z2196⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4875 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1604 u96 96),Z6058,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2456,Z7261,Z2456,Z2456⟩⟩,⟨⟨(R Z277 u72 72),Z3861,(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1128,Z5146,Z1128,Z1128⟩,⟨(R u68 Z1857 68),(R Z6310 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R (R Z7476 u16 16) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z545,(R Z4228 u112 112),Z545,Z545⟩,⟨Z1320,Z5410,Z1320,Z1320⟩,⟨Z2022,Z6552,Z2022,Z2022⟩,(R u121 Z2943 121)⟩,⟨⟨Z733,(R Z4671 u112 112),Z733,Z733⟩,⟨(R u32 Z1501 32),Z5723,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2264 u42 42),Z6851,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4923,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1692 65),Z6142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7385 u111 111),Z2576,Z2576⟩⟩,⟨⟨(R Z330 u72 72),Z3888,(R Z330 u72 72),(R Z330 u72 72)⟩,⟨Z1165,Z5207,Z1165,Z1165⟩,⟨(R u117 Z1913 117),Z6350,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z7656,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4342 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1349,(R Z5481 u112 112),Z1349,Z1349⟩,⟨(R u120 Z2068 120),Z6636,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u112 112),(R Z4736 u78 78),(R (R (R Z806 u72 72) u78 78) u112 112),(R (R (R Z806 u72 72) u78 78) u112 112)⟩,⟨Z1518,(R Z5800 u112 112),Z1518,Z1518⟩,⟨Z2320,(R Z6940 u16 16),Z2320,Z2320⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z5003,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z1755 106),Z6200,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2660 u123 123),(R Z7424 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4020 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,(R Z5278 u112 112),Z1209,Z1209⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z7779 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z646 u78 78),Z4510,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1392 u123 123),(R Z5552 u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u106 Z2166 106),(R Z6692 u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z885,(R (R Z4777 u78 78) u112 112),Z885,Z885⟩,⟨(R u32 Z1556 32),(R Z5845 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2362,(R Z7068 u16 16),Z2362,Z2362⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z4847 u78 78),Z942,Z942⟩,⟨Z1592,Z6006,Z1592,Z1592⟩,⟨Z2411,(R Z7189 u16 16),Z2411,Z2411⟩⟩,⟨⟨Z228,Z3803,Z228,Z228⟩,⟨Z1116,Z5072,Z1116,Z1116⟩,⟨(R u4 Z1827 4),Z6272,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z7457 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,⟨Z1296,Z5362,Z1296,Z1296⟩,⟨Z1984,Z6494,Z1984,Z1984⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z716,(R Z4624 u112 112),Z716,Z716⟩,⟨Z1476,Z5685,Z1476,Z1476⟩,⟨Z2210,Z6795,Z2210,Z2210⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4882 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1611 32),Z6066,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2462 64),(R Z7295 u16 16),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1135,Z5163,Z1135,Z1135⟩,⟨(R u68 Z1863 68),(R Z6318 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7484 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z5423,Z1328,Z1328⟩,⟨(R Z2027 u111 111),Z6564,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2953 57)⟩,⟨⟨Z739,Z4686,Z739,Z739⟩,⟨Z1505,Z5731,Z1505,Z1505⟩,⟨(R u106 Z2270 106),(R Z6871 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3686,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,Z4951,Z1023,Z1023⟩,⟨Z1706,(R Z6158 u111 111),Z1706,Z1706⟩,⟨Z2602,(R Z7401 u16 16),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z340 4),(R Z3984 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1173,Z5221,Z1173,Z1173⟩,⟨Z1924,Z6364,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7700,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z602,Z4366,Z602,Z602⟩,⟨Z1365,(R Z5493 u112 112),Z1365,Z1365⟩,⟨(R u57 Z2100 57),Z6646,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z811,(R (R Z4744 u78 78) u112 112),Z811,Z811⟩,⟨Z1533,Z5810,Z1533,Z1533⟩,⟨(R Z2342 u111 111),(R Z6968 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3749,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,Z5021,Z1088,Z1088⟩,⟨Z1787,Z6212,Z1787,Z1787⟩,⟨Z2666,(R Z7432 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),(R Z4028 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1229 u72 72) u96 96),Z5291,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7787,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z650 u78 78),Z4522,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1422,Z5564,Z1422,Z1422⟩,⟨(R u106 Z2173 106),Z6719,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u64 Z3221 64)⟩,⟨⟨Z895,(R (R Z4792 u78 78) u112 112),Z895,Z895⟩,⟨(R u32 Z1560 32),Z5856,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2370 u42 42),(R Z7073 u16 16),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R (R Z4852 u78 78) u112 112),Z956,Z956⟩,⟨Z1596,Z6022,Z1596,Z1596⟩,⟨Z2415,(R Z7194 u16 16),Z2415,Z2415⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨Z1120,(R Z5095 u112 112),Z1120,Z1120⟩,⟨(R u4 Z1834 4),(R Z6282 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z7463 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z531,(R Z4164 u112 112),Z531,Z531⟩,⟨Z1305,(R Z5383 u112 112),Z1305,Z1305⟩,⟨Z2001,Z6502,Z2001,Z2001⟩,(R u57 Z2922 57)⟩,⟨⟨Z720,(R Z4650 u112 112),Z720,Z720⟩,⟨Z1485,(R Z5691 u112 112),Z1485,Z1485⟩,⟨(R (R Z2236 u111 111) u123 123),Z6809,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4888 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z6090 u111 111),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2471 64),(R Z7299 u16 16),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨Z1153,(R Z5172 u112 112),Z1153,Z1153⟩,⟨(R u53 Z1879 53),(R Z6328 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z7574,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4282,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1338 u122 122),(R Z5447 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2032,Z6588,Z2032,Z2032⟩,(R u57 Z3012 57)⟩,⟨⟨Z748,Z4704,Z748,Z748⟩,⟨Z1510,(R Z5737 u112 112),Z1510,Z1510⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6889,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3696,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z4965,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1734 u42 42),(R Z6176 u16 16),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2611 u122 122),(R Z7411 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3992 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z5250,Z1177,Z1177⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u117 Z2787 117),Z7736,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z621,(R Z4396 u112 112),Z621,Z621⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6662 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z845 65),(R Z4754 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),(R Z5821 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2347 u111 111),Z7004,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3778,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,Z5030,Z1098,Z1098⟩,⟨Z1796,Z6226,Z1796,Z1796⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7440 u16 16),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z446,(R Z4044 u78 78),Z446,Z446⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1967,Z6428,Z1967,Z1967⟩,⟨(R u117 Z2846 117),(R Z7834 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z659,Z4546,Z659,Z659⟩,⟨(R u124 Z1435 124),(R Z5571 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6749 u16 16),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z905,(R Z4799 u78 78),Z905,Z905⟩,⟨Z1564,Z5958,Z1564,Z1564⟩,⟨Z2382,(R (R Z7079 u16 16) u111 111),Z2382,Z2382⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z4868 u78 78),Z967,Z967⟩,⟨(R Z1600 u96 96),(R Z6044 u16 16),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2419,(R Z7198 u16 16),Z2419,Z2419⟩⟩,⟨⟨Z254,Z3837,Z254,Z254⟩,⟨Z1124,Z5113,Z1124,Z1124⟩,⟨(R u68 Z1848 68),(R Z6302 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z7470 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z540,Z4188,Z540,Z540⟩,⟨Z1315,Z5396,Z1315,Z1315⟩,⟨Z2009,(R Z6522 u111 111),Z2009,Z2009⟩,(R u121 Z2939 121)⟩,⟨⟨Z724,(R Z4666 u112 112),Z724,Z724⟩,⟨Z1497,Z5707,Z1497,Z1497⟩,⟨(R (R Z2241 u111 111) u123 123),Z6827,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4897 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7304 u16 16) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z322,Z3883,Z322,Z322⟩,⟨Z1160,Z5182,Z1160,Z1160⟩,⟨(R u117 Z1905 117),(R Z6336 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7601,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4308,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R Z2056 u56 56),Z6608,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z755 u111 111),Z4730,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1514 32),Z5794,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2306,(R Z6917 u16 16),Z2306,Z2306⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4978,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨Z2635,(R Z7419 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),(R Z4008 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R Z5261 u112 112),Z1181,Z1181⟩,⟨Z1951,Z6402,Z1951,Z1951⟩,⟨(R u53 Z2818 53),Z7759,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z640,Z4420,Z640,Z640⟩,⟨Z1384,(R Z5535 u112 112),Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z6674,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3174 64)⟩,⟨⟨Z864,(R Z4766 u78 78),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),Z5831,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2352,(R Z7038 u16 16),Z2352,Z2352⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,(R Z5037 u112 112),Z1103,Z1103⟩,⟨Z1813,Z6242,Z1813,Z1813⟩,⟨(R u120 Z2698 120),(R Z7447 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z464 u42 42),Z4080,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),Z5313,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1971,Z6458,Z1971,Z1971⟩,(R u120 Z2892 120)⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6782 u16 16),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z914,(R Z4812 u78 78),Z914,Z914⟩,⟨Z1568,Z5974,Z1568,Z1568⟩,⟨Z2403,Z7108,Z2403,Z2403⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z4825 u78 78),Z938,Z938⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨Z2408,(R Z7160 u111 111),Z2408,Z2408⟩⟩,⟨⟨(R u65 Z218 65),Z3794,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,Z5050,Z1110,Z1110⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7454 u16 16),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z512,(R Z4096 u112 112),Z512,Z512⟩,⟨(R u121 Z1280 121),(R Z5333 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z676 u16 16),Z4618,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1473,(R Z5673 u112 112),Z1473,Z1473⟩,⟨Z2198,(R Z6789 u16 16),Z2198,Z2198⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z4876 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1605,Z6060,Z1605,Z1605⟩,⟨(R u64 Z2457 64),(R Z7262 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R (R Z280 u72 72) u78 78),Z3866,(R (R Z280 u72 72) u78 78),(R (R Z280 u72 72) u78 78)⟩,⟨Z1129,Z5147,Z1129,Z1129⟩,⟨(R u68 Z1859 68),(R Z6312 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z7479 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z546,Z4230,Z546,Z546⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨(R Z2024 u111 111),Z6556,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2944 121)⟩,⟨⟨Z734,(R Z4672 u112 112),Z734,Z734⟩,⟨(R u32 Z1502 32),Z5724,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2265 u42 42) u60 60),Z6852,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4930 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1698 65),Z6146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R Z7398 u16 16),Z2581,Z2581⟩⟩,⟨⟨(R Z332 u72 72),(R Z3976 u78 78),(R Z332 u72 72),(R Z332 u72 72)⟩,⟨Z1167,Z5208,Z1167,Z1167⟩,⟨(R u117 Z1914 117),Z6354,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7657 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4344 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,Z5487,Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u112 112),Z6638,(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R Z4737 u78 78),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1519,(R Z5801 u112 112),Z1519,Z1519⟩,⟨Z2321,(R Z6942 u16 16),Z2321,Z2321⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,Z5004,Z1070,Z1070⟩,⟨Z1761,Z6206,Z1761,Z1761⟩,⟨(R Z2661 u123 123),(R Z7425 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4022 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z5283,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1959,Z6412,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7782,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z647 u78 78),Z4512,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1393 u123 123),Z5557,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u106 Z2167 106),Z6694,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z887,(R Z4783 u78 78),Z887,Z887⟩,⟨(R u32 Z1557 32),(R Z5846 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2363,(R Z7070 u16 16),Z2363,Z2363⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,(R Z4848 u78 78),Z944,Z944⟩,⟨Z1593,Z6010,Z1593,Z1593⟩,⟨Z2412,(R Z7191 u16 16),Z2412,Z2412⟩⟩,⟨⟨Z237,Z3806,Z237,Z237⟩,⟨Z1117,Z5074,Z1117,Z1117⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R Z7458 u16 16) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,⟨Z1299,Z5371,Z1299,Z1299⟩,⟨Z1986,Z6496,Z1986,Z1986⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨Z1479,Z5686,Z1479,Z1479⟩,⟨Z2219,Z6796,Z2219,Z2219⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4883 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6068,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2465,(R Z7296 u16 16),Z2465,Z2465⟩⟩,⟨⟨Z301,Z3876,Z301,Z301⟩,⟨Z1137,Z5164,Z1137,Z1137⟩,⟨(R u68 Z1864 68),(R Z6322 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R (R Z7486 u16 16) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4252,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,(R Z5424 u112 112),Z1331,Z1331⟩,⟨(R Z2028 u111 111),Z6578,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨Z742,Z4690,Z742,Z742⟩,⟨Z1506,(R Z5732 u112 112),Z1506,Z1506⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6875 u111 111),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3689,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),Z4952,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z7402 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3986 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1174,Z5227,Z1174,Z1174⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,⟨(R u117 Z2784 117),(R Z7702 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z603,Z4368,Z603,Z603⟩,⟨Z1367,Z5498,Z1367,Z1367⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6654,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z814 1),(R Z4745 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,Z5816,Z1535,Z1535⟩,⟨(R Z2344 u111 111),Z6978,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3445⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),Z3756,(R (R u68 Z174 68) u72 72),(R (R u68 Z174 68) u72 72)⟩,⟨Z1090,(R Z5022 u112 112),Z1090,Z1090⟩,⟨Z1788,Z6214,Z1788,Z1788⟩,⟨Z2669,(R Z7434 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),(R Z4030 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5293 u112 112),Z1235,Z1235⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨(R u117 Z2843 117),(R Z7788 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z651,Z4524,Z651,Z651⟩,⟨(R u124 Z1424 124),Z5565,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u106 Z2175 106),Z6722,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3237⟩,⟨⟨Z897,(R Z4793 u78 78),Z897,Z897⟩,⟨(R u32 Z1561 32),Z5862,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2374 u42 42),(R Z7076 u16 16),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z4853 u78 78),Z961,Z961⟩,⟨Z1597,Z6034,Z1597,Z1597⟩,⟨Z2416,(R Z7195 u16 16),Z2416,Z2416⟩⟩,⟨⟨Z250,Z3830,Z250,Z250⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨(R u4 Z1836 4),(R Z6294 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z7464 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z532,Z4182,Z532,Z532⟩,⟨Z1308,Z5388,Z1308,Z1308⟩,⟨Z2003,Z6508,Z2003,Z2003⟩,(R u57 Z2927 57)⟩,⟨⟨Z721,(R Z4652 u112 112),Z721,Z721⟩,⟨Z1487,(R Z5692 u112 112),Z1487,Z1487⟩,⟨(R (R Z2238 u111 111) u123 123),Z6820,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z4892 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6106,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7301 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z306,Z3880,Z306,Z306⟩,⟨Z1156,(R Z5173 u112 112),Z1156,Z1156⟩,⟨(R u53 Z1885 53),(R Z6330 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z7575 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4286 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1339 u122 122),Z5453,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2052,(R Z6590 u111 111),Z2052,Z2052⟩,(R u57 Z3013 57)⟩,⟨⟨Z752,Z4706,Z752,Z752⟩,⟨(R u32 Z1511 32),Z5742,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6891,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z4972 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1738 u42 42),Z6182,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R Z7412 u16 16),Z2613,Z2613⟩⟩,⟨⟨Z387,(R Z3994 u78 78),Z387,Z387⟩,⟨Z1178,(R Z5251 u112 112),Z1178,Z1178⟩,⟨Z1942,Z6380,Z1942,Z1942⟩,⟨(R u117 Z2788 117),Z7737,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z637,Z4414,Z637,Z637⟩,⟨Z1373,(R Z5525 u112 112),Z1373,Z1373⟩,⟨(R u121 Z2121 121),(R Z6664 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z849 65),(R Z4757 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5822 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2348,Z7005,Z2348,Z2348⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3780,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,Z5034,Z1100,Z1100⟩,⟨Z1797,(R Z6234 u16 16),Z1797,Z1797⟩,⟨(R u120 Z2693 120),(R (R Z7441 u16 16) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z452,(R Z4046 u78 78),Z452,Z452⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1968,Z6434,Z1968,Z1968⟩,(R u117 Z2847 117)⟩,⟨⟨Z660,Z4548,Z660,Z660⟩,⟨(R u124 Z1436 124),Z5576,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6764 u16 16),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z908,(R Z4804 u78 78),Z908,Z908⟩,⟨Z1565,Z5962,Z1565,Z1565⟩,⟨(R u106 Z2391 106),Z7095,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,(R (R Z4869 u78 78) u112 112),Z968,Z968⟩,⟨(R Z1601 u96 96),Z6050,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2420,(R (R Z7199 u16 16) u111 111),Z2420,Z2420⟩⟩,⟨⟨Z264,Z3840,Z264,Z264⟩,⟨Z1125,Z5114,Z1125,Z1125⟩,⟨(R u68 Z1851 68),(R Z6304 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R (R Z7471 u16 16) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z541,Z4190,Z541,Z541⟩,⟨Z1316,(R Z5401 u112 112),Z1316,Z1316⟩,⟨Z2010,Z6534,Z2010,Z2010⟩,(R u121 Z2940 121)⟩,⟨⟨Z725,(R Z4668 u112 112),Z725,Z725⟩,⟨Z1498,Z5717,Z1498,Z1498⟩,⟨Z2242,Z6835,Z2242,Z2242⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4903 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7349,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z327,Z3884,Z327,Z327⟩,⟨Z1161,Z5185,Z1161,Z1161⟩,⟨(R u117 Z1907 117),(R (R Z6338 u16 16) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z7602 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1344,(R Z5474 u112 112),Z1344,Z1344⟩,⟨Z2057,Z6612,Z2057,Z2057⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z756 u111 111),Z4731,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1515 32),Z5795,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2316,(R Z6933 u16 16),Z2316,Z2316⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4994,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z1746 106),Z6194,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R (R Z7420 u16 16) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z415 65),(R Z4014 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z1952,Z6404,Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R Z7760 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z641,Z4482,Z641,Z641⟩,⟨(R Z1389 u123 123),Z5540,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2128 121),(R Z6678 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3183⟩,⟨⟨Z873,(R Z4767 u78 78),Z873,Z873⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨Z2356,Z7043,Z2356,Z2356⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,(R Z5040 u112 112),Z1104,Z1104⟩,⟨Z1814,Z6246,Z1814,Z1814⟩,⟨(R u124 Z2700 124),(R Z7448 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z466 u42 42),Z4088,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1274 121),(R Z5320 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1972,Z6460,Z1972,Z1972⟩,(R u120 Z2895 120)⟩,⟨⟨Z670,(R Z4594 u112 112),Z670,Z670⟩,⟨Z1469,Z5655,Z1469,Z1469⟩,⟨Z2189,(R Z6783 u16 16),Z2189,Z2189⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z915,(R Z4818 u78 78),Z915,Z915⟩,⟨Z1569,Z5978,Z1569,Z1569⟩,⟨Z2404,Z7109,Z2404,Z2404⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z4841 u78 78),Z940,Z940⟩,⟨Z1590,Z5994,Z1590,Z1590⟩,⟨Z2409,(R Z7164 u111 111),Z2409,Z2409⟩⟩,⟨⟨(R u65 Z219 65),Z3800,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z5056,Z1113,Z1113⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7455 u16 16),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨Z1977,Z6480,Z1977,Z1977⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z678 u16 16),Z4620,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1474,Z5679,Z1474,Z1474⟩,⟨Z2204,(R (R Z6790 u16 16) u111 111),Z2204,Z2204⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4877 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1607 32),Z6062,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2459,(R Z7284 u111 111),Z2459,Z2459⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨Z1132,Z5157,Z1132,Z1132⟩,⟨(R u68 Z1860 68),(R Z6314 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R (R Z7480 u16 16) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4246,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,Z5417,Z1325,Z1325⟩,⟨(R Z2025 u111 111),(R Z6558 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z736,Z4674,Z736,Z736⟩,⟨(R u32 Z1503 32),(R Z5725 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6853 u111 111),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4936,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1700 65),Z6150,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z7399 u16 16),Z2582,Z2582⟩⟩,⟨⟨Z333,(R Z3980 u78 78),Z333,Z333⟩,⟨Z1169,Z5214,Z1169,Z1169⟩,⟨(R u117 Z1917 117),Z6358,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7682 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z595,Z4362,Z595,Z595⟩,⟨Z1363,(R Z5489 u112 112),Z1363,Z1363⟩,⟨Z2083,(R Z6642 u111 111),Z2083,Z2083⟩,Z3105⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),(R Z4740 u78 78),(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨Z1520,Z5802,Z1520,Z1520⟩,⟨Z2328,(R (R Z6943 u16 16) u111 111),Z2328,Z2328⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,(R Z5005 u112 112),Z1076,Z1076⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R Z2663 u123 123),(R Z7430 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4024 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1215 120),Z5284,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7783,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z648 u78 78),Z4518,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨(R u106 Z2169 106),(R Z6716 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3211⟩,⟨⟨Z888,(R Z4784 u78 78),Z888,Z888⟩,⟨(R u32 Z1558 32),(R Z5852 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2364,(R Z7071 u16 16),Z2364,Z2364⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R Z4850 u78 78),Z948,Z948⟩,⟨Z1594,Z6014,Z1594,Z1594⟩,⟨Z2413,(R Z7192 u16 16),Z2413,Z2413⟩⟩,⟨⟨Z243,Z3808,Z243,Z243⟩,⟨Z1118,Z5086,Z1118,Z1118⟩,⟨(R u4 Z1831 4),Z6278,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z7459 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,⟨Z1300,Z5372,Z1300,Z1300⟩,⟨Z1995,Z6498,Z1995,Z1995⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨Z1481,(R Z5687 u112 112),Z1481,Z1481⟩,⟨Z2224,(R Z6803 u111 111),Z2224,Z2224⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4884 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6078,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 Z2466 64),(R Z7297 u16 16),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z302,Z3877,Z302,Z302⟩,⟨Z1146,(R Z5165 u112 112),Z1146,Z1146⟩,⟨Z1871,(R Z6324 u16 16),Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7536 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4260,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1336 u122 122),Z5429,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2029 u111 111),Z6580,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨Z743,Z4692,Z743,Z743⟩,⟨Z1507,(R Z5733 u112 112),Z1507,Z1507⟩,⟨(R u124 Z2276 124),(R Z6886 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4959 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1715,Z6170,Z1715,Z1715⟩,⟨(R Z2608 u122 122),(R Z7407 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3988 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,(R Z5228 u112 112),Z1175,Z1175⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u117 Z2785 117),(R Z7724 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z609,Z4380,Z609,Z609⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6656,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z840 65),(R Z4750 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R Z5817 u112 112),Z1544,Z1544⟩,⟨(R Z2345 u111 111),(R Z6979 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3451⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1093,Z5028,Z1093,Z1093⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R Z2689 u56 56),(R Z7435 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z436,(R Z4032 u78 78),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5296 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1965,Z6424,Z1965,Z1965⟩,⟨(R u117 Z2844 117),(R Z7791 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z657,(R Z4526 u112 112),Z657,Z657⟩,⟨(R u124 Z1429 124),(R Z5567 u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u106 Z2177 106),(R Z6733 u16 16),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z899,(R Z4797 u78 78),Z899,Z899⟩,⟨(R u32 Z1562 32),Z5868,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2379 106),(R Z7077 u16 16),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z4857 u78 78),Z964,Z964⟩,⟨Z1598,Z6036,Z1598,Z1598⟩,⟨Z2417,(R Z7196 u16 16),Z2417,Z2417⟩⟩,⟨⟨Z251,Z3833,Z251,Z251⟩,⟨Z1122,Z5101,Z1122,Z1122⟩,⟨(R u4 Z1837 4),(R Z6298 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z7465 u16 16) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z535,Z4184,Z535,Z535⟩,⟨Z1310,Z5389,Z1310,Z1310⟩,⟨Z2004,Z6510,Z2004,Z2004⟩,(R u57 Z2928 57)⟩,⟨⟨Z722,(R Z4654 u112 112),Z722,Z722⟩,⟨Z1495,Z5697,Z1495,Z1495⟩,⟨(R Z2239 u123 123),Z6821,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z4893 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6110 u16 16),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7302 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z307,Z3881,Z307,Z307⟩,⟨Z1157,(R Z5176 u112 112),Z1157,Z1157⟩,⟨(R u117 Z1900 117),(R Z6332 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z7593,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1340 u122 122),(R Z5457 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2054 u56 56),Z6594,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z753 u111 111),Z4708,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1512 32),Z5752,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),Z4973,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u106 Z1740 106),Z6184,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z7413 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),(R Z3996 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,Z5257,Z1179,Z1179⟩,⟨Z1948,(R Z6390 u111 111),Z1948,Z1948⟩,⟨(R u117 Z2789 117),(R Z7738 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z638,Z4416,Z638,Z638⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z6668,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z851 65),(R (R Z4761 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5826,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2350,(R Z7006 u111 111),Z2350,Z2350⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,Z5035,Z1101,Z1101⟩,⟨Z1802,(R Z6236 u16 16),Z1802,Z1802⟩,⟨(R u124 Z2694 124),(R Z7442 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z461,(R Z4048 u78 78),Z461,Z461⟩,⟨(R u121 Z1268 121),Z5306,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,(R u117 Z2848 117)⟩,⟨⟨Z661,Z4550,Z661,Z661⟩,⟨(R Z1441 u96 96),Z5579,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6768,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z911,(R (R Z4806 u78 78) u112 112),Z911,Z911⟩,⟨Z1566,Z5966,Z1566,Z1566⟩,⟨(R (R Z2398 u78 78) u112 112),Z7097,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z4871 u78 78),Z969,Z969⟩,⟨(R Z1602 u96 96),Z6052,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2421,Z7253,Z2421,Z2421⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z3841,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1126,(R Z5131 u112 112),Z1126,Z1126⟩,⟨(R u68 Z1853 68),(R Z6306 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z7474 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z543,Z4198,Z543,Z543⟩,⟨Z1317,(R Z5402 u112 112),Z1317,Z1317⟩,⟨Z2013,Z6544,Z2013,Z2013⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z728 u16 16),(R Z4669 u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1499,(R Z5718 u112 112),Z1499,Z1499⟩,⟨Z2247,Z6844,Z2247,Z2247⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4914 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u1 Z1674 1),Z6130,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7366,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z328 u72 72),Z3885,(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1163,Z5186,Z1163,Z1163⟩,⟨(R u117 Z1909 117),(R (R Z6340 u16 16) u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7624 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4312,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1346,Z5476,Z1346,Z1346⟩,⟨(R u120 Z2059 120),Z6630,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z757 u111 111),Z4732,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1516 32),(R Z5796 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2318,(R Z6936 u16 16),Z2318,Z2318⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z4995 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z1749 106),Z6196,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2649,(R Z7421 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),(R Z4016 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1184 32),Z5267,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R Z7763 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z644,(R Z4486 u112 112),Z644,Z644⟩,⟨(R Z1390 u123 123),Z5541,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u106 Z2163 106),(R Z6680 u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z877,(R Z4769 u78 78),Z877,Z877⟩,⟨(R u32 Z1554 32),(R Z5841 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2357,(R Z7053 u16 16),Z2357,Z2357⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3791,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R Z5041 u112 112),Z1105,Z1105⟩,⟨Z1815,Z6250,Z1815,Z1815⟩,⟨(R u124 Z2701 124),(R Z7449 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u106 Z476 106),Z4090,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,(R u120 Z2897 120)⟩,⟨⟨Z671,(R Z4596 u112 112),Z671,Z671⟩,⟨Z1470,(R Z5656 u112 112),Z1470,Z1470⟩,⟨Z2191,(R Z6784 u16 16),Z2191,Z2191⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z916,(R (R Z4819 u78 78) u112 112),Z916,Z916⟩,⟨Z1570,Z5981,Z1570,Z1570⟩,⟨Z2405,Z7124,Z2405,Z2405⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30631 ok30631)
