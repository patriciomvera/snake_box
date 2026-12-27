import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s26079 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 981871586225602590) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 6936768495413189017636) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646745) (lf 12483338298) (lf 1646745) (lf 1646745)) (node (lf 3154485291) (lf 1035926877858742324) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 6493974566855176880140) (lf 44535523106831) (lf 44535523106831)) (lf 62129454063665)) (node (node (lf 3422724115) (lf 119855089664005) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 8486529212276024311894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 8191201123528620867598) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884832141406)) (node (node (lf 50031738707979) (lf 1015862) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 1022431474555158548) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070927) (lf 7674674279463350894614) (lf 14967070927) (lf 14967070927)) (lf 3457327))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 963857189998084126) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 882806688678707256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 999903582021730342) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1155085) (lf 983045) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 117656066375734) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439662223) (lf 5682263785514463297550) (lf 122609439662223) (lf 122609439662223)) (lf 2023651)) (node (node (lf 83418980840614172431630340) (lf 119857371365406) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 126452159610982) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 855771900062990356) (lf 135804653068439) (lf 135804653068439)) (lf 3293449)) (node (node (lf 18144022454295) (lf 126457662455886) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860077) (lf 936831192509579286) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564335777) (lf 7305631313796454940698) (lf 14564335777) (lf 14564335777)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 981879285088993324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 124809066823768) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 7674737344151785357360) (lf 1958091) (lf 1958091))) (node (node (lf 113810124972175) (lf 94566926483500) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 102262098264122) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448465) (lf 8191029986742780477454) (lf 14027448465) (lf 14027448465)) (lf 8389566549)) (node (node (lf 118208171548823) (lf 11543756844) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 124807321583628) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 8191327227616722354196) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293461)) (node (node (lf 122606352326811) (lf 14362214486) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819308721) (lf 738678306463055904) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280644) (lf 8191327230915257237530) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975))) (node (node (node (lf 335897) (lf 11543814188) (lf 335897) (lf 335897)) (node (lf 7046766629) (lf 8486484154289517969454) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1022439175700070488) (lf 14698504387) (lf 14698504387)) (lf 1941677)) (node (node (lf 5435957261) (lf 98964502642693) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 981897975981359182) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385299) (lf 8191075022739054264334) (lf 5973385299) (lf 5973385299)) (lf 16577781975)) (node (node (lf 5972959257) (lf 119858847760436) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813337) (lf 1022424877082640398) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 8191075027137100775446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326241)) (node (node (lf 8191075032088930599054) (lf 15436021862) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 8191183119025716002848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211609)))) (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 837756400431480862) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1130506872374657072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 855787294299750436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1006739467) (lf 688133) (lf 1006739467) (lf 1006739467)) (node (lf 3154468875) (lf 102260219002934) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465358) (lf 855774098549407756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974965)) (node (node (lf 10403094675) (lf 8322482181) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 117656200904790) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 999903580411117582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195139)) (node (node (lf 102815008776331) (lf 117660227125306) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 1022401787874983958) (lf 105016045559963) (lf 105016045559963)) (node (lf 14966972575) (lf 855787293360226326) (lf 14966972575) (lf 14966972575)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 1026907584781385758) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1022435875017654328) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 8191183127821809025072) (lf 909411) (lf 909411))) (node (node (lf 11610988683) (lf 1015813) (lf 11610988683) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 125352647884854) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 7231790287708884205582) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056403)) (node (node (lf 810731505810817156) (lf 10604183582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286643) (lf 8456732792) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 6493992585651732906004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 52229017165847) (lf 13825458254) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107381) (lf 1044959918186889238) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 855775199000576026) (lf 1859683) (lf 1859683)) (lf 3244349))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 95663149203502) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1022425980218163268) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 855787295641927736) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 837765197128482862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 963872583295090746) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 855768601125404686) (lf 1712273) (lf 1712273)) (lf 16443547829)) (node (node (lf 963853893275631750) (lf 11677630510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 1022435872064864268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 6936669408524805292054) (lf 119311374549144) (lf 119311374549144)) (lf 3227927)) (node (node (lf 105014166282383) (lf 125358956118106) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564833) (lf 1022413883174158368) (lf 1564833) (lf 1564833)) (node (lf 134705812644037) (lf 6494001599448057430048) (lf 134705812644037) (lf 134705812644037)) (lf 3490127))) (node (node (node (lf 1187975) (lf 11678031918) (lf 1187975) (lf 1187975)) (node (lf 11342766245) (lf 1035923580263383086) (lf 11342766245) (lf 11342766245)) (node (lf 15906513093) (lf 5903597691702104670220) (lf 15906513093) (lf 15906513093)) (lf 7584211023)) (node (node (lf 9731956877) (lf 9060384822) (lf 9731956877) (lf 9731956877)) (node (lf 131404458745999) (lf 117656066375764) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385285) (lf 855775198195269646) (lf 5973385285) (lf 5973385285)) (lf 13872496543863466164280)) (node (node (lf 12416393367) (lf 12080578612) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 1044959917650018318) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909938767) (lf 7305658333195195957270) (lf 52232909938767) (lf 52232909938767)) (lf 3260709)) (node (node (lf 8191210140077751713934) (lf 1015920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8338874188302428700867) (lf 1022424878559035428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 8191201133424225517600) (lf 131407277777063) (lf 131407277777063)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 927828392173748254) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 1022431476434206768) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 6789194543922755797030) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 14362386518) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 981897974504865846) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 855780695619272716) (lf 114912858300559) (lf 114912858300559)) (lf 811059)) (node (node (lf 12013723795) (lf 94568603549726) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 119855224127578) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 6789077440436839301140) (lf 122610110881943) (lf 122610110881943)) (lf 3416479)) (node (node (lf 120409073868939) (lf 12483166266) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 792716004433461270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1004422578034032798) (lf 972881983183716374) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408183))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 86869875294238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1022425979681292348) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 7305757426680649449520) (lf 811051) (lf 811051))) (node (node (lf 25840603766799) (lf 1032197) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390243469) (lf 8322482230) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 6124994650483552600078) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 30238650343447) (lf 11543167020) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661720085) (lf 1022399588180606988) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 6936768486617095995412) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 52228882915343) (lf 15435874388) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916332548268) (lf 1022413882771505178) (lf 103916332548268) (lf 103916332548268)) (node (lf 811043) (lf 7969786158045244817434) (lf 811043) (lf 811043)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 8043618181331607306286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214667) (lf 1044959921273897028) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 999913479236993104) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600842271574514024582) (lf 95666572345390) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11142328842871013457934) (lf 102263038017594) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6107619411) (lf 8191048001141289992206) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 1677910037) (lf 11677925422) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 1022399588314824718) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376087579) (lf 8191048005539336503318) (lf 6376087579) (lf 6376087579)) (lf 3162395)) (node (node (lf 122606218076311) (lf 14630748250) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548449) (lf 124807321747488) (lf 1548449) (lf 1548449)) (node (lf 9003074085041039229124) (lf 6936768493214165762080) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260753))) (node (node (node (lf 1187973) (lf 12080685108) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 837768495193604148) (lf 11879653541) (lf 11879653541)) (node (lf 129756332376260) (lf 8191020978444014092300) (lf 129756332376260) (lf 129756332376260)) (lf 7449927727)) (node (node (lf 10805715085) (lf 8926396470) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 125352647884884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974708232082422267924) (lf 7674638246268285353998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007707)) (node (node (lf 14563877013) (lf 13825065014) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 1022407285298987028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909873183) (lf 855780696290361366) (lf 52232909873183) (lf 52232909873183)) (lf 3260711)) (node (node (lf 158331889238040) (lf 1032316) (lf 158331889238040) (lf 158331889238040)) (node (lf 11953868501719538221060) (lf 1022413883576811558) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941383) (lf 936853186835775520) (lf 135805726941383) (lf 135805726941383)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 963857187447930910) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1044959919931719728) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541542600) (lf 8560118003799113007142) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 14630838362) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 126450682986550) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 855787292689137676) (lf 122609573945487) (lf 122609573945487)) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 125352647983204) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 5903651739295679725588) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 981886983952621706) (lf 13825114190) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227823600260169882) (lf 124807321665558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827025) (lf 6493974574551758274586) (lf 1827025) (lf 1827025)) (lf 3227961))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 30239724199971) (lf 837764094328520748) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512069) (lf 124807724646468) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 8560136023695180660784) (lf 1941731) (lf 1941731))) (node (node (lf 81605370651179753903570950) (lf 94566925910060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 8043708259921224646714) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010252492816) (lf 855766402102116366) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121131109)) (node (node (lf 84023517546404981246148614) (lf 119858310889516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1022408384273760268) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 855787293226008596) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 10551960966121102950414) (lf 1032276) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 105015911243935) (lf 138001461231642) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 8191201130125690634266) (lf 1859747) (lf 1859747)) (lf 3293509))) (node (node (node (lf 598021) (lf 10604290078) (lf 598021) (lf 598021)) (node (lf 3825541159) (lf 95665028497454) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 1044959921408114758) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 8560226107782356140102) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 981883683739484212) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 981897974504915022) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 855771899660337166) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 2214797333) (lf 102266661453876) (lf 2214797333) (lf 2214797333)) (node (lf 11437512781245968597014) (lf 1022413881966198798) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126021967331868874) (lf 855771900197208086) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178785)) (node (node (lf 122606218043535) (lf 15301804132) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 1022425977802244128) (lf 1450145) (lf 1450145)) (node (lf 9003074083391570215076) (lf 8191147090228696973344) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063))) (node (node (node (lf 1253521) (lf 1089590) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 981883683135504436) (lf 15637815465) (lf 15637815465)) (node (lf 129756332327052) (lf 8191029985643268849676) (lf 129756332327052) (lf 129756332327052)) (lf 16040911055)) (node (node (lf 14027202705) (lf 8926396500) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 8322482260) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 7674674275065304383502) (lf 52232775721031) (lf 52232775721031)) (lf 8389566525)) (node (node (lf 7969822190145161576596) (lf 15301640246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 1022420479438716948) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418591) (lf 7969786155846221561878) (lf 69825364418591) (lf 69825364418591)) (lf 3457325)) (node (node (lf 10805829777) (lf 783713204902936606) (lf 10805829777) (lf 10805829777)) (node (lf 13490495683) (lf 1022424878693253158) (lf 13490495683) (lf 13490495683)) (node (lf 9076843046387410583718) (lf 7969930276531855818784) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 86869740535838) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 846773493613166640) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 855780697229885476) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646761) (lf 12482723847) (lf 1646761) (lf 1646761)) (node (lf 3959791659) (lf 1035926878798266420) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 855771899526119436) (lf 52232238784527) (lf 52232238784527)) (lf 13577312605488510992464)) (node (node (lf 5570207763) (lf 119855089664007) (lf 5570207763) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 1035945570361720918) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 882809990099271694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884832075870)) (node (node (lf 10404368998033136959498) (lf 1032246) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11585104749883086422042) (lf 1022435872601735188) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070879) (lf 7969822184643240591382) (lf 14967070879) (lf 14967070879)) (lf 3522863))) (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 981871587702292510) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1022424879901212728) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 1044939578295517222) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9887652990688889487364) (lf 1089656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 1035947767908483126) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 5903624714399380570126) (lf 131405532684431) (lf 131405532684431)) (lf 2023635)) (node (node (lf 10182981059645284720644) (lf 125354929586206) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824099) (lf 126452293828710) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7674566191972782178324) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 18144022454287) (lf 13825343566) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1022431474689376278) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777825) (lf 7674566195271317061658) (lf 1777825) (lf 1777825)) (lf 3440955))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 88859811120685952419553286) (lf 94566456721452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 138003206357080) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 7969885249331675054128) (lf 1958059) (lf 1958059))) (node (node (lf 113811198713999) (lf 94567060701228) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 102262903570490) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 5903651735997144842254) (lf 14027448521) (lf 14027448521)) (lf 8389566517)) (node (node (lf 118208171532435) (lf 11677384750) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 1022424876948422668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900403601361141784) (lf 5903651740395191353366) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326229)) (node (node (lf 88521357582479) (lf 14362280022) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819308705) (lf 1022407286104293408) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280612) (lf 6493992592248802672672) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743))) (node (node (node (lf 598041) (lf 11543085063) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 981880384600621102) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 1044959922616074328) (lf 14698504331) (lf 14698504331)) (lf 1957999)) (node (node (lf 3288604689) (lf 98964502642695) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904783) (lf 981897976786665550) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 855774098683625486) (lf 48933972369477) (lf 48933972369477)) (lf 16577773782)) (node (node (lf 5973155865) (lf 125356405981236) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 1022425976594284558) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389353557) (lf 855774099220496406) (lf 8389353557) (lf 8389353557)) (lf 3178789)) (node (node (lf 8191210140627843104918) (lf 15436054630) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1022418281489170468) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 8560118000500578123808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227993)))) (node (node (node (node (lf 286731) (lf 3260777) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 837756400565698590) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 124807321878576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 8191201135623248773156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812045835) (lf 688135) (lf 1812045835) (lf 1812045835)) (node (lf 11745468587) (lf 981886979388424246) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929432590) (lf 8191093036038052151308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 958515)) (node (node (lf 12013707411) (lf 8322482183) (lf 12013707411) (lf 12013707411)) (node (lf 11879702697) (lf 8486529214475047567450) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 1044939576684904462) (lf 119311441748167) (lf 119311441748167)) (lf 3227907)) (node (node (lf 120407194820747) (lf 119859250413626) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399648923) (lf 1022405086409916438) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245099727) (lf 8191201127926667378710) (lf 122610245099727) (lf 122610245099727)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1026907584915603486) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1022439173552586808) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 8560118009296671146032) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 1089660) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 126451891093558) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 8191020979543525720078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056371)) (node (node (lf 98966046916740) (lf 10604216350) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538930286629) (lf 124807724097604) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 855774099086278676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 52229017165839) (lf 14362001492) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107373) (lf 1022405086678351898) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 6936768489915630878746) (lf 827491) (lf 827491)) (lf 3277117))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 8486285992611741450374) (lf 981880382318624814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1022431477776384068) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 936853188446388280) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 95666437783598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 981886980865081402) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 7305604285601620901902) (lf 1728595) (lf 1728595)) (lf 16443539636)) (node (node (lf 963857191877664902) (lf 117659421818926) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 1022439170599796748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 855768601662275606) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 122606352326799) (lf 126458467762266) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685090977) (lf 1022418281220735008) (lf 12685090977) (lf 12685090977)) (node (lf 134705812644005) (lf 6789149504627947126816) (lf 134705812644005) (lf 134705812644005)) (lf 3178833))) (node (node (node (lf 1253511) (lf 11677319175) (lf 1253511) (lf 1253511)) (node (lf 11879653543) (lf 95665968250926) (lf 11879653543) (lf 11879653543)) (node (lf 14027366541) (lf 6493893502061884063756) (lf 14027366541) (lf 14027366541)) (lf 7584210991)) (node (node (lf 10805715087) (lf 117656670355510) (lf 10805715087) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 1035947767908483156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 6789194530728616263694) (lf 5973385237) (lf 5973385237)) (lf 13872496543863466033208)) (node (node (lf 14563877015) (lf 12080611380) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119897) (lf 1022399588717477908) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825364451415) (lf 8191102048734865047574) (lf 69825364451415) (lf 69825364451415)) (lf 3309861)) (node (node (lf 1318945) (lf 1032304) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1022425978070679588) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 8560136014899087638560) (lf 135805324288199) (lf 135805324288199)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 927828392710619166) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 972874283179769904) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 6936768496512700645414) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 14362001415) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 113258019799094) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 7674638245168773726220) (lf 122609573945543) (lf 122609573945543)) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 119855224160346) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 855766402504769556) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 837756402512576650) (lf 12483231802) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 1022413882503069718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967054545) (lf 999903580947988502) (lf 14967054545) (lf 14967054545)) (lf 3424567))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 86869875327006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1022431477239513148) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7674692308155511570480) (lf 614443) (lf 614443))) (node (node (lf 43432789811215) (lf 1089662) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 8456699958) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 6493929531958414721038) (lf 62127843434569) (lf 62127843434569)) (lf 9224480056518695862450)) (node (node (lf 47832447049751) (lf 102266124582956) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 1022401787203895308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603593) (lf 855780696156143636) (lf 48934106603593) (lf 48934106603593)) (lf 3244303)) (node (node (lf 52228882882575) (lf 917588) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 1022418280818081818) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 8191147086930162090010) (lf 1876195) (lf 1876195)) (lf 3178821))) (node (node (node (lf 139271) (lf 3539327) (lf 139271) (lf 139271)) (node (lf 1384489) (lf 837765196524503086) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 1022431477910601798) (lf 1695947) (lf 1695947)) (node (lf 8389533805) (lf 999917877283504216) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 98964972421172) (lf 1187857) (lf 1187857)) (node (lf 11142328842871013425166) (lf 102262903865402) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6107586627) (lf 6493974567954688507918) (lf 6107586627) (lf 6107586627)) (lf 8121147447)) (node (node (lf 2214797335) (lf 11677958190) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 1022405085873045518) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 6493974572352735019030) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 105014032031887) (lf 14630764634) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416589985) (lf 104464343064608) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 855780696961450016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673))) (node (node (node (lf 1253509) (lf 12080021511) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 963869283820683316) (lf 12416524453) (lf 12416524453)) (node (lf 114362766885004) (lf 5682272791614206427148) (lf 114362766885004) (lf 114362766885004)) (lf 8523735119)) (node (node (lf 11879456909) (lf 102263507550266) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 126451354222676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 7969786151448175050766) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 12416458905) (lf 688182) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1022408384810631188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451359) (lf 7231916392896497319958) (lf 69825364451359) (lf 69825364451359)) (lf 3309863)) (node (node (lf 158331889238032) (lf 774706005648179230) (lf 158331889238032) (lf 158331889238032)) (node (lf 11953940559313576148996) (lf 1022418281623388198) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 972881983854805024) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 981871586225848350) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 1022420481854636088) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542568) (lf 855787294433968166) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476885643) (lf 15301640197) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 7516880950) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 8191201122429109239820) (lf 131405666967695) (lf 131405666967695)) (lf 2007251)) (node (node (lf 1220629) (lf 113260301500446) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 125352782200932) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 8191048004439824875540) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 981886983751221386) (lf 117661569302606) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 138001461198870) (lf 1548349) (lf 1548349)) (node (lf 14966988961) (lf 6789122479731647971354) (lf 14966988961) (lf 14966988961)) (lf 3277113))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 837764097147093036) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 124807858864198) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 936853187909517360) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 837764097616855084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 927843786141843514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884099088) (lf 7305586271203111387150) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8121131093)) (node (node (lf 84023517546408279848181766) (lf 11543642156) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 1022413881831981068) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 7231970434992514236436) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 10551960965571011592206) (lf 119861129461846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015844126878) (lf 1022424877887946778) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 891817190159335450) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 204817) (lf 10603446279) (lf 204817) (lf 204817)) (node (lf 7046766631) (lf 95665833803822) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 972891875365814352) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 8560262136579375169606) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 1026919680013271092) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 113258019848270) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 7305631307199385174030) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 3825410069) (lf 113261777895476) (lf 3825410069) (lf 3825410069)) (node (lf 11437512780695877238806) (lf 1022418280012775438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331868826) (lf 7305631311597431685142) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211553)) (node (node (lf 122608365592727) (lf 15301836900) (lf 122608365592727) (lf 122608365592727)) (node (lf 855787295642878112) (lf 1022431475360464928) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892455) (lf 855785095008026656) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 1384593) (lf 442375) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 981883683269722164) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (lf 16040911023)) (node (node (lf 1204243) (lf 8926494804) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 8412697199984778100822) (lf 62125695688745) (lf 62125695688745)) (node (lf 65427317923927) (lf 8191183109130111352846) (lf 65427317923927) (lf 65427317923927)) (lf 14020088513050675347516)) (node (node (lf 1269787) (lf 15435874358) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 124807321649172) (lf 1531963) (lf 1531963)) (node (lf 69825364353055) (lf 8191147084731138834454) (lf 69825364353055) (lf 69825364353055)) (lf 3522861)) (node (node (lf 1319071) (lf 8412526032412612132894) (lf 1319071) (lf 1319071)) (node (lf 15369543875) (lf 1022425978204897318) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 8560226086891635212320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 837756397747126302) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 1022420481317765168) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642343) (lf 8191147092427720228900) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379454317793767374980) (lf 12483354682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154468899) (lf 98964368916532) (lf 3154468899) (lf 3154468899)) (node (lf 52232104501263) (lf 7674566187574735667212) (lf 52232104501263) (lf 52232104501263)) (lf 13577312605488510992432)) (node (node (lf 1812127763) (lf 1035953267547095140) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 117656066588758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 936853185627815950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093884496544902529118)) (node (node (lf 102815008776339) (lf 113262180548666) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 1022439171136667668) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967038159) (lf 8191183113528157863958) (lf 14967038159) (lf 14967038159)) (lf 3178801))) (node (node (node (lf 1335435) (lf 3473779) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 981871588507598878) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1022425979412856888) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 6936804530807277813808) (lf 909421) (lf 909421))) (node (node (lf 1206973497100812292) (lf 983047) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 90673421238059478307651620) (lf 119855089664054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 6789068429939049660430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023603)) (node (node (lf 810731505810817156) (lf 126454441230366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 126452159676518) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 8191075026037589147668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 52229017165851) (lf 13825409102) (lf 52229017165851) (lf 52229017165851)) (node (lf 1423171021246464044) (lf 1022435872735952918) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1712289) (lf 7969714100451206758426) (lf 1712289) (lf 1712289)) (lf 3522875))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 8412526041208705155118) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 138003609010270) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 7969930285327948841008) (lf 1859787) (lf 1859787))) (node (node (lf 96217938911371) (lf 810743599364210734) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 6493947546356924235790) (lf 14027448465) (lf 14027448465)) (lf 7852564533)) (node (node (lf 711652314142883974) (lf 102266258800686) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 1022425976460066828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 6493947550754970746902) (lf 14564384969) (lf 14564384969)) (lf 3162391)) (node (node (lf 105014166282391) (lf 14362312790) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564857) (lf 1022408385615937568) (lf 1564857) (lf 1564857)) (node (lf 130307766132933) (lf 855774099891585056) (lf 130307766132933) (lf 130307766132933)) (lf 3342663))) (node (node (node (lf 598057) (lf 11543830572) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 1026916381008625710) (lf 7046832169) (lf 7046832169)) (node (lf 14027415749) (lf 1044959923018727518) (lf 14027415749) (lf 14027415749)) (lf 7584211047)) (node (node (lf 5436088337) (lf 102263507337270) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 113258020077646) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369429) (lf 8191093037137563779086) (lf 48933972369429) (lf 48933972369429)) (lf 66527500640313)) (node (node (lf 10268893333) (lf 126455917625396) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136297) (lf 1022431474152505358) (lf 66524279136297) (lf 66524279136297)) (node (lf 23354622036) (lf 6494001593950499291158) (lf 23354622036) (lf 23354622036)) (lf 3195173)) (node (node (lf 8191210140627843104910) (lf 15436071014) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 1022420480512458788) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 855787294031314976) (lf 135805726957799) (lf 135805726957799)) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 927828390294700062) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022424879364341808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 999903581887512612) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812062219) (lf 1106004) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 102262903357494) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 855775198061051916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 974947)) (node (node (lf 14161191059) (lf 8926511228) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 1035947769384976474) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 8191327224318187470862) (lf 122610110881991) (lf 122610110881991)) (lf 3260675)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 1022407285433204758) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 882809990636142614) (lf 122610245099679) (lf 122610245099679)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1035914784036143134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 124807321976892) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 855787295105056816) (lf 909355) (lf 909355))) (node (node (lf 774698310208405636) (lf 1015815) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 126452159529014) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 5682272792713718054926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1859795)) (node (node (lf 98966248267908) (lf 10604232734) (lf 98966248267908) (lf 98966248267908)) (node (lf 33538930286613) (lf 1022395190134030348) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 855775198597922836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453)) (node (node (lf 17044242358287) (lf 14630469716) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 1022407285701640218) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 855780696558796826) (lf 843875) (lf 843875)) (lf 3309885))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 95665565122606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1022435875822960708) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 999903583229689912) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 95666438111278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049777679) (lf 981886981670387770) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 7674539167076483022862) (lf 5839167571) (lf 5839167571)) (lf 8523817079)) (node (node (lf 963857191810515078) (lf 119858445107246) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 1044959917515800588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087635) (lf 7305604289999667413014) (lf 6376087635) (lf 6376087635)) (lf 3293463)) (node (node (lf 87421577519247) (lf 14630649946) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548473) (lf 1022420480244023328) (lf 1548473) (lf 1548473)) (node (lf 128108474179749) (lf 855775199403229216) (lf 128108474179749) (lf 128108474179749)) (lf 3211601))) (node (node (node (lf 1384583) (lf 11678048302) (lf 1384583) (lf 1384583)) (node (lf 12416524455) (lf 95665834098734) (lf 12416524455) (lf 12416524455)) (node (lf 15906513037) (lf 855762003921321996) (lf 15906513037) (lf 15906513037)) (lf 8523735143)) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 119855089664084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 6936768483318561112078) (lf 48933972254741) (lf 48933972254741)) (lf 1024123)) (node (node (lf 10805780629) (lf 12080627764) (lf 10805780629) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 1022401787740766228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938719) (lf 6789194535126662774806) (lf 52232909938719) (lf 52232909938719)) (lf 3162407)) (node (node (lf 1297054836638023696) (lf 1015928) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530236715075) (lf 1022431475628900388) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805324288167) (lf 882809991307231264) (lf 135805324288167) (lf 135805324288167)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 927828392979054622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1022435874480783408) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 8191147093527231856678) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 14362402902) (lf 10403045515) (lf 10403045515)) (node (lf 12550791339) (lf 117653516222518) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967751) (lf 8191147079233580695564) (lf 131405666967751) (lf 131405666967751)) (lf 2023669)) (node (node (lf 12013756563) (lf 98966650126366) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1035953266674679908) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7969669061156398088212) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 981871590588432522) (lf 12483264570) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9224227824150619963546) (lf 1022418280549646358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827033) (lf 1044939577221775382) (lf 1827033) (lf 1827033)) (lf 3522871))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 810742499382820908) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022439173821022268) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 7969840213335401267248) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863667727) (lf 1032199) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 8456732726) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434513) (lf 6789077437138304417806) (lf 62127843434513) (lf 62127843434513)) (lf 2007157)) (node (node (lf 84022336846697872777953286) (lf 11543412780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337364) (lf 1022405085738827788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 855785094202720276) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 10551960966121102983190) (lf 983124) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 12819325087) (lf 1022420479841370138) (lf 12819325087) (lf 12819325087)) (node (lf 1892579) (lf 855785094605373466) (lf 1892579) (lf 1892579)) (lf 3195205))) (node (node (node (lf 598023) (lf 1105925) (lf 598023) (lf 598023)) (node (lf 2751782949) (lf 8043708253324154880046) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 1022435875957178438) (lf 1663171) (lf 1663171)) (node (lf 7584194605) (lf 1044957172092174430) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 98964972666932) (lf 1140973581) (lf 1140973581)) (node (lf 11142328842320922066958) (lf 102263038083130) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107586579) (lf 6789122473134578204686) (lf 6107586579) (lf 6107586579)) (lf 8523800679)) (node (node (lf 3825410071) (lf 11677974574) (lf 3825410071) (lf 3825410071)) (node (lf 11437512781245968695334) (lf 1022407284896333838) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825607806998102042) (lf 6789122477532624715798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490079)) (node (node (lf 122606218076303) (lf 126459138850916) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 138001461280800) (lf 1515697) (lf 1515697)) (node (lf 8707908163813707907236) (lf 7674638256163890004000) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391829))) (node (node (node (lf 1384581) (lf 12080701492) (lf 1384581) (lf 1384581)) (node (lf 15637749925) (lf 963869284625989684) (lf 15637749925) (lf 15637749925)) (node (lf 129756332376204) (lf 5903633720499123699724) (lf 129756332376204) (lf 129756332376204)) (lf 8523735087)) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 126452159529044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721043) (lf 8191147080333092323342) (lf 52232775721043) (lf 52232775721043)) (lf 2056411)) (node (node (lf 14563942553) (lf 14362001462) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 1022413882368851988) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418639) (lf 7305703369191469744150) (lf 69825364418639) (lf 69825364418639)) (lf 3326247)) (node (node (lf 158331889188880) (lf 7600842271570151194654) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681115941660810297348) (lf 1022420480646676518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 999903581619077152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 1035914782559600670) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 124807321944120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 8191201136722760400934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624369291) (lf 1089648) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 8322187318) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 999903580276899852) (lf 113813078204559) (lf 113813078204559)) (lf 2007219)) (node (node (lf 10182836929063844724740) (lf 10603888670) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 125352782266468) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 6493974571253223391252) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 119860592590926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 1022424877619511318) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826977) (lf 6936696432321592819738) (lf 1826977) (lf 1826977)) (lf 3309881))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 94566322176044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 124808529952848) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 972881984928546864) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723245044590043142) (lf 94566926155820) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707655931444491223180) (lf 963872580610719802) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884049936) (lf 7674521152677973508110) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 8121131061)) (node (node (lf 87421443301523) (lf 11543707692) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 1022418279878557708) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 999903580813770772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227925)) (node (node (lf 88521357615255) (lf 125358687682646) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819341473) (lf 1022439171539320858) (lf 12819341473) (lf 12819341473)) (node (lf 57731139018789) (lf 972881983452151834) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 335889) (lf 10604306462) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 8043744282121173909550) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 1022435876628267088) (lf 14698537163) (lf 14698537163)) (node (lf 1941733) (lf 8560262142076933308496) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 1035926879268028468) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 8412679181188222074958) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569923) (lf 7674566188674247294990) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 5972893717) (lf 12080283700) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1022420479036063758) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 7674566193072293806102) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244321)) (node (node (lf 122608365592719) (lf 15301853284) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 1022435873407041568) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7674674284960909033504) (lf 57731273252903) (lf 57731273252903)) (lf 3490135))) (node (node (node (lf 1646737) (lf 1105974) (lf 1646737) (lf 1646737)) (node (lf 8560118009301034123428) (lf 8486529193584326639668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523139599) (lf 855768600991186956) (lf 44535523139599) (lf 44535523139599)) (lf 16040714415)) (node (node (lf 1543675923) (lf 9060712532) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 981902374027870294) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775720983) (lf 8560117990604973473806) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 50031738740763) (lf 917558) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104750433446281258) (lf 1022424877485293588) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12913148743045081579550) (lf 8560081966206000955414) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359023)) (node (node (lf 1319065) (lf 810734802801426462) (lf 1319065) (lf 1319065)) (node (lf 15369576645) (lf 1022431475763118118) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 8191327234213792120864) (lf 1908841) (lf 1908841)) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 8043618172535514284062) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 846773495223779376) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 855785095276462116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 13825531982) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 98964503232564) (lf 3959808043) (lf 3959808043)) (node (lf 100949364581849158054887438) (lf 8191075021639542636556) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 117656066654294) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215052822) (lf 972881982646845454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162371)) (node (node (lf 120407194820755) (lf 12482936890) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559979) (lf 1044959918052671508) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038111) (lf 8560117995003019984918) (lf 14967038111) (lf 14967038111)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 8486529181489698734110) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 1022431476971077688) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 855785096081768496) (lf 892971) (lf 892971))) (node (node (lf 1206988890464952324) (lf 1106040) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 90673421184014633310388236) (lf 1035953265466703926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8191291231262545068174) (lf 855765302590472206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056419)) (node (node (lf 83572884127876) (lf 10604118046) (lf 83572884127876) (lf 83572884127876)) (node (lf 1482805) (lf 126452293894246) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8560009907512451268628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 18144022421519) (lf 13825441870) (lf 18144022421519) (lf 18144022421519)) (node (lf 1423205656064065580) (lf 1022439171270885398) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 122060287901856) (lf 8191075029336124031002) (lf 122060287901856) (lf 122060287901856)) (lf 3195197))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 810743598894448686) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 127558584090728) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 8191291214212866113584) (lf 1859755) (lf 1859755))) (node (node (lf 113811198828687) (lf 95666437537838) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189349391) (lf 963872583160873018) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712329) (lf 6789095451536813932558) (lf 1712329) (lf 1712329)) (lf 7852433461)) (node (node (lf 7895918115861830975622) (lf 113261375242286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 1022431474018287628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 6789095455934860443670) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 122606352326807) (lf 14362329174) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564849) (lf 792721501991600160) (lf 1564849) (lf 1564849)) (node (lf 130307766132901) (lf 8191093047033168429088) (lf 130307766132901) (lf 130307766132901)) (lf 3457359))) (node (node (node (lf 79791760605869320014184452) (lf 11677319173) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1035923580129165358) (lf 7046897705) (lf 7046897705)) (node (lf 14027415693) (lf 5534662810227242549260) (lf 14027415693) (lf 14027415693)) (lf 8523751535)) (node (node (lf 5436219409) (lf 8926167094) (lf 5436219409) (lf 5436219409)) (node (lf 131403384938639) (lf 981902372551442516) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933445) (lf 6789149494732342476814) (lf 5704933445) (lf 5704933445)) (lf 13872496543863466164312)) (node (node (lf 10805780631) (lf 12080513076) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136281) (lf 1022435872199081998) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 6789149499130388987926) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 8191210140627843072142) (lf 983152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 124807321780260) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 7674692299359418548256) (lf 131407277777095) (lf 131407277777095)) (lf 3342681)))) (node (node (node (node (lf 286739) (lf 3342697) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 8043708244528061857822) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 1022425978875985968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 8560181053094384680996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 14362001413) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 113255335444534) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300615) (lf 6936768482219049484300) (lf 114912858300615) (lf 114912858300615)) (lf 974899)) (node (node (lf 10403111059) (lf 9060728956) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 119855089844314) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 5903633724897170210836) (lf 135804653084887) (lf 135804653084887)) (lf 3293443)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1022408384944848918) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245034143) (lf 936853186164686870) (lf 122610245034143) (lf 122610245034143)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 86869741076510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1022424880169648188) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 7231970450385677025328) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 1106044) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 8322416694) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092016033906830) (lf 5903633721598635327502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859763)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1022398488668962828) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 6789194534027151147028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 52228882915351) (lf 15301640276) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058221) (lf 1022408385213284378) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 7674638252865355120666) (lf 811075) (lf 811075)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 95665833558062) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 1022439174357893188) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 999903583498125372) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 95666572329006) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11142328842871013457958) (lf 1026922978078392378) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107603027) (lf 7969687072256372719630) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 1253401) (lf 11677859886) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 666610816820346894) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376087627) (lf 7674539171474529533974) (lf 6376087627) (lf 6376087627)) (lf 3326231)) (node (node (lf 105014032031895) (lf 14630715482) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548465) (lf 104464342868000) (lf 1548465) (lf 1548465)) (node (lf 134705543946405) (lf 6789194540624220913696) (lf 134705543946405) (lf 134705543946405)) (lf 3244369))) (node (node (node (lf 1646727) (lf 12080021509) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 95665968349230) (lf 15637749927) (lf 15637749927)) (node (lf 15906414733) (lf 8190993956846249820172) (lf 15906414733) (lf 15906414733)) (lf 7449927759)) (node (node (lf 14026940559) (lf 126452763508790) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1035953265466703956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704818709) (lf 855780695753490446) (lf 5704818709) (lf 5704818709)) (lf 1040507)) (node (node (lf 12416393365) (lf 12482723894) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750364184) (lf 1022405086275698708) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 69825364451407) (lf 6936768487716607623190) (lf 69825364451407) (lf 69825364451407)) (lf 3211559)) (node (node (lf 1297054836638023696) (lf 1032312) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042054213) (lf 1044959919126413348) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 891817190561988640) (lf 128108608413863) (lf 128108608413863)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 927828393113272350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1022439173015715888) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659625) (lf 8560081975002093977638) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476787339) (lf 14630821978) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 119852807913526) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 8191183108030599725068) (lf 114912858267791) (lf 114912858267791)) (lf 2056437)) (node (node (lf 14161240211) (lf 10603642910) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1035953267077333092) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 8191029990041315360788) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 981886983952621714) (lf 12483280954) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224218816401005428890) (lf 1022420479572934678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967054497) (lf 8191327228716233981974) (lf 14967054497) (lf 14967054497)) (lf 3211577))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 94566321930284) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 1044959920737026108) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8191201142220318539824) (lf 1958125) (lf 1958125))) (node (node (lf 81604190059559036492267526) (lf 1106046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 927843783457488954) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099144) (lf 6936651389728249266190) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8389599349)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1022407284762116108) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882121) (lf 7231952420594004721684) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 10551960966121102983182) (lf 1015892) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819226783) (lf 124807321698330) (lf 12819226783) (lf 12819226783)) (node (lf 1859779) (lf 855787293628661786) (lf 1859779) (lf 1859779)) (lf 3260741))) (node (node (node (lf 335877) (lf 10603446277) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 927837189072076846) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 1022439174492110918) (lf 1794251) (lf 1794251)) (node (lf 8389501029) (lf 7969930297422576746566) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 963869285229969460) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 102263038115898) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698602707) (lf 6936696425724523053070) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 5972893719) (lf 12080037940) (lf 5972893719) (lf 5972893719)) (node (lf 11437512781245968695318) (lf 1022408384407977998) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245001371) (lf 6936696430122569564182) (lf 122610245001371) (lf 122610245001371)) (lf 3522847)) (node (node (lf 105014031999119) (lf 15301738596) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 1022424878290599968) (lf 1515681) (lf 1515681)) (node (lf 9003056068993060733092) (lf 7969786161343779700768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424597))) (node (node (node (lf 1646725) (lf 442373) (lf 1646725) (lf 1646725)) (node (lf 12416589993) (lf 981883682330198068) (lf 12416589993) (lf 12416589993)) (node (lf 129755929673868) (lf 855766401967898636) (lf 129755929673868) (lf 129755929673868)) (lf 7449731119)) (node (node (lf 14027071633) (lf 125353251864660) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 8322416724) (lf 1450033) (lf 1450033)) (node (lf 48934106587207) (lf 855785093800067086) (lf 48934106587207) (lf 48934106587207)) (lf 2056379)) (node (node (lf 14564139161) (lf 14630469686) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 1022418280415428628) (lf 12416622745) (lf 12416622745)) (node (lf 52232641437727) (lf 7674638250666331865110) (lf 52232641437727) (lf 52232641437727)) (lf 3391789)) (node (node (lf 10805829785) (lf 8043564129339985739806) (lf 10805829785) (lf 10805829785)) (node (lf 11953940565910847266820) (lf 124807321796646) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8781695141208057757862) (lf 1044939577892864032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 86869740781598) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 138001461477432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 936853187238428710) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 1106032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 981902372551442486) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491847) (lf 5534689832924518449166) (lf 131406606491847) (lf 131406606491847)) (lf 2056439)) (node (node (lf 10182981044251920580612) (lf 117658348077086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 125352782299236) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 6789122476433113088020) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 1302559) (lf 125358150811726) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1022425977131155478) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777873) (lf 855771900465643546) (lf 1777873) (lf 1777873)) (lf 3359035))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 963864886579478572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 118760007295064) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 999903582692818992) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723245044522893318) (lf 94566926450732) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8707709976289488486540) (lf 981886979388637242) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712335) (lf 7969669057857863204878) (lf 1712335) (lf 1712335)) (lf 8389566565)) (node (node (lf 118207768879251) (lf 11543740460) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 1022420478901846028) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048106303450790821912) (lf 8560181044298291658772) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3277077)) (node (node (lf 88521357615247) (lf 126458199326806) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564861) (lf 1044959918455324698) (lf 1564861) (lf 1564861)) (node (lf 59930162274341) (lf 999903581216423962) (lf 59930162274341) (lf 59930162274341)) (lf 3211591))) (node (node (node (lf 598033) (lf 11543085061) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 963865986091106350) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1044959922079203408) (lf 13893197963) (lf 13893197963)) (lf 15906676909)) (node (node (lf 3288473613) (lf 98964972896308) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221903) (lf 963883578277150798) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 7969714093854136991758) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 3825475609) (lf 117659824472116) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 124807321600014) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 7969714098252183502870) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277089)) (node (node (lf 7010483411371519295630) (lf 15435956326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5033730115) (lf 1044959918857977888) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 7969822190140798730272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))) (node (node (node (lf 1384601) (lf 12482723845) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 1026919679543509044) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 8191048000041778364428) (lf 52232238784583) (lf 52232238784583)) (lf 131407076245678)) (node (node (lf 1812111379) (lf 117656670666838) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 981902374833176662) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 855787292823355406) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884832141422)) (node (node (lf 50031738707987) (lf 983094) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104750433446281242) (lf 1022425976996937748) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14967070935) (lf 855785094336938006) (lf 14967070935) (lf 14967070935)) (lf 3440943)) (node (node (lf 1319057) (lf 86867056181278) (lf 1319057) (lf 1319057)) (node (lf 1026930679425286276) (lf 1022439172344627238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 6789194542823244169252) (lf 62129454243941) (lf 62129454243941)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p26079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52e026814a819f012c06740c980960322065c04b019504a601d8128828b01340a2412d807604b22e9c5b30ba5175e2d985d68bf316d42fc45f78b6a17da2fac5b50be917ce2da85f2845b00f41164231807a08c2119c03d04650ffe01f83fe87231bdc1c843938dee0e4a1cac6f707290e5e37b83969ce71bb473945d58b6617522ecc5b30bb13dde0258f7696271bb4589401f807a007a798c6f51e613c260278f088e0f1c1c00a40998192025c04c864c87cf10842db83e70d653de635981191ef13dee3238299052e1acc26cc4d909b600ba7bcc6470c8a027c77e47c99c2638941a98d6e8e2719b42f047058dde19cc24487050e261f227bbc0ef09223dd21f2c3e5083d3dd604c80ca9ee7012c02782ee9ee3196410982a496271bc43778b129edf01442934f6d8b72191c11882bc9b8f371c692832f1bc1007e036801f04613dae00d801d03291c5e37687169ed316b433886dd047617827b3c6750dff1bb437f4ed98d7e195c37dc6ed0df51de640e87789cd70a1c73546ff8df63b6437f47c7903a1f1a3cfc56b0df91c5e38b879e9d273a4c3494f6584aa30027b1c2d705ba0e627adc0671eb6029a3ffc81d0ffd1f4e33685de8e3b20ac38e80668ec31f4c0f787af0ec11ff63fe883310813d860b480848e8b20dc3a24821907e20843494f4b83de3d2c3a44f5f8fc21cee41c873a947728d41cf8a3a9ebb10bc2a14f5b9e921c6a3f1c7e310563d663ae81f49eaf03f409b4ec782d60512393cec70e4d3d56426879390661e4a7a9c6c5104720cc41186929ea320ac3f14f4f8eb21cbe41b872e9e9b1f8c7a5c82b0eb93cfe7a58f3f15fd3d2e2b5857515c51f363e68f4990721c9a767c3531d9d3d1e07b80849e8b1c9c41c874695bb15ac2b78adc9e87158c4e4471f80ce1c7c3f2476790561d9a7a0c0ef010906660bb8084832f066401181969e7f15bc56f4f3d82aa058c2824f3b89ae0f9c20e4f3984ba0852797c32506463c0a771c6df1e5d1f6e41987da8f4b1ec43d24807903a201a423c6f31dc51bfe423879f0dde1bfc347837c9e6f3a2441d4ee78b5a3b9a79ac6d50cda1bf2799c0ed01953cc632286ad0abd3cbe099835a9e5b101c2ef4f0788a611c2730c4450109397e37b8e5f072e398419183251e0d1d4641b87509e571d7c794c71f00cd397e37b864b052e0a6472f4f278eba1e6641587988f3b1fcc3ce4f2589a21412791c5ef0c3d204633386fc8c6b204431a4f058dee1ac419183251e0a1582790c4dd005d3c7e2758e52907b1bdc2ad86b107311c46388883c8e2f1c5c41d86fa9e3b1bdc14a83b307293c6e06384aa88bf117c3ed47e990921fa2741c6f70322118c7418f188e071bbc3814f198dee0a640c883969e2f1b643804f15821e053277dc6f7031a3bea296c2f70d0d149e29686a30a4d3c4e33a8f118dde1b6437f445f9066213222dc45f08b600ba76ec45d1db93c3e37786d50cda1bfa2f1c5ad0bc53c362da867908361b842fd4f0b84de09a42e94f098b6a16e412547eb907e1faa783c4631e0b11840174f0388b211540174e859d0a1faa780c02b03293bfe402884c9dfb16dc2dc802e9df7135c2c685609df31b5c2ba86fc9def099c1308e069deb398c40a477d8caa3ba4342877d10922052756c6611d593bce3338ef18dde1bfa777c0c7052a0ee41784eed852a0bc2775c5b30cbe3ab23c1ced9108d1c5638a87828eff1dfc402c83310093ba614082f9059d3b9e20385e29dcb1c1476b82ce9dc70c6c1be42c78c4e18cc34382c709113b8605a813303753b7e143831b07053b7626b85588dfb1bbc37e4edb87360f6a76cc84910751e0640e87809daf1e0440e884e9dab092433d824c9da7041c0944ed1809e092433d82d89d9f0dc4033879b0e3f204c38f4ecd87c2107a1a6c03d04d20814118434386861a741a640ad80720ad40564ecb82b203fc08e81f11d931cec763c8390eb53b1626b855a9d87043408586b29d830c741c84ebf8d4a1ac42924ebd807605bc042451d8bde10fc28e4ebb840a08bc1168eb98d920d1a75bc205045d3ad61a383430d9209d430f4eb380a20f94229841c9d6337bc2158df69d5f10e421d84709d5b1bdc147864c9d5719e4754c4530c991476027851c824b04240924ea784c60db2752c28b0cc2115c326451d849a00b421045198a3a14643594ea380a210fc0424ea1822e00e40934e9f856e1d9274ec1090672049274dc7650cc20aea74cc3c507aa374a3b2c03901590f4e41c876485b309a416c43c387860f4c1e58e2c85b3013c102824c849f0b64027826b049d1ef641b87bc9d2f131c0424e958dde1b643824e93904620cc3d14e91831a3a3e1da8e809d1b041c0954e758dea160473a4e8b830e062c0174e8990921e7a743c6ef06361b641c18e6f0dfd3a16388884a9d071ac42b0461b8c361582740c6f7051e0eac1ca4e7f83d60d741ed4e7d863a0d2a2e8c5b30ba139ee37a84570abd39e60be8382836b04cc0da4e7787f600ba736c6f51cd939d622e85588b171bd426b858b08ba1582739c6c30cb60e8c37d4e718dde1c0438186890c4a1bea737c84b0f4320fc3d04e6d89ae11742c585589cd70c641be4e69888a1882733c72f106e1f2a732c3230499398e42488468e271c4c4284e618abe1ac41cb4e5f8abe186e26e84df005d186630c80830c35) (q (ReplayFast.packedGroup 6 0xbb43b980ed1e6609e43a6819f010a20940b88d20a08f17241ff5045884e37bc2198df308460f8420e850d1bea14546ac84f300c6017c0bd9043820a06bc0f181370d221d1c64190419e92029281fc423084e10d46f78df71d9a176c2f7823f1b991a4604780e901951a363468691207b3bc4737ce6f06f940ee1388230a073080c10c82410b76176c30f4e61807e3982008cf2900ce1d2c3e28139002210223eac7d5105d40de3fa86e8a06b13442668aeca0671c84416468f8d1e0df2818c0d901ae3752817c08d017132a607280db19a512ee0198037195112de25b805f097540b62198c5ea05713ac08f50298cb61b0437d502789b214a2812c6d51e1e3bfc3e950238d4a1ac42945021850e0b4273cc4391cf1407e146864ca03b1fd4426501b8406085280cc2b1045d405e0b8812ca02b12042845013864a0e5a808c1670295403e39d8746a01b19e4326500b81220652804c1ad19b1401e1cc832502993f662668fd8a00b1cac39f5003852a0e62800c10f028d3ffe18b83569ffb0a047e348398cea20e27fdc20d0b853fe633c86e1083617ca7fbc44b0c453fd610986c50b853fce18b88229fe30e7c4134fef8cea1c0a7f6c3ab1f553fae36788229fd30a1c4154fe7873e259a7f2c28b05e13f8e36486b29fc30a2c3264fdf84560d2a7bdc31d1ef63b027abc6c91ead3f7637086b29f3f12fc22986791f3d3f261d98fc89fb719cc74a4fd982663f5e29a85049fab05940a24fd38456174a7e8ceff1ed13f3e2d686dd10453f3618e839286a30d444114fcb85320e527e4c2951f393f1e05a867705a13f160a68f1502220e4a795cf2b03d93f0e2d586bf10453f0638e87329dc70c6c7714fbf8c960afa7dec1330dbe3c927ddc16b02953ee620b802e9f6f0c741a34fb58712065a6cbcd97034e34327d9c16702893e462668f909f6308ac32f85d89f5f19741ff4fad8cfa19327d5c28f07213ea618e86b29f4f025c0684fa5851e3e72049c0930ec93e8e10f82ba9f43115c2ac4f9f883612927cec3a91d813e561d98f6c9e1717cc2fc86370cf63c2c7ca82489f3717f429886e69f331e0c37d4f97841208b27cac2050ba5207e1f0841c86ff1bec79b837e8fbb1f7440f4f9384de09227c8c5350a051fde3fb882c9f1f19741fe85d09f1b20844254f8b852a0bd27c4c35d06893e1e04a80c89f0b1c444174f83821e3e060b481449eff09ec30e4f7d8d7218043744f6d852a0e427b1c09501a13d6e38d878b06093d5e11583449e7302540654f2d897e114c25240cf81de033a78bc2790c393ba6188830f01093b9608781449d77149c29284db02893a7613c86209d3303b406744a78c82129a73cc3e1084139ae383870c909314d4373483f80623d6a163c677058d20e63778ee48133012c04c48378b663db23bec2f90ef9186e37a861a906700f475d48318db63cb2415c6f31cf11c4e2d6871290531bdc7b148278de639aa412c0451ead1f4e2d687d2903b00d479c481b8cd63ba2409c6ef1e2d202e1eb8e98900305bc74e45c18b56170208ec0330239177e2d685de843700d410d4217806a085a10cc0350431085601a821487e700dc1f943f1806e0fc21fac03707e9028e01880a2814b00c405240a78062029a09cc045027104de02281368277011409d4135808a04d2090c033024102de02180b68177010c05d40b9808602e205fc043017d02f602180bc847f011c11f4241808e090211ec0470479048e019812287ef00dc1fb4243808e090a08fc033023d102e024840a881b0124206440980921022207c049081d1c0637787008bc316b42f04777907e1dda3eac83f0fa91fee41f87fa8e43212439047f7909220023ecc8490fb11e3e424878e802b204c00a47b790261eda3b8c8130ee11da640987688e57204c39547d19026202a3c4c8130f111cd640987348f87204c3e847c190261f0a385c82b0e151d2641587488e7b20ac39e47b190561f023cac7b10f291dee3d8877a8eaf1ec43ab47dd8fee1f723aac7f70ea918d640e8634901f207440d47f5906620c23c6c8330f191f5e41987d68f5f1ebc3fa47bb8f5e1eea406c7af101d1f9e3d787e68f8b1ebc3e247f38fe620323d6c7f30f591e2e3f9878a8ee71fcc3b9476b8fe61daa384c8390e111ed641c87b48f4f20e43d34707906e1c1a3b6c8370ed91a4e4148692903f209c3494723904a1a4a390c81f0d25019e39180668e371c8403347198e36019a386c71900cd005638680148e1f1c3c00a470b8e160052384c70900290df6379837c87071bcc1c1437f8de60dfa1c0c6f30701155637885548b8716ac2e143e580a20f927bac04b1ee93b1e0268ec69e67012c7994f3b80a23cea76ec6f51db93b461348ed09dab013c76a40ad81e602b2785c5b31e153b4e01d8ed29d9b01447664eef8cfa3bba78ac04d1e293be63398ef89d8b1bd47624ec18dee3b0275bc2691d6d1476137851c824b00ec0924e9f81223a7a124c04f0491092e027824a849b013c1264251809e0942210c0510841107e028841e883b014420e422f807a08ba732c04f1cc9157637a855c8ab71bd42ad43998dee0e622b0c6f50ac1156637a85588abf1bd42af43e98b6e0fa2095c03b0255049e01d8126819b012c06640d1809603422fdc5b50bf53a3601d8e8c828f01340a34149809a05220a6c04d0299) (ReplayFast.packedGroup 6 0x320c23285ef0bce108c824813b1be600e42868515083610642e78ea30c2e0ffc6f6842d209d173e6ac8df51b9a0bdc07a80e91be2336417981e70592120c0d989f48b9b0c841bc44659bee10d42188df1040311ac6f64021827637cc0108df7086a413a02ac4bf0839008602a8dc5007a41242118275040237b4398802107c2417c042420180aa371413a8201007a4124212842d1bde37c475180ef19b210946f78d21027637cc82484230a9213bc09d8df300c613cc28685151bea356407e81b3023e403c4124341841208c2100c0551b8a04ec6f9904908462f445ea82011bda10c42128df71bde085c093833f84ea00a47618341060f172c11842178a261522100c0551b8a04ec6f9904908462f445ea82011bca0cfc094802b07fe17342e78df71d623b0c21a85131be212fc40f420180aa371482482011bb60ce409642018402367c045805f0542028c396878b0e521e6402a8dc52092018c0329043060e0b1410b837306e20c9c76981291ab200a41a98dcd07db09a41244217884618446fb8275040f1734311420180aa3714824803d05ee2004092833f07b5015610b829f00aa081c69083ed04de3734101904900be0194093812d02120c9c6cf8215011608021f6c03b2092108c042801d024d081e10b8055053e41241f68203040e3734027826f1cc213bc6f643ed842e015414f904907da1c941978ddb04f613bc6f684651cc11c96031805f00ca08543b587410e5a130608e80090145119602f80650846012c0108cd907fe02242dd8464840f018c02f800b001e081a1f6c21720920a7c1f6806309821cfc83144c180be41921f6c06300ca09bc13d8dcd1bb6080c197812320b2085210bcdf7086a029e6f880598276167c6f9405580aa37dc21a905c80ab016469080a71bda10b46f880ef19b202242128def00f60a7c09d8df32092017c211821701461c9402a80fd1ab214542a44217814e37b42168df101de3364044829f00be019423280a71bda10946f7807b0846080c2608dcc80b3029c6f6842d1be203bc66c8089053e017c02c82018ece1ca4051405980f6029c6f6842d1be203bc66c8059001e03ec14f9049103a0c9c0944059811210946f7829f00be019405187290e4a1d9c02a82170402004c1018dcd0bde415a02ac4251bde016402a84230b760fb438382031e463732053c29f00be019421190050016022466c80ef1be2109c6f783e107fe16ec10b87670e52029a833c109024d419639580a6a0c7048c193832f06f2376a802d00508460ffc1f0905f9bde109c82ec4c91be1401603d829f00be019421185bb01461ca43b38217040637342648df1084e37bc260c5ef0c41119605182170ed61cb2103c0a3200a047a09dc4331be204ec07a8c8301de336407c8dd300f610bc6f684291bde0f8421b8df708462f445ea846508d2130420f85db0bce17bc3268dcd040e417c1018dc50e6317341ff420785360a7c6e285cd040e08ba09dc7311ab210bc6f684291bde0f8402884331be210dc6fb904900c601942118bd117aa3984137827504f609e46e68dc51bb6374c101835308d611942348c83053e417466c8497083a107c27985db0bce09043268773012e1d34065819f0275417602f80650592022482e823ca0c303fc08f4731885237bc028842f1bda10cc6f884371bee412402f842320c23b3423d849719b211ac2608c831cc20224137827504f237346e28dd305920a7c05d8731014541862198df1085237bc21b8df70bb6179c2f78dcd097e132421184291bde10bc6f683e1083a00fc02884331be210dc6fb904917a22f54730827504f211ac23284691b8a374c641864d04060a7c82f8cd9012e03340658293028600ba82fc05f00ca0b24044823f20bb028c7a4876ea0b7124c28f841ca0a7026c0ca5049a09237cc2178ded085237bc1f084331be210dc6fb806508462f445ea83ff097e16ec2e685c9083a107c6e285db0dc217bc6e6820320a634840b2816f1d8635646ed835304821dbc1e98219064e04aa829d0491be610a46f784371bee108c2178ded07c2107c2f78dcd040610cc6f8846517aa2f4423485e70c9a1074279807900c6046c275905b065e376c0b48d5901fa047c829873919b21d1404b80cb033e209282dc06300ca086482c8122a0930194211816b02ee05c46ac8ddb1a42151c824859f1be2109c21684351bde37b46fb8e79082e17bc2ed8dcd06a60ffc2dd85cd1b8a0cbc101821904821db43b150598ed61d0282bc05900aa1c1c101824d1b99415604480b9014a1cc67a48730a0a73484031805f08d6320c044811f20a3401405250498a8e4124827c59f1be1413608e900f026d412e197811d0e7e1cac3b480a500160862824c423084e10b46f7881f1bd93d167a280a4a08b0c8401740bb811202ea821c05f00ca0a841804753820a060c09b87490ea540fe031805f084611ec5e88bd5084e10cc21a8def1be637dc0288ecd07c210742f584f30a1614542868d591bea120c66c90470d6640fc82290431b3d411601f806300be3d8c04a8115033e0334017807901da03a418f82091ba6320c6e2829f01461ca43a488250252348281fcbd517a2109c6f784331be6108c1f0841d0a1610d46fb8ecd0bd6411c35985151ab213cc2f385ef00a200fc0318065058a41146cf8095022a00bc1008293207e))) (q (q (ReplayFast.packedGroup 6 0xc0e3408302a1b70b245b449d58b6616d44ea49d7821204aa4ead0db13ae181430589d49503180454050eb824a01ac86850e98e5e02da869c72703dd2eb62d985b921a52db65d98bad065e2db2873c497083d43960a98136a1c71edc3a549df8d421ab42da85b70a5614a4249841e93af16cc2da89df0c02275a870c5b30b7209d411850df89321a42181c2c9060521c6438887501094376434886d0109434601d90d0a1b716cc2da89d913ce17fc4f050d78b6616d486b89b2a1b3019c3dd83f6a1af26c42ff89aea1ab0d3417650d384e608c2630c84d1e1d315e5e58bc3065e2dba5d3cc5718c213fc5d350d18212024477e50cf8b6616d4040807f0c39433633386cd1de13f4e3648fd29e4710fc791471f8e3e14f2865c42907ba13b4206853f0f821f92864c65f0ba1431e0b590c58a2a10f42a44f2384de3c8a861c3e107fd43063db87e4a17f146c29186b2a17b1cec08e50bb84da093285cc10702ca052285bc205045942d60798764a1670c8c14b83909f2717ec7c985f2a163176413a85d0a0eb19741fd85d8858319841604e0b8d7241d264dcc9b1c160a7c71b41e9809a012c0f450ab831a219c8554f218c960a5c7908558a15f115c2ae50ab831a42ac1cc48678d62219a855c64b052e0a6430d506ba0d620b2842c6e11ef542067cc86fc8a6714cc4a748318b5a20c2836c41b1ff221ac29785fb1d8e09bc01482489e0b05a40a5494d9086203c341491380f20512299c53312a9219e2b084631e0914ce33389530ca614cc433894d0b02252483689130d624202489c953210a244c1cd894b8df620ec7318ef0922725242c090ab1226252a856c21f20f942ae4a4858109ae4202489cf1910d221b484084dd09be00bc802818d1286244c7788579109a1f6c7ec895090d7106c370852490cf219c4a9479f8dae1e7a299c9530ca6199c4a390ab0a6625444a9908510d221b436686fd109a212c3ed87110df60e6c433894d09ae397c4a58949031a42ba433c563129114ce4a390ab0cce42b4299906d0df914ce4a489530ca642ac333908510d621a4433886d109e21344258851101e1f6c38887550df6158c1cd894d1cbe15fc2c1817b1296244c36b84cd128604cc0da81bb0a0a142406b8161090214cc341868704ca3d6638e8f58a15f244c7ec8942a15b42044a450ab8aea15bc4a5894d09ae159c2b7857b129a244c0c6855a9df73bec0c6864b0731420684c9080a153182c37350a78656170a852c18d07253aae2da8eaaa14721343fa86e6a08b0a341489044a1431e944298ef0a13f15fc762509da0e6170a84dc57f1f4142662b18952a12f41cc37350958fee177a849cef10c5a0df2848c78d0fea208c19a84e50dd5423e37487f51031423637085f28e47084c39187ff0b85422e31a8722a1134074778508785060df2842c9490d762542841c5fd05ee1a12840cfa1129941fe25f8f069f13213c42687ff0fea170c374820d1f1141be837884e88ef08ac1118e7708ed41f618e907c88ef115c78c847708e203d43b2507d9cfa0d140b78126a0f708ac32f82baa0f31fec40b5037a06e213283bc60b0b8641cc37450758c161702839c7fb105d3fee3ff8ffaa0e30b0c15f821f052200ba837c80f0d0941b636c8942a0d7398c37e50698d860e7c37d50659dea1bf27e9c65f1fa53dee37b8f7a8f2b3da411d88090f2a0d6a82ac1ad20a9409e0148023027e409a831c0d7034607b282fc421083a3acc806505d8292416608981110d65415e04780e90eca1a4406484530cfa200239bc7c50e6d413e06d80a50e521ec42408408a09319ec176504383263f24064503f9cd61c32807c4ed01fa048223cc4790c7611ca3b0c0e50ec212e2802c323052e0e5a7f0c11d06da1e743a0472d884a0f7408f872d07e13b760b681269da7177411f42218442197c2e94eb18bba08fc20787c50ee93aa61ff865d1d5139ae3a2876d026a08f40cf82c5019137ce01880e10e1911a624884690c9937be2f384a3083d2f4e2f585130841285e06e8031008a03f4509c7190e76047a508c63d0c9611d23f1c06500c201743f1853c941f1b242ec49f58f8a1d3a3c5c4ed095b0f741f844a7894e12b2181c71b0f160c0a40ec6370c8211d2400c6611fc11cb63dd87428b9f043c763454d88561c72285c4350d020b3c16982850512036c73544658c76192c15d43e586ea0f6a10bc46708da193209dc25f006a01140aa8f28814f09ec7fb405982ba03f427f81388043108c09d8df30042374c02c80f91be210b46f684351bee109c6f783e1014e411c0798c8301da3364044903f17a62f445ea8bcf08ea192c320845708a63acc1f285130a1a145428585ef1bea35640f386b305ea06cc18a89f5142e28445078a0d142619ac3668ef10a9a1aec7c640a78b8a0ffa02cc0591bda10b405340598042374c824803f00b237c421384351bde37dc13c8ea28403125c0664021842e37bc2138df10042320c2128200842f008464184650846173c10b872580f6188210bc13b1be61c9428a8d590a1614342e78423209200846418465042e00e417b8bd117aa3a8c137827b1b9a376c1a980591be210b46f683e1208e3b343598edd10021cb41ed48019ab237d46cf81e30aa206bc500472d822a02441c5819a8e4b04ec6f99049084615222e7c13b1be6412421185490042) (ReplayFast.packedGroup 6 0x136e00b80d31d4600a4118843f0056301460481731ba2187c07280d70bd638cc676833b092e136c20e4ecb81c238ca059c4ff008a015c07d80230e721cfc3de87451e52102489480d308f602cc2f6c19f230512b6698815101f601948968e2e87eb04bc00e80170052034c042817702ea1f246e8824901ae46121b4c42500ca38ba19fd12f1b55076e4fa840c80cb00ac39840618e6238ba02bc02904a601940ed8d6f2312389412f82671c0238e402b843f089611147188e351c5e0cfc69884ad064e0d7c11885bb00c10cfe8c48e2504ce38e412f8e0104b2384c1298029180a302419f4057a31238941338e3904be380412c8e1304a600a46028c0900ae0cfe8c5833e80af462471282591c26094c01480570499018627683dd00b2438c1fa405780564624712825f1c02099c71c87311c5e34c412c8e1303b635bc03085db0bde38c402b8e35095a13fc1b490ca80af00ac8c48e2504be38041338e390e6238bc12c8e130bde38c41ee802904a646442f685db060e34c40ed8d6f00ba015c6028c09231e15240ba8dd1224a1acc08b8ecaa24b462471281db1ade017402b81151d9736ac0d0912506be3b2a8c7d1891c4a099c71c825f1c0200a412982310b8e0c1c11682591c26076c6b7806500c203ec011801d002e301460484f309b210348c786b30f8a0afc08a874f1b5604dc0d08dd1232705d4899519180564624712825f1c02099c71c87311c5e34c412c8e1300c203ec1908eb50bde44b4718518f80520a2c124518d8bd218828c5c5ed049912b6030900f09da1cfc3db84ac837f06fc82b50c1a18214f28c4c3c51c59461e0bb8378a2ff17bc126517da23633b2256c065095945ee22283fea17b10fc2104f478942032a419c22d219208c22e5c17703f3112c2a441db84a6076c712816903f1148600e801708823d1a0e3c4f309f2052c0e38e3683b7041c698806104a603ec014802b04b2097c1338e131c0238e412685ef1c621cc471781db02d638d4276872c83b7099c71c825300520964709824d0bde38c4015825f1c02301460485ed20b2172c3988e2f07ba0c9c2ed824906ba041c08888330bd234c4032806101f6148471a84ed02421ce43de840d09e613e40a58e3703b607647f245218056097c70082671c721cc4717844b0a92094c27985211c4a07e60fc83788a43041c698806500c2094c07d8029180a302412c825f04ce384c7008e39049a17bc2f685db1c6241641ee85cb081a0c9c85e87be83f305a48bf8e3922f60c9c0838d31021e36ac089825301f6007400b8c051812461c70982551c020cec370814b22fa148404281f91ba1461e19381071a62018402e825301f600a412483c31ba2047439d875b03da45d48c2d16519d946060788764a2ff0c9c0838d31021e36ac08980fb180a302413082671c0238948bf833aa2f7094c014917b1c72096c8bb517b864e041c698806500c2094c07d8c051812460482c86c922f6187a8c1c0cb19d9460619381071a62043c6d5811101f61a541a3917f8a42458e1eb8dd08a4305a4030805d023a1cec3ad81ed034a458c2908e36a2fb019403080fb22f710fc22584451c6238d471784ed02421cfc3db878aa2f3044c014905906760c1a8bbc24d1c2545d60d381a31ade043c6d551738dca45ba8b8c08b014945be1eb8e24a2db109c204516b82a606847a58136a2d338cc24b8ceca2cf110c042516585ca38b28b1c19f0342052c6b75161980a30240cf81a722bf415c676515d821e05220a3c10703ae051a89cc19f034a06a46b791391b55456e0488e9a8a9b01242a65159802e00740424ec39d86049a19dc33b066e1aca8abc42708fe12e2260cf490981455602281a11e55178e41088030bc5454e22384930a1a10728a8c3370461453e0d490e4a29b19e42fa514b82b241828a4c03303ea1d6c3ae873b0e3a000c08f4731888a1cc285bc269216d451e24080b8a28b06b48174a138066284a8a1c03302ba10cc50951418386415a89fc3dd0bba102a89ec1d31f0d44ee04480a2a27305ac8005137923624842b7892ca26b03a43b25133807203c404244918922126c3265101894e114c252881d0cfa4402898c6b70df50b7e24e84a30c990b5e16b82df0c9944be07f912d89de1cb2895c4230f661e2a0e8c1d1200144a627f8136a24f03fc197811c840f11141034f4d89d607bc7a6853c8b97172c1a6471b8e361e741b6512582a604140d08f4b0269448e07f815d09d6448608f8f5f0a79447e250841ca23b09541018218a237128479c51198f823ca40008408a22f038c7955115812e0b5c0664ec983de3b2408f51138872128440f5111806e10bc794510f811a02da886c4ff17511fee2e187fb10052f8e04a8efc96ef2f945f18c1b06622dda5b2c0d716c9442e3408bdaa2132dbc0ae8bdc95df181457750f3865a056c08e50f1a1e231442168c5e9ecb43cc7b28beea20f0cc480d510582c205645c1510381d2440604780c8a1f7191c35785b30b721a6415f82bb21a243ea87fcf290dca1e6c1b950fd8116028a81dc5b30b7240ea87dc347046143e60b28107024d2f965f28b7906562dc25f2c32d065e2f9287bcbf5065a2dca87ac07f044a04b2879c26104b62f82878c4350862312a5a3c0dd01ca2d1a260c73b098143be1ea82ba975b27545df433986722eb2876c08f0199)) (q (ReplayFast.packedGroup 6 0xb841fa82491e520b141728ced22ea02f4201882485c303ec08e87390e8a37448b081348587384c3e4903882eb004409e8d3100ae03ec00b84eb023e1ce439f876d0f6e0b0c0ba8e2f085e44443c583f707e238c42dd8013087e3a8c791861f1c26176c11f8241058a0b846e880d701ca33b4719849721d90b860b381730f910b0e02b80fb01a603d48a18e3282eb03ec275811f0e861f9c09e8057003a11ac71991430866036c06980e519da14f47308dd109e6059c6b780b389fa13fc71b91131c610046698813d191e004416181751c6a057423480fb023e1cfc34a8057060e0b848ac8e3502ba037407080d51ba238cc676816702e6144c0598e3088d3015c07d842308923b2c509430781f6057408f873f027a015c06982e1a22238bc2e4862282eb04f402b80fb003a005c015844b208e38bc1708d6f02a2047c39c874502ea02142a480d309e6284c212842d1c6238cc286833b1c6e453c6e8417582a2015c0ba85c71ba238c42128a1685c3112c09e805701f6007400b816b010a034c1708a13084a431c71842e1821e36ac0458017089600740b5808500c605640ad8dd11c4a0cec07585cb1c6633b427985151c620f7482742c39a62301460482c302a205740ad8d6f1c6a389418390588587323c0088d3101f6007400b802b023e143c06980dd01c203546e88e3319da112419d80851c6a059c0b980b31c62125c1618512816735bc22487390e8a00cc07d8023180a302489480590166067c3e483dd019603248c682e108d238ba289c023003a005c0158497083a032c0e590268a1f323c0088d3100c2380409e80fb00ae284c211811f0e7e1da4395801d002e00ac6028c09014a002c006808b011236ac676810f022e04546b786b30a1e38d45e98e31084e38cc077808502ee389419782190b76188a287c0fb00ae284c211811f006600ac8a180b31c6638c424b82c38bd6107a008cd31058634c4015844b09de38bc82383ff0b76112c0308e011a62015c07d8c05181217b46b78151002205d40bb8dd11c4a037482540119a623024602844b0bda35bc0a880611c02008c00e8017005245642a480d309b2132471980110d6604542e68dab1c4a022c8289126802313cc6988d6f02a20114030803300ae00a435285130dc2143c1a58e31049a38dc8c384270f9211fc00845ed82d6136e82c85170a910da63a0879d06e50b0e2758e348573112c8c940b3885202ca100c2b90c7a0b0a058d12908f612042f640619a620184015873100cb13bc71740619a6202c46b78369027a01846e881670402015c07d801700ca284c71780d31d461cb47184369980a30240ae815b1c6a38948bc83078a2e172a09ec02909b5018601580611a6202c46b781590402015c07d801d002e00a46028c0906d20c1c7198449010a05ac09e8e3509da136c50980dd01ae17be8af8c8e89b701240238e3122fe384a183c369040202c46b7810f1b5634c407284c51c6a05ac2258306898b03940ac805701f6008c2768a131d920124021819f034a38c4256cced1e8e38da1b4cd31016235bc0878dab02b2080402b80fb005601f403c80d306d238cc1838e3509da284c7648049008606947188ced1c6e147c88f43079a6205640588d6f180a302410081111a6200cc02b8029218e152471884f30a2e1444024905922f238dc38683071d6a11fc3de85db081d0da6069815900ae03ec0778ced008613bc5094201816235bc015842306d238c40328e2f085e10b471a8e3302d614548ac84c5083902c669880570046005c015812f02a212b4718843f00ca38bc058842f085a38d471991531c6e0cec6e887bb1d4605dc2e3874d0ee608046768497083e03342ed85ef058a384c3e48242840305442178e35002e00ac2168e3322a638dc21f833b1ba21eec75185c70e961cd43a38bd300be00a46028c0909b6323c236820108f6123c24a91450c9a36ac1568117022a08b47f1822e8403005c751843f0056080226dc08909b51eee0d4842d1c66017c0a880ef01ea33b4647808909b61d6c0f744db80be410219dc17501ee4562058c4ad1c6210fc6988151008a00cc02b801d005200ac0588bd309b601e4069870d0e3a1d14394833b0a3a374489980eb191e33b489d829b045a08bc1908eb88677008c00e80170052301460485cb09b20cec1bc44db82a201140198057002e00ac75185c70e96136c79445c782ea37440bb851d887e04bc07d802b0a3a38dc2868421223e17bc67687c922ea04d228ec12f0352453c09a84f30a3a1f2226dc1751ba210fc07280d71c6633b424b82018a8e1072058c4ad1c6201947178d31005238d427680b10b76136c1168def1c4a432c2e385bb09da10fc0a880450066015c07d80230056301460483f70f661ed43dd87450fc21c643a1900f04020ab482f84f302720d8c29f4201991e0afc07080d5051638cc1008ceca19713b40a880450066015c06990d89bdf00a411685bb02a20114019805721b210fc00b802b180a30240698ea302e6374406e80e501ae323c7198ced055a37bc10b44db816216ec69880651c5e13b40a88327201e1cfc3db83f6816312b471880651c5e10fc6988151008a04bc019805701f600a411883270642403c39c873f0e8a1db479480d309b63ad41a385db0bde1a6c70987c9023204e409a824309fa067c058917d1c6d) (ReplayFast.packedGroup 6 0x45ba008c0110b4638d2008c42300fa001c0838d6f008a04246d58057004600ac0ab80111c6210fc21c8e391c5e00dc058813d09e613f471b82b91e521f948b984e90a8504f60838d6f02ae03ec09b874f0fce0b9a058c19f035e06b42564011800e041c6b78157084601f405e8e33021236ac07d8023005213fc0588e2f088a38e40088001027a1ef43a29129033e06b4676833f019611ec207413d816238bc2228e39020e35bc27f840102ae14c42118045021236ac08680570f961f7c38682c31c6e149c2ad83fd08fe154425b85410c162bea008c007017a38cc0588e2f088a38e40838d6f09fe055c21180110fbe0b9a058c1071ade13fc0ab842300fa03ec01183dd027a1ef43a280b1081104f61ee8037020e35bc27f8157008a015c07d8c0518121c346f980db191e0b0c67690571c6e067c23f912913ea45b205ec00702da041c6b7801d002e04f407b85211c6a02147178423089210ec71c8e3109fe0f7400887b300b313a41f8401180521ef426240079a62085c71a84eb00b20c1c0b3813f002238e410b8e35086e02f4698805701f6007400b8a13023e012402180070e7e38c467687b701d6021421c83f11c5d0c1e09f8059002238e410b8e35086e02f469880571ba20c1c71784ed22910c1e0878dab086e015c07d84eb14263b240248043034a38c46768e370a3e444a09fc2171c6a34c4275813e8487039406b80dd1c6633b42088c8e827f04fc71880d300b2004471c82171c6a10dc05e8d3101f6007400b8243010a05a40b38e251ba21b9407280d701ba0fd47198ced191e13e42088e3684870164121813f1c62004471c82171c6a10dc6988029088238bc1ee912b0f7a0c1c262c33f08190c1e0118d31017a085c71a80111c7210dc02c810f1b5604fc71883dd060e323c27c8e37082233b406b859b1ba110460ec90de860f034c06e80d520c2374467687390386032c3de847b0932102427c8e36848730146048e3301ca038406d8dd1191e4504676413f81a6016410b8e351a62008c2758307027e050c8ac843b082238cc0658242860f02f469880fb023e034c02c80111c72085c71a8437017a007400b87430fce0c1c7178439010a05a471286e50a850c1e0698059021e36ac0088e39042e38d421b8d3100560c1c6e884c501ae38cc67684698876125c20e43078e861f9c39f87b70f86016406980111c72085c71a8437017a059c8ac843b1c66038406d8c8f19da3d740e1869107ee11ec30584b685c3147c15c4059802238e410b8e35086e02f4698805701f600ac6b7804500b238bc2768a1305c213cc27e84ff1c6e38c415cc2b9087638cc07280e101b637446478ced0942072c34842e1823e1d0c3f384370a7901666b78045002238e410b8e35086e02f4698803300ae03ec18380591ba213ac08f82e10e7238cc3a2833b10490c1e022803300ae00ac27984fd09fe38dc7188439083a0ae423d84930e3a38cc0b9c7cf097101660088e39042e38d421b80bd1a6203ec00e80591c6210e41838c8f226605cc2758e250dca0fd2183c0591c6210e46b78045002238e410b8e35086e02f4698803300ae11a4712817322b2034c075871919da3d241834469886e03ec37284eb07eb047c7af853e80b335bc10b8e35017a34c407d83f500b21d1c39d902a87eb34c40088e39017a085c71a8d6f008a10dc019805700520cfc1fa8c8f08d233b42358e330902036c20780678f8a019a234c3c30052459412443f58052004471c8d6f042e38d405e8d31078609241fa80d523090fd6022843700ae03ec2758a1287870f0c3e4433f8bb617748bb430781120292173d1730a810b86072871e8587301460480e101b6323c67681cb20ad0ae620e8493223e38cc121c0db19d9085e0088e390b3e38cc21a82b91ba2039410b8e31087a14c405e8d310066015c01582e1083a11ec1218d6f021e05ac6d59159058633b402191751f8240ba121c0e51c6200cc02b80fb0056301c60180450e1a3ca450987450e7e047436382431c6e447c6769175026e04d426686df0a060c5c3ee424381ca090a170c0e50a2a14346b782431c6d0b0e6e880e51a6200cc02b84a1018238dc1218d6f0a2a44e442d8f2a848701140d48f2a842f02f40088e391a6200cc02b82e11c66111c10b8d6f02d64564069854d0eba0b0a10bcd31057237441708e33088e02f40088e3900ae03ec00e801700523014604833b060e034c06e83f501ae0214647813519da05dc3a687471c4a1dcc39d811d064e0cbc700846d045a0ab424890ed058a085c1738242860f0ae46e882e11c660c1c19dc19f004606a48ba8e3719da126407780ca8487384c2ee8242860f012402b80111c7210ac05e8d3100660ae47958dd085870ae41618dd085c334c405e82b91ba2004471c80e50066015c2a6875d0572374407282c3817a07d215cc3c91c5905d6087833e827b111c19d40bd9a62056c712815922c5018623d847f090238dc67681d901950046698801d002201840ac815d1ba20ae471a4061802204f40308e011a6200cc02b801d002e05d471a844b0572374405e80850a92034c07480f509e633b471991751e9620946b7810f0a2a36ac718808d084e3f048a340bd803a0ae46e8844b027a00cc02b80fb005205ac0bb8d6f1c4a0cbc08e87390e7e1cbc3a2876d0ed214747188e2d0586)))) (q (q (ReplayFast.packedGroup 6 0x9ec7098e311c0238e42ee82030a9213cc0a185111c6e004467681b1011a121405c8737081d004606580c908f60b147584007800201fc041800709e600440ab80b28023001c000808309e601fc00880b38a9238d2058c3690241022620e914d0841004600384f3008a00040418057005613fc27e8e311c6e107415c847b092638cc21980111b5604246988033027d019e04480668023001c27e8e3709fe38c40158001010613cc20e84931c6610cc88f8ced08f60ae4022812f00ae03ec0d6902f0e661d2438e8135006a380413982690f91001e00380110b4a3742033c0d50149001e0088dd11c6604f4022800100f6015c07d8023005602cc6988109021604346d580bd02e6001c03381370e961d147948df3006a323c3b290f51c01019e000807b0046067c0d69182800f05cc01580b31a62042c08680bd021236ac022800100f6015c07d8023180a302423d80071c5e019c09b874b0e8a1cd479491191be6451401a8e31191e1d946768e010946127423782ad0c99019e23d81091b5600446e88045025e000403d805701f6008c0cf81ad016233b47188e2d01924464172874b037d001e0b980b31a6204246d5804500ae03ec01b80070e9604dc033813882e7302406d8ced01c2323c60280111ba2085c82b40b380223744059817301c2036c6478ced0d22085e0e48e2c82e702cc01980111ba20114000807b00ae03ec0118173104a085c0cf826d04d209bc0658e251c0238e4676832f086a06cc7948e370e7e048427585971c6905ce3a5803300ae001c79481731c5d085e0088dd1025e03ec0dfc3c3027105ce0008083005610d42138e391c62107c30b917a816700cc022800100ae00ac0b987690166001c7948e2f086a38e4137827504f6384c7008e2504060cbc10c85bb22f502ce0088dd1180a302407080db191e33b405981bf1b5502ce06d8ced01c2323c0b987c10ee211ec0088dd101f602cc09b874f0f5e085c0e58e370aa215f210bcc051812415a059c0db19da017c000807b00ae008c0cf80b1019238b471882c505ca02cc8b68e13002608f20b9cc0518121d2c412819f02e6038406d85ee82e703ec09c882508f600cc0338dab022e04540b94067833e0114000807b00ae008c0d680b119da38c4064842700ce02ca0b9c47b0066011402b802b017a04fe38e8172816704bc20791651c261f242ee827b1c710046022812f000201ec02b80fb004600ac0a980b31b56045c08a81091a6200cc09f8e3301ca02f4794870d0e961ef44128139229e067c8ba8e371c5a33b489e82e50196446c70987c908f638c413d8011081d04fe0598dab021234c40a980fb067643943a387450e761d6408f84ef1c5e11ac64780dd03dd02ce07d81a121ca1d143ac815303e10166101823c8023177471c4007806e10b4794400181f6001c08481071b5635bc0088dd103420004719805919da035c046813f016638d40fc80f5191e085c7a290e4842f05c42798548816704fc0088dd100b233b400381071ade04246d580b31c62035c0a981a101f600ac0f7916b0eb213cc397841d08f640ba059c0111ba2016467680d7000e041c6b78153021236ac0d0804500ae03ec894874b222202cc717413f8022374402c8ced01ae00047198007020e35bc0a981091b560684022805701f610ec22384411c6238d4717912922221d2a02cc0011c66001c6028c0901de02cc71781f91c6a04fc64782170e8e1ed41738e3107ba10bc02c42e781de008c015843b092e107c87684670cf620043b24217800e000471980ef03f238d40838d6f002237440a981091b56068407d802b026e44a427984fd1c6238dc21d911e827f001c0838d6f002237440a981091b56068406e813f03dd07e600e801702e2111c042413f816638bc01b8007020e35bc0088dd102a6011402b875d0ebe1c7488884231c6a05c48ac40b3800238cc00381071ade00446e88153021236ac0d0846b191e037404590d3014900060088dd1000e041c6b781091b560434085805701f600ac07280bd042e323c09f80371c5e000407481f91c6a45ac27980b283f3007400b817122cd000609f800103f238e401580070216043405e80111ba203940838d6f021236ac0d0802919da0b9c71882c309021ccc3d8833f08150b9e09f80371c5e00446e880e5000e041c6b781091b56068407d802b087245ac42b84f303c2162420e413f80ae001c0848dab020e35bc0088dd10056042c08680bd027d0b0e046914683f300ac003810b021a02f40088dd101ca041c6b78153021236ac0d0804500ae03ec173870d0e8a0b0c09b8e3109e644a471a817103f10b9e0158037006a38bc3988e00858710fc07d8057000e04246d581071ade00446e8802b0216043405e8217191e03940a981a1003a00a43978745026a04dc279917f083a1f2423d8ebd228a03a467640bd884610d42138e39017a38c210bc031027f03940a99154817b3014604842d086638bc10b8e348023001c086810b003a00ac6028c0902da02f4719801122b244cc647813f086a10b421984271c7238bc71a8e31042f411c5e986b2827f04246d581071ade03ac67680d3027e38c42409054827f04246d581071ade06b4018804500ae03ec015813f1c6a055c386872f0e8a40bc09b847b09e6107209fc1071ade04246d585971c6e120c82a413d82aa) (q (ReplayFast.packedGroup 6 0x213c426884b0ffe1fd438885c30dd20cac37d4757a0d23cdc7f8474f8bfe3da23a3c319073a421a3a1c60b15dd1cde1b186d30dd1178e2d685e288cf194c2334243885e090a39ac1611e991cce14c8f208e6318e487d472d82b63f821f3c05107cd11ce36c847285e710dc179472b820a45aa044c6cd011106d62bc81b48e27057c83146dd820e3f52363c6dd0f291a36314868c8c4b1b7c7ec461b8c7220da30bc66b0ef917be3338f1085a3056c16845ed82b6449a161c0db058517ae218913e8b9b055c89440bd88c202f212ac255220d172e12d8ed28b931b3c7be436989320da22e3c4491d39018e22c80628b7f09cc8a8414782ca051a103c275040d165e137917e8afb095480d45498ca2382a29fc66f106114f621d905a8177035405d452184e2406228fc0db206114760738ca88a2715ec7ed45118daa1c4a287c1511049143636a87d28a071bcc76f430581b20c14874878489f714cc4a243ed81d20fb226dc08f226913160b69066896f03b488a44af8872430a256c0e921d9128e3648fb0893b10e440f4205840a3b42247c4391d99120e01e8eb688ff19f406382f488e74284423446f834e06a467d42b986420ae2233cf991e21109676b8fc6883b0574890440f8c4a189c81e440b816a19dc2bd86fd109e1e043e382d50c6612320ccc27703310fd6138822c867b09e4311412d82de04b419e8ec287e310cc073870c87db023c348867d01910f7e0e683df0cfa3e1a1efc1cd1e710f0e37085f886d30764067433f808a055c38e433b81de12640ea8f38860f19f425442f384ce058c38e42eb81e602c2173c0ed1f0d0b8673384b885af190c32584ae85a30cbc09142cd8c6e190c15d42cb813a026c32642b9863e00ba156c20507d90a4630d827d831e00ba121d0c107e108f637b8fa8842f0b5c0768098838f10ec20f41bf85e6190c17541b78cd60b420dac1b50eae214c74a405580aa11c2085c579021505d67d7847482e711cc23a865d218504f62db85b307fd02fe05f81b6822716dc2d9808107fd042e40981b5017f1d5442840bd804e00ac26e81930abd02ce07880b181221d9204fc65320d1022635b908080c702a4148809e80c33c7c69e4057850e3a1a02ac6610eca11e2009c2f912a5004679487e50a81001e2538e791d6619e425540018002020c03f801309e602cc0038d6f020e34c402a84eb0021015621480551c6100460098011000e35bc0838d31000201fc02b80fb00c238c402484f91c6e284c12181c71ba1018603080010022001c6b781071a62015c07d811f14261d0c02387e71c26150c136826f1c4a1b9471c40618002004c27980071ade01fc0308e3301ca036c6e88ced0386052a030c02b0002020c00984f3083a018464780071ade0b8471b84f509f610842ed86790022041c698811100ae03ec0148c051812123c24b8ced00c638e4058827304d211b47128089023e193437286950e7e0ab41a387d1046616ec30a40b1802600ac0038d6f05c238dc27d84f500c638e406b8dd1000200440838d3100ae03ec70080bd04da3894372832f016102f600083d704f9018e01580071ade0b8471b810f1b5606c404680530002020c00984f30842176c20e847b0022041c698803300ae03ec6038c03180a3024137827504f617ac7098e011c4a4164101832f0d6a048403187390e7e38bc397876d0e0e1da405f824107be447416682cb069e16fc845406181c203548b4401380c238d40038d6f020e34c427580611c6a004c71880550022001c6b781071a6203ec8904061802601847184055800e35bc08881130002020c01580bd1c66042c71c84371c6a145402a410b8056001c6b78113022202f4719805f0022041c698810f1b56000407d827504f63804712832f00c238d427581210e7e1cac8b8842f191e11ac7174061800e431c6b74013800e35bc000807f010600ac6028c09002610a4212842b1c6a38bc71c904709b5004e0038d6f020e34c4000810b1c2609b471282691c020cbc008810f1b56020c02b802b224e1ce439f87bd0ed2018471b813d0812004c1ee82191c5e16ec1ff413d800201ec011847b090a33b409e80ca80c3001c6b781071a6200cc02b8049002200040858e1304d238041368e25021e36ac893873f1e5201ec01182431ba205cc030859b1c6505ce0038d6f020e34c402b80110e7e1d043ce87690e721ef4000810b1c2609b471282691c020cbc1378e39081e102400982190c020dca085c10b19da000403d8023027a032c064867d1c5a0b8c00880071ade041c6988001010600ac6028c091d5205d4717413d800e35bc0ec8143000e35bc0878dab1c6e044c2ad810d8aa226ea085c0071ade000403d8023021601842428e331c6e001c6b780490022041c698803300ae166c6e8917501ae3caa085c0071ade012400881071a6200cc02b80fb0216004c20487bf0f7a1cec38680d701b63744719811f09d6168471a410b809200440038d6f020e34c4019810f1b56000402b810b081e10242ee83dd1c7238bc13a827b1c0238940318f290e7e449a031c0db01aa018a085c0071ade043c6d5808d009200440838d310066015c07d87bf0f7a1c2438683dd01b6035471780639c6611ac6474011800e35bc0838d31021e36ac000807f00f6020c02b802300c6016c0ae815b1c6a389413690c504e6) (ReplayFast.packedGroup 6 0x41f4342822b05f224da871c0b50a653f7687189ea82930ed40c6858303f632a47ee90ab03c601cc0a4418b83162702871cff31fb2062e0f98926830f265c3ca8991219a21343fa898903e6212470985fd0c1624641b18583215e061c0c58885110226341118958a1bf0fec2384fff86c63ffa77dc7f50d7616ac77d50d9881e252a423c83b0c5a3a244234efb9df6208a869c28105f20a9a3d1c5b50f45423633d908ca1970d8c70950c7876614ca820c6bb208143163ec8624a18704440a648138f1e384a0f9c1f30af21f6c40950c18cce119a422c60b108942fe3c68332a1630e7c34650a180f20c4a83ec31d0696042483e4f0587aa3c127efc41507d13f76192818f07253f5e1848fde8f47135c7ee468d86c60c6c36686f30f461a347eb5083a106433284dc84d0df9425e014819283e715e431241f183e2016c0f95095a0b20532849c3a312954246348833b08e9423e270882290571aec4154fdf851641ea77dc6bb0c163f7a273c4e7187d3a4e14183a120523cdc1be4c3f8c16425c2a4486793ae04ac19283929057133429a8c3f10451fb62b987ec8eff1dfc16a47ed86361bcc267817d0fda1554319862f1d2620aa2c6c18d0b1a219c77d47ed863605f43f6508b8d9a2042742ce850f3d421e333879e8ba314d426686bb0fae1fd42e884f0a07b0c643668675050e40f22e8c5d110910b2e1658192a107182c2d586cd0dde1aec427884d0ffe1fd47ef88228e471b3437785ab0c161c8a33bc44f0ced41e632182bea0ef1064839c3fb07d114ee35d853b06d61baa3fdc7e70ff61562837ce631d12424a831c6010a213e6e7fc8f9b10d53d9e1d082830cb63d9a814c3a1205141863288634a0b703ac0654813909a204a3e8c2830fa1415601e803b069541466e98d71034e33ba827c4cf0d271bbc349504b8cea3bc280ed01d1fa509a673190cc849709a412550478cce194c4a550418c16152427486e68f471e8c82046938d1a1a4c41187a520832134849468d8c621a3281cc7f5203940c67a58840a05710647c94ceb834e33aa7becf7d026d3c862668f20a04f115c23a501d8bfa212280dc8410fea384a80cc6e709d217027f5c5ad1fd5405602884d9217e0462807c5390a763caa7fdc6450d653fce0c68f709cab12fc2d34aef8b122bba604c4b10b4d19060be89d288c71a0472a44618b7a0fca17ac29507320e54191832518121904231846105ea013c0174ff182661b7c80a81ba9fc7158c4e945d18bfa0fac2e84fe1886a12e2577c4bf15dd0b4e023804305a519de33b86349fbf1b9c27185489fb7013c02885fa9d73199475c4fd78da63f5a7ecc79513813f5e18b8f4a9fab158c4e64fc18476206a3e6c7cd09713ec673c84a48bc3199430286cf0bc13d3e7a781ee9f5f181436786e88bab19742ea4fa9846a185a7d1c6690d093e6622e85810ab93df600a874a9ee3160c8574f5f805a0fec57d48498d762122709c6bb1c253d76048819a8fab283c1f586bb0ba60d242fe811b0fa9212636888489e9b039439547d58faa13c2745c5830fdf42bc3f38e8a8fdb1bcc3f687ef10461e9431883829e971aec8484eb788a63ada7a3c479087205ca7a2c03d00720802791c1ab19dd3c863688fd69e3f114c23a419d8056067278dc6c91fbd3c463698ff29e0b0d0c1a382710d9208ba780cdd91b3206bc6a94edf900e1eba76bcd5f0366337a6f0c4eb1bf9335e66b8d57036637a265bcde11b1606ac65b4de18352069c680446f88de37846aa81b319a911be2378d85035632d2769cd0f1a4a06cc6514ed1990e31a40d98c749d9b05bc8334ecb851e0c741d683969d9327a44f6860513c53af60d58cb29d7318143424eb7897e12aa714ce29035235b275ac29507293ace2ad855d0d62192c1cb4dab9c6e06946d542238d92088a58ccb190c022c82758c65120ed1e3e1ab878f10593a9e328860b0a923a5e83c868495df114c5774e958c6e19042384e7788860ffa733c66b0d09088e32e85d10446174a71cc0271e0138c669984eb1c7938be4f789c71c271b4429a86ea8833014420c802e81eb03d40584e0ba12a1ba26f9c4b108f137be17681bf0cfa3ce23efc7df0ab12c5e3028b169953013402581e68fab1f543734c8f831a160c41ec83d0c961572604c6b10716157a17ac2ed1e660bd2603cebf1d8e14ba601d0b10c4217423fbc6cf0cca18142f087f70dd12f4e37884cf1041088e1118e7695f71764858822c95df19f478d4a17852a0ee41cc4a138c161ae432887b1219a0bdc4278ffb057525161468fa2908b1ffc40785c3053a1a1241bc67b05da420c2fa4831852a3b02060c0c1094d2096782814b02ca0d1a40fc6570d7e170a400c41709491fee231802e8fcf137423085588fc3115c75647df8d5a19323e9c4c91d2d1e6e3d890cd05f60bf4427879b0f02011c02182d48fa31bec79b88468f930e8449a479ba19a213c3ff8549109a1fd43d8860b0d9a1eec373816322221e6c75347c5851e0aea3dfc78b20091eee30587b3a06e43323d8c6670ca24334305906e8f5f18047b447838df61e0c40940bf8cea15ec05a80bf0df91e5626b909a8f17009401481948f0b423c34246c58cb21b14305873720e63fd23a7c6510bfe1fec3a7477da03a43323bdc3a305020be47398f710ee31dec42247658ca61b0c36690cd0c16))) (q (q (ReplayFast.packedGroup 6 0x1c3e19283988e0f03cc23c4693a17e2102318c2951f59118621884608c5719747af45bf875e3f5a2d7c6f50f45154e32c8ff4841308242df450b8cd6142a281c047207d139e35c8f88891b0c24281421b8c022c6a04fc01309ce271c10d848d12da27ac1b1901b013d086e27380130da60c6c379848d1fc6271c4f584cd0a6a086c4ee86c90cba16bc2e985530bfa159c2c18849125a16c6862882c8aa719743648fa1215e1ac43ea83cd0aa516be18d822b1d2625022a9c6c90faa3b341a544e78f2a004c4e98563091b004c4f843a78c162772159c23b0efe1eba10dc6bb09ce086a11cc5851ca9086e2d590330c5105fe07e904c817b199c34140158dea16d433d8ea4802720ac866884b0e220acc00980bd002a158c329906912ba19840bf894905163f5c315417f9056004c05e80150ca64334425871120d20c6c36986b70ac62574445888905361e8402b8fe90aa606040bf891d0b5616bc2d8870b0e1e07ec4d7875d0ed608ac0f8821b1781005600a86bb136d005611c8327053626dc866884b0cce1b4c18d84cf17a61a4c45688a9074e18c42d785b10f563a1c0c0817f002908e64b586bd219a1b4c4b589b706c621343fa87370bfa1fb411c90cd109a1e4c18d86d306aa08d43fa8e13091a254c15589c4847321343fa879310961b4c18d805712d606040bf89b7115a22a41b18bd31c2616bc11c40bd802620ac866884b0e220acc369837b017a26dc35b865320d226b44ae87070ea625241458fd7135e1f263308a128ea724744288755109a1e4c427878106360dec162828700ae0eec0bd909f1f3226ac4cc8579026602d47e3835703720bdc73f4707a19a213433386d3121d004e41590cd1096199c15986d306360dec3a986bb017a1fb42b18bd3125622b4454893f0c6216bc2d881fb1d0e06040bf87070eb207c45e783c7076e004c5e34753936e1adc3e490c08aa70c6c379904b00ae213c42688230aa61d4a415c9b31056158c4f4482b85660dec05e89b28ea71bcc33a82870c691a3635e873684731b4c1aa83570dd608e40ab8f7c8c57284c4d746298d7242a22fbc6b9108914ee20085f68a070a2c15d440f818e0edc184867d1fc90ace1cd840f056626da245c62b0aa911461db82ec881f1b4c35b83f085670e6c35d84510da60c6c207848b075e413c5208b0f05060aca245c40f07361aec369831b209e1aec228868d14f1121e339856f0df9114636983f0881f1aec1cd86d306361a4c34684cd07e21e545828a750cce0ebc2398283147d0fc618d840f0df6211c86c42b38cce11ca155c6e10cf617d2146c07b00f20de20c5ca3f03e627ca068c2ab0566193205ec0d1017a062c0a490cd051a21343fa83f115fe432c53c428d8636420c866884d0fea274474989bb109217f44e48fd31271062e0c5828d161e42c453b428d851a0fc68588960851b433442587a1109a1fd43c9884f0f8e1e0433384f306361b4c35d8903120229e41b187370a760d5c7d786eb06aa17f43098b0d046a1b847fc83c30bea2b8c200867b14c60a1c281810509161d4c09b808d08a21d140db83f1090d062e4e88149219a213c407831b2106199c36986bb1d26194c44b8899139224e4364822b1fa641d451941499faa2c3a05ec0d106361bbc36986bb0f2a02f40c58667219a21340a4828d033e21620a4d0cd109a1fd433386d30d7642c44af81f31122160c0a4418b86361bbc36986bb03162a145828363099a384c417882d1042398c3148ef083170c6c36986bb216229cc2668fe70d2502f6068879506361bbc36986bb017a062c4f48667219a2134146c8910fea1aec2c185950b32288441584cd0a6a21241e3882318b61a04609418b86361b4c35d8e930316199c84190cd109a1fd4146890f8b06224618d86ef121d0a3648f8911203a248a0c5c31b1d2622447d0869b0d6241540c5889f12763a2c330821f051a43bc1a248918b06249a05ec79503e627140f9819f06361b4c35d8e931382224449b88950cce194c84190cd137a213c7e9880f017a28ce2fe87b30d0a0d7417b8f57208a41ea487cfa1215e132c0bd88230c623a1a246c96b1d921cda02bc67500ad122e33386d3219a1ecc427884d0bfa18143c087c70f262c341aa86e1121a08d457185f5078615ec33d840114c602d4246848b0c661a047e3490d8b0a3e7a409c62515990346068878f932a18962b1898a8b871b9c34185311811136626c8f0320ee00ba23bc2f91ff9061e32e8f0321be00ba068c0d1030d052648a90cb123d03467ee80d10f2a05243128a33161204cc2e18477150d170e3698363062e204a23bc90f121a397c35d8477163e182c32885c28c4b052431286d30d7624b44e3896d02660d8c18b878f1c5d189632981490d7622cc45b892d138e397c23b89dd0c16170e4248835105a1ffc3ec85c30c4a08342b3907d137f1a6c7d040d18f2a0524068885888ef0c7472f8191031e1974364847720f921664e281f31255034636990cd109e1ffc42687f52082034442e891f10b2248c70988491cbe0d8c2fe818f0322088c48a40d18da6433442787ff109a1fd435d90410ca6212c388880f0cce1bbc0f98891112a26f472f85b3031e0644874895f13ae0d8c7398faf0dd624dc4df84eb09c21f8433c8f110cf6266c06890e3169d43a644a88911f92088c36485330bfa) (ReplayFast.packedGroup 6 0x543f882850d9a16c419386b507be2114232827f0f06101454b8a1b1e260acc2fd4405850a0f7c35a83270b6200543f8884508ca09fc3c186cd0ade15cc50689ff1e260ace427884d100e1fd43d784d50a8909fe1ef82850ace1a7413f8a9711d2239c3858a890ad60ed41d48a9511223e748598185031200bc20a8405039a0b5a13fc84507be005415985b10cae0a142b386cd0b563c4c427884d100e1fd43d7827f157e1fac2b7856b156e225c55e427f8cea1bbc1da8f9d04fe18d42a789ac908b1fc44a442b38fe20a1400a869d153a004c56182b315da0b1c50f85790af62ba47368ada8567005454e801315860ea452d867511fa23ec14285670b621a7434a856f0ae615ac56d8a1f15d20ed44488f9d216606140c4827f0c8640ac0178af5082a0acc05782d68fe30f7c00a82850fe2004c54b870b0ae62bbc4ff47f187be0a147e48abf0ade15cc55b8aef14091fae54c8013131d0f7e1ef82848bf715cc2bd8ad88a8b2bac2b98a1c883719f4364869b0d2a21ac20d8ff90a8a17ec13786228f071e0c50d856b14311e0e2b9857915cd1c2e54b856f151d1a5e2b189768d1f004c55243519dfe1eba142c5b1002a0a14319835113d119de52b8a5f121a299a319c81921150d4631985b1002a1b34380828510323f6400a86cd0e0221343fa87db050a16c435a88190dde16ac1a84633802a1b3414285b10e0220647ea4351899a3c84709835112f918b65458fc914951526427884d0ffe1fd480c44d58b0a225a269c15f03ea3c9c1b6428980262602142c01505120a12232c62d0026292454d82870f350a260098972850b134c00a82890b620a1451c84d507362b0432b908b0cce182c42787ff101e152440f86830d0a0fac10684b105ee11942b2c66108e113562d886570d6a1352299c3a1130d134e14284d3130d13563c18a8889a7005414485b10d9a0e8476c883b1cc61c02144c015050a2b0c0098a9c850b0a2414285b1002a0a3c1d687c915ed0a2614280150b621b2451e865915ee21648458667109e203c34282f91f92296a142c0150b623f241d48533051e0a143e48a58850b16c400a86cd0a661c0442587111db20a142a5829b06f60c9c2b283a50f5a1fc2142c5b1002a1b34299870110961c4476c87eb109e201c765817b051e0a6c1d4865706f61bbc2d58327051226b41d28889111626643d482850ced0a2600a85b10cc2284c1448a9b0476418a144c0150b621a5c3308a131d562bca142c633050a0a242aa84d309aa1c2a299c9351f9200542d886570d9a1ad429986750dfa02244278845136518b6333867514b118367e485328be7004c4c3450d94123f244fc43f187420fc2285c9511e2625fa282c7030e0218b4347440b909e3fba202c69b0d2a161c2974015936a27244e7801507bf159c4df40c18bfe0302163c3a911810306333869b0d2a201c407850d0d06100425884a50a5e129c06083de802b27244e789ef13ce0b1c00a8795138500564f98ef910961c44205840713c21a6c3bf892910a21d5442787811cf605ec282893d002a254405a84050375141681489931f9211dc299440b8d361dfc49489f31df221343ed86d7099a1424202c13312fd0b1e4f789e713e616c434d8a3f164a1e5458386d71df2133442687db0efe39ec5178a3302f628bc77c884d0fb6133436b82c709d228a428242c7880a100477c88510eaa21343ed87d7109e203c3e387810ffe1ad42d885ab0dae1bbc26688231216242433386510d2a17042fe860d0be617e4205867b046a13c42828a6d0202054405a850b058e0b5251fc5ff1e6a213c403853f0f2a2c1a519c509145304cc558440b8dae17cc2fc867b046a29b420580b509fe06ea4f9c69b1cea26924e4c901136926f63338702921f0a040dbc2f9036d24062b189ec882f105c7c945b18b621b244ec48cf8db20fc22d8c6c90b6226ba44bc6b50d363e6a2d8c6c90b62225c2b189c90d36243a466c43f04ea188a461c67920d923061da90a4912f1b244ee489187520e4a2d8c6c913b5062e2d888970316027c55a86c911222aa240cc84f109a1ffc3fa882a8317225c2d886c90d3a26541d48f951f4a42cc0c58b1f14de2ad452186510cd61b4c17c881883171b34333818b13b6194440cc60b1031062e4de818b05f223345318a4f119e1e547458a5f03e624020c5ca41146e230c46087951d16062a4ded09912a70be449f490194522824328860b1f2a3e9448089f905f227ca44bc9ed0b6316c444b869b13de3e843ca8e7b0ace16642c18581138605ec49489a5099a3be442688510fb61d544bf8f1502663fc46c745b1912e1b2434d85b113ba243e7d087950b0626f449181f312f116c644b860b121e0d743ca86b50d363e842b385831206271c49689830b6238ba487c60b112e194c35a869b0f2a3e842b385990b3a160422b8e7b121e266c4e386731202022417b8eda921f182c329853510921b4461f882f07d61c4423884790df619841cd82eb07b5240e36690372115240636686671031225e2b189cf0d923f8c2b189c911231df441582690ff120663428ea7103213a43fa862890b32bdc57c860b15e1211e4c5809f12ed20ae36690408fdb199c2bc86d70df91f5621e84208f5702540c947a38dae20423bfc5831f411d4e36686fc856b0ad41754737888600fc02580ed0331)) (q (ReplayFast.packedGroup 6 0x16cc2dc806d00962344117830905dd09fe74b881e817302e42da85b9058a09442d98a0504762fdc1e383bf04fe2b3c56b88c30d7e08343a78ad084ff2fd45f886470d5e0e5c1c1827f16720a844a0427f97ea09ec5f986af0b6616e434c827f0ce20d1c1198a35053a2f82338d0d100d202c21c1c6af0c8e0e5c13d8bf30c720afc13f86af0c8e0e5c13d869912da3edc45b90d084ff0c9c87590f684372e5c1a98bf48173281410d828706360dec2da85b9058a094413d867104761b1c7b48c0117e62fdc4018809078e0f241dd87a10e2a2fc45e2819f07060b5407181050e2602343ac872f0e8a02e4872847b080e09fc5fd4a058b6a2792461cbe104f6191c35785b30c721a645fa82bb068a230a13dc21b078a09ec6234a038b6616d45348a6b0bfe29924fcc5870db927de4fc8c52911327dc5ec421b911216cc2da89e704362c8a500ca01086e10d462e4a01a05a318a4ffc42b0852318a4fccc5f0bba2ff24fbcbc50bba2f7a218c431086e31324f9cbe9223a2fe2409cc490b7a2faa30fc5b30b6a11247bf427b84f6204c30f88fa918727cc4618a8693e728ec1d183a114e1187e2d985b504f6111430f49bf966a2f2414f8bc28293052437448ff97ce30741978b7a8a2b16d42db8515084123f65f085bd17f123ee322863908e123a6250848e91872c7c1098a42912f16cc2da8896918319ac3328a68912f29fc2ff8a82912303a4042433386320e7c199427f8b6a16dc13f48898b6a2222445c44302792226444860b0bfe2c9a444c5b30b6a2c5c58e42af8b6616e41578271045d21ae5ef910b179121660878be2908b436c6004813889217d23f8c01520aa3dea3f5c9e513de18144f547e9888e3d023ecc3a310e1135e26b8fa08ea719cc3a942c7863a0b1a3ddc04d00a214ba3d7c31706c63d2a3cdc6a5180d1e0e18482bc8eff198483f471787fa136c00344dd9dfa1bd400a86b309ba42b4017470b81d60a3614683da8dff0c7444846db822a0652364c3a1050619d42d8468f8cb6424a345c3a321011a260648f871f9519de0d18d088cdf3c3c77f85108c5b10ec210460f8d161bea26ac6db09a9158637a8ffb0ac117ee2d5906087031c5c1c045f58b6a16cc30f45c19e4e07d22d8c6ff0b621a2c73745b19de21a2437f454f8ca61bea2a4c015055a092413683448a8f09d411743e1a00a0e4c1ca869d0d4a0c9431e864305322bec7c983e1005d151619182970731143667f8de5034e3622245ce630fd213442b5848b0f3d13563378ee688cb04ac4eb901288370eb4765831d1e363b347ab4405812200ba1f7c1e3012a079a159c015007a00ec1a4425d802a0c7482a9084825b00541a2812d0695001612e83010f0e1d9c38e80050429029e1f7860f0b8100560538015137109fe21f841e802b029c4f882b3014e005434d8fe30f2a271c13f884887bf115c238435187520e5a159c0a7002a16c430589ea850b1b447c8427f88ae20b43ec85590efe159c7908983026624b20a4cf852261030636682b2814f0f7c053827f050a03042b785730ad6158c1428567002a16c434d8695142a280c51080130a1a0b1478988c3109e3b7c51640c18292029c1428567002a16c434d8695018228945528a630af215ec7898aff15c6213c46188070f5e2c32060c149014e09fc1428567002a1b342d886b50d361a5432b80c106a2280431685790af6412c54f8a91109e213446187ff0fea2a8c300901886a316c40a480a704fe00541a889f71e26206451143518b62195c0a480a704fe0a142b380150d9a1ad434d86950af215ec1a88a5d14aa230c53086010a923c3a1a8c01504fe0a142bd85790b62159c3668f13109e213440387f50f5e20644e58ae1112e2bf20a4cfc9014e09fc1428567002a16c40608a070af215ec5628ab90836263c7878819159503060a48014814f030400a80a70293004c4bb40c181820522159c77d0c51062e2b189ba8293005414281490ade029c00985b1064e1ad45498aef149e19d4143879b155d052600a868f014f029c0a4818b159a3f24531418b8292029c142856f0ad6062c1598fc90ced0ace0538149050a15ac1598a5f15de3cfa159c2b30b62005430086cd0d6a1b9c4168e631e1d0ace33685b1002a180414285670d9a1a6c34a85310a4a10042ef880518c1062e142856f14a62bbc55d414984fe158c0a480a714a20edc13f818b159505267e480a709f503062b1827e814f09fc14280a7102615bc2b5856315762b1c5468675002a1b342d88ef1109e213440387f50f5e13544c740a784fe0a141da80a70ad6062c4e640a7814e0a142b3869d076a0ea41c98185216606247ce86431f4a07ec65482b3080a09fc00a86cd0b621ad478283db06ba1eec0a440a78d2a0a141d483b50d3a42cc7d28f9d072606140c4864303f6159c65482b3080a192c162869b1e0a0f941ed824906ba029c29481cd050a15bc13f8567002a1b342d886c90d6a158c0608f130f76213457283510fea1352060ceb71525029e1ae82850ade09fc2b380150d9a16c436486b50d2a14c405386eb0bea20d441685631cc63c4c5568a93146e2abc32c80c0880b1a6c34a90f9024e151c294435196422abc58c86190476388a159c27f002a16c44dd82b30ac62a8458183511e250ace142856f058a09fc34a8f930ac623fc7dc8ade84ff) (ReplayFast.packedGroup 6 0x3dc19683d1185d03de2c5811b0d5e1a64081834901ee0c145f48b430c8e18e460682bd053e24ba081c0a717ae03dc5a181230b16308c080815b006616cc2da85b902064384119834d18a20a6c5fc84c1008e1c644b2860312c5040e2c586af02361a641a380a717ae0ef461c40f7814e2f5c07b858b02361abc34c810306923a7c1a3412381be0f646064103814e2f5c4ae84eb0b423132053c58b1846056c08d80a701c6037406b8c0d16862d8413d8039056a012c19d885916ee313c5ce8383035205fa080c5b30b6a094c1338c5108921872053c58b1846056c0fa858b18462cac2d4875d0ebe1e240538be902060c9c08041038b16308c08d827b181a098c0ad80330b6616d42dc85b721c208cc1a6823118a20a6c5fc80830a9a0c0462482c9083e125c5b041018b16308c08d85a91656029c5f4827b181a098c3ae87990eb61cec0ad8033023a048c1b9836d000603f408181010da61aec38e8b9d104214e4172882f0dcd029e3ae87990eb60f4c39d815b0066097c19782d1023a0dcc1b68003001e040c08086d30d761c7410a82190e4219643fc80a68b170f1461c451580e607340a2443185ba44f2008d00f00210f9e198811c84a3312c2d985b901ce036c0708c0d16c22d0c10d852104a230bc5f4829b04a9048621186a10d5e1a9c2da8699189a10a44ef8120870713cc2da85b709fa140462687d518910d86023825b0e310d7e1ec8bd6860b0f1c61c42e5884610c4215827f8a2a312213dc6af0d320abc1a3903a84a3023c85a421b811e02b20e7c5b30b6a1862090c3e7189102e606b80e316b102de5c9810716e9021e0e68398800b260c04383cf0009005e2da85b904d60932002c0170242021c05c827b0c7e191c2da85b90b6e02dc1db827f183a0bc4605821b049a0b64063808317ce107c1e8803518762f44215815f01c6001414d84db039d02de323863f0242021c05b80170242021c05c827b05ca0d7c60e8c0b04362f9c77b803507a22f440af80e3060a3f241d78250860b16cc2da8a8314fe238c182435f810e048417283b306be0946323863f02423dcc043827b0d5e1a641d883490dba093c12889971e6208921afc087002e0ebc4b642e58c7e191c2da82d9077e0bb20e7c5b5076e09fc6058b4105b20a7c5f34017810e0efc00b817b039e09ec32386af183a0e641b18ad4802f191c31f81211ee609ec2da8017076e0bb41788bb705b2093c47f4017864e191c31f81211ee6021c13d80171d1a02dc128c24f176e0b941c1424f807616e42db8095021200ba00bc1cf064e191c31f81211ee6021c13d85b30b6a16e4128801700fe01cc03c824d04620bb45b688591e720e24127836084a318fc32380b7877e0bc200bc1cf064e191c31f81211ee6021c13d86ad0d5e094400b80b7029604641af88ff07120d865058ac902662e545c6832f16d50d7e350863f0c8e1abc35385b30b6a16e434c82d921c208c4176808307120f9c4c78a0b159204cc22842518b6a0514128803d05b23bf404a838284a323fc5b683890f55005e34883270c7e191c2d985b50b72005c01180cb00f60934118861b05da2db41c483b0816f048431f86470b6a093c16c80b705d9093e043827b11fe2db41c48e6d032d073e0908087039e0efc10d42258c8224b210dc63f0c8e0bb40468c46839f0dec043832707620a6c09080b904f618fc32385b50b7216dc1df83d1183a0bb46058bd106be0d8412682d901c6020c03f88ff17ce0c040928e8d025200d43c38bb7173203ec3a4854d034204dc61d84f30841048605c8954816f0efc043408d8b6a16e4137824c810f02e45028225185a1abc338827b1836086c3578699049e2e5c04682b3068e1b74083819f038a075c77e8bcd16ba021c0af80d71e9e02da046c08d049e2e5c13d8c1b148e29c41db86dd13fa2de40ad83c7180a048407180d901be2f345ae8b3f02ce404434881cf021e2ed42c586c6824309ec60d808d049e2e5c1e38c0504c62a1c2d98a7f0cae1afc53881210f0e1f44180412184f6306c52383c7180a098c1db86dd16f2056c47188e10b661e6439e82510e3a0dcc61b8423013e17d4090807f01f6073a128c8e114fe180c38e424f811a09ec60d86af0b6616d42dc8699008a0d4c0aa8bf5049a0944172824f05b2094c1378b5d180a0d1461b80d911c229fc182c8970c063d6a046c27b183616d42dc832706be0d843988bf5049a0944172824f05b201fc1378b5d180a2ddc61b874f172e02340928bb4811b16cc04681ad060a17fc1db8a2a8e9f041c0e7473184f6306c1b18361064e16cc2dc8353172e1cc40e7807f02ca08c45f24731864e09ec60d85b30b6a16e42db8107021e2f945da90e1046230dc04185dd1862107c21081430b1628c4588817d15a9073e0a2819f039e07140eb8bb5179a2d7406b87159e9e443a10dc04d009e086a112c22501721abc4aa8f950e2708bc4b646c782fa29ea117c9f1073e265a112c0b904f61abc34c8345045e1abc11289970ce33e544aa4451971e2ea42ee8b9e84ff18fc3238450844b08944f883a1128108962da869904f61abc1a282d9041a0d1c31f86ad0c8e089413f8731072e255417683b70dba0e0c4cb892d02fa39ec4e94383975e2e241a98bb284ff16cc2da82f7061229945378a6b1406195c460827e845f16d416c863f0c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x5740708b35011e00bc0838b8b07aa2f2c37283531556169c474888882bb05dc5e18103178a080c07680e911162f745ef8bdb086a098401a804b007e16e42db815d166a023c01780fb020e2e2c0ab850306a62f441e28bca82bb028400f40e997be2f6c21a8b6f01d22cd407081cf03b2056c0ae8bcb0e6e2f720ecc1771786040c5e2804717be098401a87191e9207648b88baa83b303b42188bd0839f03a40bb86470c7221ac4df82bd127503a65b780e902ba08ca074c04b0b6e16e401f808f005e03ec5b78bdb17be05dc5e185b3049e039c5e48103178a080c07482c503b2047439c876d0b96073a0ecc3d518ad03a602585b70b7200fc047802f01d21ab435784ad0192076408c913d17a1076631f86450b6a07640a18fb0849f2f7c0bb8bc304c200d45ed8435049e3ca43f2871d0f9e222c5b784350b6616d45ee84eb097a1d0c2a1424f8b6601240e7423391162f7210acbcb17be1b9410a417782ee2f2c5ef80a70c8a16cc31c85b911162f7437282150a4211d210ac86b13cd05de0538273067205dc0f6cbdd16de2f7c27590d682ef012c01f86450c72110c0bb889108e904860908003027a11042da847b091e16dc2d9917b13aa317c2408c5882472214453801310f904860908122839f12bc5ec41238006029c05780030246191431f80af0952000c0e781ed000611142fa41ed815e18fc323827904de303c5fd82ef0592251a0e7c0af0c7e19142d985b5024612a462c89a1039e267a091c63f0c8a16d424784ab0b0a39e2090c0030242048c05383c9187904e62d985b51e2d048e0538bda82431004001812102461914258863908ea000c32284010c7e02bc25884a9027216d44d085b3133e16dc8bd8bbf039f18044d241398c8a100431f80af09521a843568101027214ac4cd859d021904e644580028247191431f80af096212a45d58123110e43444458b6f17ba13ac4cc41238962007a090c6ad0c8a05ec2af84010c7e02bc25884a9084e036c32386af09721f2c39782c302420e6c1cb898502fa2672090c12107a20efc5e84121979a0f24616410d974e043427c84fd173d043662a850117490406026810f011503fe2d985b722f5029e220813c803f191431c84748023167c47d40038c721914238859f189a1ab40018b7d21f22e7447d801f0c8a0044084855f17761a840538bd70b36313c294810c803f13cc27f801e814f16d439580e3181a171c05340118d5a000c5be90f911f62e746268645024e02044ef8009189213fc0088bbb0abe26ec2a88599189d0046626800316fa43e45ce88fb024e02044ef8009189213fc0b78c2302023b745eb80ff0242055c022808d16c226ac44780d7002103fe0018b7d0342069c5dd808d16c103de0838efc814f275462840a3864e3a32046c04b049d007e62480098b6a16dc31640038012000a007c6450c72169423840098b16308c08d826304be303413d8be88007007c625858b1846056c0018b9d01fa003c5a1808d023a1cfc0048769024502362c58c230b6616e4193832f065a2fa461782b70465003e0018b9d01fa011400f8c4b0b16308c0ad85b30b720384004811d064e0cbc5f490e1046643c414d883e801303f40228c4b0b16308c0ad80330b6a16dc39c873f0e8a3ca421190f1084e312421084f302720d4c0468bf88007007c625858b1846056c019804d014e03dc39f81cf00062d84021871907a600245f4832f0bda04745dd80fb001e08540458b43053e0c14606408b8b7216dc01c84048013007c62581cf0066029c2c58c2302b6000c5b080430e323d2407b873f009a046c31f86470b6616e42db803d04f630340458327023a03ec00480ff005e2eec0488b4301460a6c2a3848318a22fe417786810592253a045c58b023609ec60680431846056c01985b30b720d34870823317f2314414d83028007007c62581cf01ee1cfc053804d0b16308c0ad80330b6616e40f68c0d00062fa401e8859177603fc08e8327065a0d348708233185e2fe4628829b056e0d845a18f490115000e07b873f03da303400f8c4b039e029c026858b1846056c019832f0bda04745dd8003001e216438c803907a62d0c14f821483db01342c58c2302b6046c13d8be9065e17b408e8bbb01f6145442c41cf81ce03941af8c0c81ef007c625876901ee048e07380db04a230345b08bf9020709ac16d8f0881ef00cc00f8c4b014e162c611815b1e52011c5fc858b184616cc07b834d17d20cbc43940f782361abc2da869905b20d22053c4230866109c13f8c4c803f162c00f811b0d5e1a641a38c39014e0ef45eb40a7814e2eec07f858b1846007c193811b0d5e1a641a4815b023a1cec3ad827b181a038c0fa401f814e2eec07f858b184604040ad80330b6e007c08e873f0e761d6c07b8bd70206303407181ed033e06940d081a3189e2e745b084990a7a03bc0658c49004601240a28ec71e52433c4ff41038b16046c13d80a7177603fc611815b003e04743a0879d0e7e1da408085b506e6073c00b8c5113e6182c54040f7879230e2045c08b01be028a00fc0a71776162c611810102b6046c01986a10d5a1abc35385b30b6a16e42db8699065e0cb45f48c2f007a09ec11890e1003e08cc1a682b7181a020c628829b17f22d0c06f804721fa1ca438e854d05ca31248738f78814f162c61180a717ae) (q (ReplayFast.packedGroup 6 0x1abc34c801700462d0416e81d706d23e045a5827b068a2ddc0d28914802f02e45a04005815a039406980050392086c025808f020630cc5fe805300b2005c05c8c3c80b316e42d9852117da43445c0825505360baa00bc0e5000a02b400185b90b6614845f680170b7a317c0e4804b0072023c77e80d30d5a1abc08c8c3d04f2023c01c86a10d5a16d42db82dd0192070c0ee90bd1d4605c4294405381ca00142dc80ad0b6614845f681c902062ff4101804b0072023c77e80fb0436016c02e80d30ec61da439f8053174639ac1a98c3d0782309a029cc330072014a00bc0e5000a005c61e405381ee0f9c5c04017815a0f0400280e5015a07240818bfd043630cc2dc85b30a422fb402d805d0d5e16d434c8c27068a0cac53e911d07a61e5c1b6823b187a0b745224005815a005c06b800500b2014c5b18003015a02dc5b485b90b6614845aa85bd16ae17741ea8b6716d216cc2da8b5b0dca2c5202cc0d7000a014c5b18003015a02dc5b485b90b6614845aa85bd0072034c2da844700b22d4400b8b570bba241c0cc8b5b06a62a9a02cc4470006035c002805316c60f7405680b716d216e42d9852116aa16f401c80d3009a05ac0cc808516b609ac5ab85dd00b21ee423040598406017c02e87730ed61fcc120911d06c61852029c0050016124c31f8eb6800b001401bc497001500160568005056a000c02590d10d5a0cec080817b0072023c77e80fb020602dc2dc85b30a42035c02d86a10b6a14bc01b847b00a601645b58b8516e22dcc5bf85bd0bba1404580405980b6017c00184ef023e1ce439f87bd0f6e0fdc00183eb102617ac47e405397522fbc0538b87186e31640d48501066205fa01bc0ad011e034c066830905d500160258039011e3bf40568103016e16e42d9852100a6034c3578059097e033416282dd105203a40058037000a2f9a01bc0fb0006191435685b517122e345c78b9f08a2080c1ee85cb131e157c01b876e801716d42db81c6800b000c07485bd011e12fc0568f33009600e477e81030d421ab435785b30b6a1a6407b841102861584004800500162e145b980ff16fd002e0478f330d42001435786990d5a158400185bd033e012c01c8efd01f6040c2d985b500160cc410d8c3517ea30c407fcadd0bba2c2a005c05b00ba16cc08e87390e7e1d443b4911d04322ebc5ff800b15ba060a074c0ad011e034c25f80cd05ba02dc62340b983ae0b740644037800600dc2d985b5040616f43848181161502de224813880b301640cf81a103521a4424c8bbc80b302b4047804b00723bf407d810300b6017c069800300b2033423d8499092e02e45ff8bfb07ba140405b813681731ab4357812f023203ec056805b01a602e48728135021a0d4c0fc82771856140461240b98e8a1d640f84059815a023c02580391dfa1ab4357812f02320b7402c80fb015a040c025805b21ca04d4279800917ee0d4c61d8c1d0b9a09dc0b787e91881016605682dd058a012c08185b90b66148402e874d0ee601645fb85b90b66148401c805d01a60d4c5f38c1d040609dc30f816f047e0214623843b0bba30ea02cc77317ce01645fb40b78e961f0420440ad81c603946088003015a13a42cf8c14815b038c0f780b901ca304405680b7033e06a43488499182d02de056804b0072023c77e80fb123a02dc60b81dd181502de0f887590e8a439427985010012303a056c04b0072023c77e80b7172604042088bb1182e0694056914b0e761d6c0f840ad809600e40478efd016e13bc00140a7977e2da419d8c64814710ac794401f86a6134a001c0031116007a045c0ed0861007e00180a7003e028c00186af0b6616e434c846b0116039407181c918ba30440478521015a2fb461980ff01d22e041a584eb06622572074c46b0206191435685b30b6a02342af84af13ee072a045c0a3000611ac2d985b501d22804083813d095e01bc4ea8c6318be31645c384eb1362022c0908407020212e45df87cf0e7a452a045c4eb083a448c07d808b177d07664da81cf9202273a0e5c9e302ef26c42b189ca822726bc7a189da820f044c83380e9175a072c19c80e913aa041a07bc04d01ed041e001846b1402028c01f85b90b6e318c0bb8161009a041c0e7802f011e2da20e5c00308d603a450080a3007e16cc2da85b90b6e076410a89d5009a041c5df802f011e2da40e581cf058a148460c824b108908565d689d502ef028c00185b5175205dc39584f31cf1044e089800283df038c06e8b3a83b305840af8c28839f010c05180030b6a068c0e581ef058a1d643af872f205e11ec24781cf1e5200d45f682c317d5073e1298f091ec9072e0d18714839303945b241c38c7e191425680c903ba12920bbcbbf18be2ea47a6812198c6443462c40a38006028c0bb81208317098c3964177911618fc32285b302ee16942ce818b095e12920c5c6450c721a4423a417787a21a8435685b50392070c0e585291cf2001408686af0c8e0e444e1897500262622090c0a302420f245af415d83162712074c0ff0005028e09080030b6616dc5a9917b014e2f7c0bb8bc304c200d4025803f0b6a16e45ed843501d2222c5ee815d179221ac10a80e7039e1d9c19f8b8b020e3bf404789bf21762f14051857c839f039c3e784bc82bb03a44458bdd17b62f7c025803f0b6a16e42db8103178a) (ReplayFast.packedGroup 6 0x3f8c4f8414981360522119c6a900bd086e37b863084331b0c199411d82a20472090c0ef024101d618e8074842b00547db4203802a08f20fcc015068907be00a834a83bb00541a341db8aee3fc20ebc01509cd075635e87228393075484841c7802a209209ec13d1d51070e35c8eb083331bd43ef41838d9a1eca08ec0fd023906061d1896c82ff1c443d0831920d2189c1be417182c2057c375416f9f4242bc22b8795093a3cec21d843d1d5e11e42d386610165059625f8f2d094e0fb440e414980320a5c13e4147821e244c7c34139802a0d2209bc03101aa1c32090c4970195047e03e8724820f031c33e83b91f15017e0b8805e814f0c247f281bf040a0b3203bc65505020be4152402b804e00ac0cd4075802a0eb41a2407382a6057c65a407180321a9435887bb1fbe00ba032c29505d900fe1e28fec807b33546e582c91b9d00ee00c804d1ec100e60998d7107aa35fa00cc8b31156019444e803b007200647b382f9007e239200cc0390076019400c8137119100e600c8869007621e4032889d0cce00e401e803f08ce0bdc1cd82011176004c45f40658d6a1b0435f80a711ed00fe44e86530cce00e401f8f13109e203c6f98686807704e400c810710c200ec46283a300e500ee44e8139020e218432986670076239c46a86d9023d00ee44e813910c20be403b8071003201d4189803b007e04840328d30824304e4083812110c101de083839b00e7006403988cb11aa1b0c0a34073803201cc038807500ee1b0486e8147913a153c41d8e631e2621e209cc039007a0a3c1d582c0826f03dc4634135874216c208fc6c32125041e01d803d002a0ea473e40f78db20fc2053c03d007e19742ec40878cce1a1200cc8b31156228c35b80a70032021c473801311e63f2446a8e730746084c1b183170d25021e00c88ab014e22cc451808701ee2394814884310821ffc3fa882b11e103de0438019014e22ac4518fc911a639cc42187ff0aa6182c4784087814e22ac039807100ea01dc04387d91f92228c45980131101021e45988a30026021c7e48880810f22ac45188b30d9a00642d586ef1db2210407b810710861ffc77d80a7010e237a083c8a306ba006445588b30dde1b3405385ab010e1adc18a82b32182237a07bc8a3003222ac4598ed910821fd437786cd014e16ac04385bb0d6e17243758e1301ee208c18a810705661b2c46e88d70b5e158c46c410780e601d41bc8015079a415207bc03b007e13942718d37079a34ea043ce7307460d8c18b90308033029c45988ab11461adc36686ef00e600fc03a810710821fd408f8379003223dc47688db06c60e8c04386ea8033047c083883b1d12029c45988a30032004c3a388d2803300f401f80190ba9021e3c68363062e3d2c19a84ed1841006608f810710821fd445988ab11461adc36685fd0dce006429a88e70d1a235200cc10710821fd445588a30d6e22cc36685fd0dce14c4374883b1cc6210c40780f7014e196c0398019026a0d8c47288ef11d60a541d9867b0dc223c43338685211620dc17b85670b2e0bc475f8527010e3aea09ac107114622cc08f883b1cc6433446f411f914600f401f8fc9026e23dc476809f11e9041e45580a70cb6228c35b803d007e04d207bc8ab014e196c45988a30d6e1b34377803b007a16b4083884f109a212c40387f50e2239cc37d839b0742047c07b85110dd21b9c1ae834311a623541a7908e826b39cc37d83a1023e04d409bc65d141d04d645588a30d6e029c32d86fb024301cc038807500ee1f6208fc8db1f9223d2083cf0f116503de2d6803d007e17f430285d7002a23c447c88df07461eba053c8a31166029c45e80f711e6004c47340a7814e03dc43040a7914622cc08f839b014e041a08fc039007a048408f88ba824322cc45588a30d6e1b343778039007a004c45c828b014e0c2447883af057a153c469865f1086210418c88ed0ffe3bea083c1071175047e14586610f0504661788ed5037d041e00988b8820b0e8c04441038d6e0cc41978148820316ac7a940ff89a21f747de40fb8542381207bc3ab014d03a60d881ad1ac102e667081af195d02de6cf90091ab102b606382d708fd029e1848f44811f019c24087cc811b06141928a1680bf405c00a8ec280bb0a244f64053932e264c029898680b7182c33386570d9a2044427808912061ffc85340598ac61e544c5405380a61a6c4ca85631f42262a029c053131226542b1898b0b0624640f9896e80a715fc3c7400f80060fac00740178c72191400183eb08e1001602f800301ba035c0568005168e2cb405b8103169a2ce401b8b4507ba177400b8b3100a62ccc08281a100b210344fa90e480b300dc5a2850109fe2d2c2c98b4880a7000c01b8b4507ba023419d8b2f169606a428081db0a1d005e06e8005015a2d1c05b8b4d01ae2cb40818b39006e2d142ee80530096216400b4053800616cc2da803d00a6241200bc00501ba02b406b8b2d02062ce45a380b7169a00dc5a285dd0096000c35086ad0b6616d45998017007605945a082dd03ae051c1b4852516961fa40d28271144e014e2de8b36802f03740028b33015a035c5968b4701a6014c1578017000a037405680d7165a2d1c0118b41000602dc5a68b370b7a2cbc35785b30d320b740eb83691f022d2c59e8349034a0cbc4fd40539666))) (q (q (ReplayFast.packedGroup 6 0x116e4f3899108b625f22e4c6cd1071171e14489f08b8333241648da8888f26e44cb809f13050e066a38cc7034e366a141c65b05060e02221c443088d16f637786d51f1a3cd2012c025212d147e0d88cd887a726a44d28985002625c2074c0e919b6356c0d68da081d303a466581a71a9903a60d181a1197502e607480b907a606a428f45b988a63dd22dbc5f90cfd129e2db8bd488ab043c805408f884e023a199ccb719ad03a60bd80e885a31954199423382b2129a0e6c45520e5051e0e6814681c31a8c119402980520b42047c0e1011d016e35e805a8b6f31140d28bb88b5f33ac6b645a99c7e3c8c6e945a1927a24cc00989308b373e647ba855c8b2f10d430a4569916221dc009887e8247048c45b43e78ad20f9c4ce8575137515a64e389d30ad226a2283cef31dea021a231ce5108c638fa26dc77f09b504de09b8ddc88bf194c04443f78dae1bf422f8506866b0fdc19a4593a0ca1a1a049ce8101260e5219ac453103a0cd423c458f98f631d40d78c868a7f03bc7c344ed88963a72271c999134e158c4ce41d383a63d8a071c4ed09c5035607180d489db13b475e8d7a8a2b14547804447888e11e2257c4af0a7d163667e81a71b0d15f607080e701b631aa272c323005d05760ae89aa860f114c18344af8afa34bc1958d2881c7038c25742bf8cc20afa06cc4e501b1162e2c584c18b1a068c260458d999a068465e424d849a16340d181a11965163666981ad1aa5162e6ae8cdd035a368a22cc7e71c7105d623c802708b205d22c1ce371ba206a46b7455f8abe37aa239d0b3030a11ca15cc2b903b915f629f8331065a37fa024c0450091140e13285030e39145628a81a9034236ca2bbc9ed13260e7c4b44561815202ac02a455f9ba21a046f345518c763efa273c63720f1054627381508a9b198423a4547a2ba079a2a1c6510d724274314453f9c0238941978d30897b194c4a680df8d86153a06bc0d701bd012602484bc82a3054468781551a3d1486290815302be35b43408d8681af038c06b40df81ae039c06f8c84833b009c0ce453d9c8e06a46bb452f9c96363c1a98e1e8a43054c0af8d8089fb011427e451f835632b228ec0e5086a3d62281c0450a05139607184e48a1f143c69140d981b2139228acd45034a35ea288c1a1035236fa273c15909cd036607380d88a1f34743408d26826f373c3408de2817704dc39780ba8a0701240238d6889fb011c0218cb0891f37546d781a11aed056e133848e82a3056c0ac81511aa9118612c8dc8816f02dc23044f784e209dc1a140d781ae03740728c9281af32040708dd481ab035c66980d5190113b60d381a919e9139e0af81531a21139628f851d19e1126624c8ca689c7334c6a981b31bb1035e06e80d718d513761a9871a89b3344468f81a71949036606c8cdc89a7109c72d44c1834e353a25ec043197512be06c80df18d112ae0d581a71a2d12a60d38c78894f054c0b08d148933069c6894493834e3652051c0490145123e21b90fe84cb123c249826504ae3862249c48f1c22096c715448f84b2099c1318e1689070cb41988e0680bb01744ca447f84d60922239cfcb005d08fe192823e80330e4c1ca80190d4a190c7ed40199e3a3a0400c4467a1660ed43df44619a96367c0d38cc8816f02dc0d181a1197103a605c80e90342069466040b988c203a405c44619986350c0d98da688b7004c4f541db863a265418e896f132e1b643768885063e0c843588315130e1b042b1898b05823e843ca8e7b0b0224640a68567131205ec4c287010266133442688510fb6208c3aa81db0b322e82228c563130d07de0a081f68893186421f848f180511167f189b886fb0e84141865b0c1e0df221ec27d1d5910c614585b30cbe193209ac283026910863338418883b196c364441985060e8423944119fa23c4a206c1092015026e04a809b05e103a60d180e8881301fc850424d998a36640d38d448417082c12641f783ee05e2202c3ef03350ffe6388c97065e322a1fbc4530cf212a207dcc9b01f60a741518c9481f703ec64543f1816a1c121f6d1370ae615ec4ce43e78ad615bc4cd43e384ce057c2e0837287c301f4041831286ab1b641aa43d39aa2069c66842e385c63ddc32643c18d860e7c46743839c1239241978d3886db163c16e43698da220143fa8feb0bbe13dc3734185864a06141c94361887e18821afc3630da61baa1a6c3e307fd0d2e0fc831f04910d2607e90f282ff0e7c0bf424b8752092a1a3c27103f10d1614a83b305e10cfe2578164867710cc19cc1630e35046e08d835d03b90cd673c84a886670be473343058cba1bdc3268ead053218ac01740358caa00d2181c091032509be137853e860303cc18942f58cc21bd422b901f058100d6018803521a5006600c83e085df006426e42ed80321fba172c01909b1061e00c818685bb006485542db80321fea16bc0190b190b4600c9014859b006417a42c380321062111c01904450b0600c8e8a857b00643e942b980320ae2148c01905210ade00c8732856b006483842b380323ba2157c0191e5d0a5e00c8e5e84ff006422d427d80323c0a017c019005d021600c808484f71bdc37a819684f3095c1318ce684df3bfc77c42558d5a1a8c354869b21290946076870a849f19642fb41d58cb20752125c31d0fe108fe358879a847b) (ReplayFast.packedGroup 6 0x12046834069916e227c034817b00d601b4442818d113207ec65485870b122254385888680db01ac034817b116e227c333804b10fa0f0420c805710ea219443683af014d01ae034817b0e3a22da034c8b7113e199c329806b00d201b4037887d0db2048c1da864d1d1e07a443888650ace1b0c345471d876a0edc44284fb00ae21f238dc8990ac62232074c0510096013407444e5822a13940c947198d9a428c8664405880a078a251cfd309463d5c1ba8e68881715ec33980b508151c560d78d888b9b17346f843458cfa0d12359c26304ce1a122a8cdd319de068c6d645179b1606846f4434b81721b7435941c58696145c7dd416782ce0714273c6dd028a0c8619081dc893f127c24e43ed87da44dc4e98571135110c610084e70aa210c2051c267014506f608781bd1f651c362d0894083fb07fc0fe80848db704cc31d434b8c3a3b1a135c26b0695196e6e58ce7034e359a04dcf1d1f2a0c241d9809b0db50a9632d870d0ee20a92244c04d1edd102e24487c70815191635b85138d9a411a212c4250a2513ee27d8950863f0c7c322434b855a0d2a386c65b0df51c2e22780368da317dc4e386d113dd180673987fd0aa50416333810489f313e430046e98dd21c2c38681a509d6337a386c4eb1a191c2e2758cce8dd31ba40d181ab09d63702374cde1036213ac6d246b38d66349465181b11a311ace3598cab0346346a359c1ab034a3282356c225132d09b61368dee8d431e4c31d4645843e07e2320d0b903b918ee3698ffe8c730d8c4b944fb929213ec04f8942892b270c4ba89ab013e2622134c26910290ba606782e905c5034624a80d08c4f03bc79c400380061902165c00305951886001905c887b000c21e42e380060b8a17ac00305e90c1600183048437000c10d40d180060342070c00301c1017e001805e842f000c10b412d800604b2014c0030051187e00187e08407000c10144918006124216fc00305bd187600190588c33000c82b45f38006417a04cc003013117b60018eac8a33000c28c45b580061aca1eec9b907ba26d22d9c0e50b59155649285731395136e36686d912fd10be26d842f1259147e1d482148a2333dc6748353197110be217891f0ad6248227cc5ed12660e7c4974473a16611ca274c61d1da5136e21789c70ada274a217c5730af226ea1eec5f312e50bbe1778ed7035606a465f42ef9b2e37f2121c095208507b631d81a503523522007c61f001e144431c41c7838e07b428f8d9e83db06940d58cc8838f189c6fa41359de23c3c36c897a821b199c33989a281ff12fc26d40378ad6155200bc17b0c59004686181c6801f0694310400b8dbe03fa004c31d05dd001632d81348007003c0088017000612fc0054003802e166400186a10d5a1494322855921f204340ae40038b6a16cc30c80030dd207b427490d718c62e1c00b859918ca001462c83dd09f2090a002c003085e0014004803709e62da40d587348e130f241c8433984c60ce2274c4e90005004600183eb002113a627484ef17051c164fc90b88dd3441488446cb87a20772230c26308c11b2600e86c88a57065c8298ec08897112c29546c980d6049a27fce4109fe35da320c0150c810e060af815502c6357a0d6c3810d9233540d68d548d93068c0d08cb48d8f02742ab81948b1b16346f144939bb60d4c6e643799a16124c6fb40838102020c1bc46b98d3a432410446039bca36240d08db689a710d421984d28877055c301843b1bbd1ad62da86f508ba4032181c109060511ce2398189005d1abe36690890dd51a561fc8e948c7f39246c483531c3517a61df863e883f149c29486e1083d082e50b8295037e0c4410544db88f23a5426d8eb68ac31a5434d85288a1f11e413e8560826f157c09b832d0a1d047e2f4811e8d4f37e43728dfa82af05840ab46938d263fb2241c4831a560cac69a469384121f12336c26d1da9178e2f3867e8b5b10cc38f454188661502095c9d70256137c73d435f8d7a0d7a16ec3b505b9155626885548a0308ec33685ad062e1b5c34988210bc61e44280835a8d33011c09f4107876a3bbc08383cf061639947b6403b84e600ea349c675062e3f3c84d43118cf60bc2146c31105190aa632a82f905020aa22a1c60b0a8516f62d685bc8cef1adc37345df8d9e199430285e10bbe08d420080ac8ce31b34825465f85ee3ae2170c0db05c240ba2a9c60b0aa50b760c681e905b919661da8fa48caf1b0c4a5464d876a1bfa323c6df0636208a320c6a520b9091612290488a8f151c0f240bb808602ea31fc399076118ee6ce81af1aad187e30f8df48c7318846cf46319d6a1a220cec215033a0ae2218c43105164352316cd091b7e06b46c944698242009c23446299c6e34041648e1c83170cb40c546278cee36fa30fc61f0a2314446a54621835e356230fc1a11b2518762558caa8c37024415f44a9990e12a463746159a12364c0d38df483af182c0eb460f82e60cd2290c5211eb1055e0ab81631aa9180e0af81531b0518064ca896b073a24fa2fbc6d70db225d22fac6530caa24fa0c0c9f103022502220c42b1cad056e0b1815a887705546af43e9888210ec1f445ed87420e8c4ac45eb932a171c4f645dd884e1c6a2ecc6cd20d61ba22aac6671d0a15522eac18d052d173668281a71b1d172e69e8e4d065e3832223c44713dd)) (q (ReplayFast.packedGroup 6 0x13a2012d0b30049062e09684fb13060db44d441739b1a340c0d38dec823b31b463b81a7190503fe4c983a113d903f616884fa818317f43468982814725ac05189610ac62572051c0a31cea1a6c4b3896901462574736895f0a6a16044b586b712da1b34333865301fa252c16e827d01821c6427c89630bfa088207ec0a31cda117437a8581097e03fc0b28439000e18640b940a392d625b44ad867310de259c329879512be1b5c2ba8ef9109a1f5c3ed87f512d21adc044895d0256206426688490a6a3c841428e1312c63cf432e83df09e2047407e873f0e82028c3d684b50082062c17f801307490f7e1f584ef07be167c2cc8d4088072c3c7ea89ac8597388471f82c91a1109ee379864680b309ec16540199f9a0062004c3ad001100b6016805882df10a40b740998c920262001c6ab00050f06229860e80171bc4005420b8772082a13fc3ab0d2501a6034827e80e301ac0384029804600a21d3c6f70c410e4e4b78957073e26021c1c3a713dd0e060de8380816734d469683531a25024e059809287030e4c1928fb286fb120c1c1436d816a1442190c6dd06423eca1afce4f0e2a36da171c49b05c60264248416d8d3e1aa4294412981d605b437f812900460c9480180c886931244256433f901a1dd2182c4991a410bd617a8305035206ac63b861919710c1630a861919390bd66fa8d59190606cc30c8cd885db18b4172c2e5036206bc65c42e5999206cc6a542db9f5642cc192829685af36241e38d6e858317f47d44161934e13544f141539e5605840a98f24833306644e942bd87ce2bbc21742b9830a0ae211ecf19001108ae32881d6839f162407f41999372152c11e409b8756026a074c453043502a6268856b0b79017e05480e880b319e420b404d809a01643ca823c80b31e540e781990d9a013435d80590dee14c44e6822b0dd61b9c1ae860513961b8402f851f12c20d7c4bb422b8efa27320e7c199009a1aec29881cf13d208ac2c28f9f13c6181438c422b809a066436686bb00b21bdc29889a7090e21343fa86eb0dce0d7430289e30dc2017c28f896b06be26020e7c563009906660cc804c836b158c42389ce80b3013402c81998f2a073a02cc059132a013404f898080b3013402c804d013e158c3ca8976809b26e44da86cd0a6226dc35b81b5126a08ac37386eb06ba26cc33386450c0a0664002839b0a6626c44ae81db0dee1b84026422b905e20b43d087111cc639cc1be867112ba18344c341b5936a26dc29889b30d6e199c06087190d5e26bc2fe8fd30c7225720ccc6bd0d9a1a3a0b7c433086e396204cc6430c7a03bc04c412d925624b4493812d1076398c8668928814f0ecc7e48309014e1864218412d924e0af44968653123a1b0437d85631242135c7d090af123e132c35886a302de249409689230bfe09bc48d8149867e03fa096c4d7123e1f9c22b86f507362474360892d0dde1974096891902923e540cc84fb122e06d4280891482df24b448e85631242135c48f90af1f421a8c358869b0fce1bd416089230cba04b448c81490d6a245c0b785ef1e16213481c8928825b0e6c1cf83a1122a2444115812c8583247449689170bde206449442bd8ace24b449382bd05ae247c3d1884d0fea1f6c3eb884f101e194c32e82c1123a1b0437d8929099a160448d8457125a199c2b3885710b614d47908e13050a21240aa8267085617f42ca82db05ca12c425a84711e520fac39f834909e10b962cc859d0d4d0b6e88b851d0d0d0b5e2bf82c19242158c48e41b58c8624b448c81db1e320e5c48b818f082217f40da42bd9246249c2b38929125a18cc48e4017802e13920fec01703f9092e00b824a8573005c23942b7802e143a0cec01703390ad600b85d48567005c15c42af802e0db214bc01708790a4600b82f484ff005c1824149802e0522004c017001109f600b82ec84bb005c12e424d802e0b920c3c017030d088e00b82da83d3005c16b41b9802e0b020dac017044506b600b82bc8327005c1484123802e0ada074c0170569021600b8e6080e7005c159406f802e0aba036c017052d01ae00b827e80d3005c13e402f802e00ba028c0170109013e2498d58809b017c0ee404b83523362020c6670b250076304860713cd006e32e9026802f22bc43e8017003621b41d981228037006c00b806b00d22174027804b009a0b141dd801d112a04cc6608d6b07920f1c16480e2803b22dc36c801b113e199c0358703109a1fd424488a70a621adc1af86eb0d9221d41ae851e8037006c44a857f0e35006e00d88870b021c6a00dc06910ba005c00d887d02660ecc27d801d116e227c333806b0e0621443aa885500a2013c020804b009a02d465881b9197608dc1e2859900e6130407284031eb1007645b889f0cce01ac38188510eaa01a442e817b1ed616042bf88871dc2225200dc8b7113e199c03580170e06212c442817f003a01a400d819310ba2154020804b009a01b407483c7078a16542cc824d01b206b4453858b04c60e0400985dc80db0f2400bc01700d701a442e88b70ae615e42bd8899112a39b4443401780d22174025804d00d61854025806910ba01340358017116e227c33381eb10fa06d444a85a3091101ae2ce806910ba012c02680b71ed622dc44f85810b2a16642bf8887114e173444a908b109a1f6c44682850a6a) (ReplayFast.packedGroup 6 0x270c2c289a4801b07d4098815f03760b241ac40099d960eac1478285001a01d428f821f02120024111840c801b0c7401f4003927a000600082f909f500060108001025a000c1e2800d191e0762010c00d073619541d489ef13da136c4b486670cad000e000812d053607ec00683b521663fcc1ed840908fe13ec4f689cf003e213c426884b0f02203c3ed87111ce625a44f78281114a22844bf86550cce136c28381b710363f0434380db046e278421a825d1386000c2b58153009d007e28589ee801b27bc4bf89ed0842264a000c19f00020e6c01d809301ca0f5400680ed0d1203fa006c29b0736067c0068969018a42cc02283f505560cac077400d853610241f0839b033e0c9c13584e7016e0aac006831304e2059427b80ef063a0a8c181811c801b034c07c80f30b9a007c077811d006200340108d591b9a029612c82e8801b057c1f181f506f21d6c103833d1e921ed40b985bb014a10b400683f2803f0a8c12f8c8d18ee007c64140ef9b8a358c0d38ce281cb024c01d80010736067c14d815922060a7407f83db04e6440c8598689045a03bc06bca111f39024e01d80010736067c14d865507b20f5c71385a30b4a07fc4f789ed1142229407f80931c7a38ec34484db074615f40ad850680770f241e3803a808b0e6c022403b833e0eec000839b078a00ec022c6dd042a25a41d189ec80770f140cf80010076373c6a9815501ca16642ca8dd51bae10cc022910301b225fc09983530a8237243f282ad0276370a022c155008a035c64080310546370c1568dc908c23b3a072cd53033e038c8818c810546370c1568dc906a625fa01dc3c5033e0eec37b8001073600ec071851507be38a4881913d0a7e0e3c23d815f01ae01ec29e85a703ea1d743af87990f8603946bd84b922ae3f842168d751afa35cc16f85c51fed03960af81a901f60ab470a82dd06a60dc201dc3c50b32165421d803b091e39146bb81a719e2074c250858509fe270a01dc595033e03940fa875f0f8600ec6bc81a1034e36c46798f63094211ec7218427097100ee07281f50eba3d4400086550a8225fc09986df1ada00ec484890b16520bcc283403b83ea1d743cc83a309f60f8c1b982370c2d00060cf829b00760efc10885990b2a16741e283c71c6638d471280011ba203940b181f50eba1e647a8854109e605346b7813315622acc526820f06dd00ee01d83d1028e0f3c0acc19f0b5241442a88dd319de16642ca87051e2a010c71d8e3d1c6234cc27987e302b1051e0cf910300760f3c6488dd3079a0374713815f03ea1d6c3af8f490f86068c0a38f630a7e38ec6b8847b035212e412184330b2a38f20d1cdd3192203748b88dac8077067c716840907b2068c74c82e70076180c2c2814a834737940cf8cff0a1a068c7728db684230efc1e483c71ba2160c71b8dab028e06ac676420f850219ac17c86551ce61b0c3bd8843054a411c3c0880f041e084436a82cf05a21a1c2cb833f0481090e71f83cf1c9d03161d1839d15a5023633d808d07723bb4062824682df3e0c3878f8080c3134c030816f1cb906ce2da90c91f2e175a0acc159006616ca025c1b3009508f614a8fa683df065c29581090a3d07b618e823c834b07b428b8db8825f163c09781a5068d04be63c81a118fd032e192802e80c310d421b8440807704bc0658015094e071c0cf800f0dba018400881c50b4e03bc24b84c31d7e07bc01d81dc825f393c6f281a51b6d032e25381c7033e18640658f1d09f20c2421840cb838e067c007812f09f6028c12886890e260e4c2bb863b1eaa19c2030c1c7033e003c36e80cb01da3ccc74c863100460c24763814d0f2a0fb42f5870d1c9e018429940cb838e067c00784a707b63e0401180cb04a203bc00a81c50b4d04f61218d931736067c14f800f05ea356422c81ab197204f425f8626827b02846c98b9b0b4e11e440e8a11088639dc09e865d204e0fb214fcd131b26168c6c884eb137215e42b989ab0f2a26b2121cd931736067c12184c51dba0b9401180eb0c32416c2d285b91e8e4402121cd93033e003c6ac90670212275c0d58079048632e2133c26704b6196a0bac195010205d214ec29f06c2324414e8c8886c30a8c1508e02853f3824716829f1931016622e858100b10ba6022815509b90b8e17182e8858726a44f28407138d01662ae855909be016210ec545043a0e62160cf0d05823fe2155c3611bb509a633382690d05091e155908d048e0b0a1f5c1330d4221321efc51503a6038a004c40d021202443518ea108ca01e400480b086b70b241ad430187b201ba158c2b106010dd675983bd10790db62fe860b1fa625e21b0ccf7034e35fa1a3c1a918e50cbe02685a685ff1b84209844b0bf10a6667d8cab065e3392001c0030c810a4e1968e8d1a7909b61bb837500a1087614c802e82cb09dc1a340078f2a160422e86f50cba42bc7d0907f02ca12fc23a87e70122045c1fe85f3030e001c1499102832717046d640f180f609b2037c28f05fe0a14078828f22b601bc10e828501220a3c0fd81931c72005c384419388ae064a037c28501e20a3c8ad8091079242cc7d28fab06821a74358832500de3bac01783fb039a20cc2f3836085ff0f241ca42dd84c6096470a41939d061f9c0c94285851e0afa13ec3631302260c3b2897884433b4c2558c9f0352)))) (q (q (ReplayFast.packedGroup 6 0x1c1c02a402787aa00761e38057008a0ae40c280d3004e00740228215078e42cc064830f00e60a5c0d68694804f015c02280d3042a028c15a83c705720c247b6869d062a0394004815d15de0af431586df0332043437e884b0e2239cc4f489ed206a07544ed401d80ae011415a840901ca0f1c859847f1fda1a94069821501460ae4013818501ce007403f8081056e061c14b849d0c4616da00ec3c709f6053c0cf83d908f6162401685a709da05ac31f80b30a5e013c0e5832d0ec208ec00e8e1881cf12fc1e38045216611fc2048fed0d621a9434e807f01020a5c33f80e70bf2073419e40e7808a0854859849d0bc620cc05440e592e61a5c4c040d3878e06144338127106219642044057878e0f6402685870b4e1e5406990f900ae149c0f383ef13ae042424b84b71d82066a069c04d0b0e0f642d381f7035a0f1c13880a8819b2714099898081930fd405440c599f236040d38ddc81870ccc05ec46f065a0882009c03b0e260e4c0098576815f0c740fc40ad84e20ac2054c37d0686028a045c08b0509027e0fd80eb1f66026e01180c881270944066406785320ffc6e380670e4e07c2043c3b507b201bc0e08e8080bf1ae47cb405b87420a0a02cc30d01860d1202bc58703c5014e0f98930808f05c428e4045801a1252021c6530ca2276a006c00d088d00be330894500be00ba006c03b001a13ec021804512fe015c0bd80471ee2273a023c05b0bd501162f586b70076004c02181fb001a13ec36b86751de2212c0bf80a3109a1fd4427880f00b2116c329864506da01142c485c28087014c02c803b001a13ec36b86751de2212c2f5817f01460ebc42687f50f26213c4078781050e13cc0968011077615e422d8653010e0bec17e804305aa011c04d897f06da024c05e409b863604cc1ab813d06ba16741ed40938076004c2b486b70cee0cec0c14043801a13ec02c803b0dae19d4778884b0bd605fc05180530776116c4278781025a15e404382fd05f6194c42687f50f26203c02182c91dc625fc43b86b706da19dc0c1833b0179021e8108e3f015e16740ac40538076003427d86d70cea3bc442585eb02fe028c427880f0f020a1c02c84f305ee0f64810845b015e194c04385b10bfa3f4c049812d00a60eec7e380b70af20f4c0cb85810c29024e40786750ca61a1c04384350f02408414386f3033e024c2fd87b108fa25fc1708056812725e400989d8801b17ac02c828b06121b5c01d86f30136103c1e9845b0aea3be4330800d109a028c1d785bf128a024c0dc80130636273c4ec84d11f85026e02c803b025a15e400680a30b7e0ebc36b8701109a0a2c22d80930026276435f85ab04f613341ee409392fe1f244bc4021804227b202cc5eb088e00ec02c89351366199c20c897280b31c3401d84470d82107481480f709f620ec73180590f46116a02ccef90af204b4577897080a70e6c1cf8011014500ee4cb809300a626142c484bf013e263432e803b03f6169c02681cf0e2e3c7a01dc9930136264401d80a303b6027c4c6898700a626141cd899500b2128a04fc5bb130e024c0298985097e16244ca8563039e262c0fd87e71cee169a029c9930d9a026c4ca80531321026e4ca89930d6e26442898996812726544c986b71322024c4c280450a9e20ec731809b092a3be44cb409b932a26444c986b7012601142a7883b1cc626140968795131615c43a989968127265404d80930929026e4c889970cce264c36689950ca604b435b87ed0af242041cd803b0146076c0eb898d130e001c3124045808a26144b786d3132e014e01d80a303b6194c00a839b08a2262c3ca84951df221340eb87f5131a19744c38e1302361742022c3a100a60f4c2b4803b0146111c009887b06da011202dc56307b9014e498809f1269011636686b70ca609a40c185070e3212d4259833880770c9c27c8045073e00ec4c78053130a261c02cc6790cc2158c4c5829100b1014e19384f90cc201141cf822f00a6024c24a8ef90aea213402d87f5131a261c709832d0ba1024e3ca8451131501162e389948077176c01d8021045d00ee1cf888310fe194c37686cf0c0a199435e822f219a19bc283826903061c6401d884d04ae039c1b5832906d216b201dc6ed0c0a1af486681830e32213427083291fd500864f1860500760a244ca8021025a024c27d8fc9008a028c4d3857b12060d8c4c0404585122654010804508ba18147e483b30cfa086c051864f00ca20d4346898080cb201c40785e11d7208d417b8064808b04b430286cd0cce27442b986fd109e201c40785e1046a011427d809388222602022c3b30cfa026c03285f50cbd008614489950c0a1b3433383b5008a27140f489d11302008420880a309f60d8c2ec8e0b0fee159c2b78401046a02b44d34045851226541da86050cce09bc4d382af0b1227443cf80a9109e0c54403880f1fda177c07e893e8077278c30286bd014600864c085eb08221832006c17f10960e7c2828f371ce1002649c893f0ac624d2001c00912d2000c4bf831709f60eac4e489cf1d2204b43ca89ef003e270c368806d109a21442bc813302f61e4c3aa835b037500260018fa5076a25fc17b80030012000427d89ef05fa04b4765817b08360c9c1bd85ef109a212c42887930e221d5436c856713da276476c83a50f4e1d6c006810b017e) (q (ReplayFast.packedGroup 6 0x1540224033809600cc02ac795008717ac01fc1b507b900ce02580550066003c02683b30a4e125c067403380aa012c762801f00660c9418e823f028a3e04051849700fe033c1f68f970766172a019c01f0066146c29181210406025c2f48396806700fc019804280ab0cbc025c619025a012c0098055001e04bc02b8eb3034a0f1c28a828500b70a8400440578056004c0078385070e17a202ac0551f76169a02ac04b002611a4019805500ae0ecc04d405785c618dc7bb855d002604b42f68009078e0ecc28a84fb05f2003202ad007001d012e02585a7008a0c7402a800f05c618f41a84055808a3f2404d404b8096011476580150c3204b40e2800f025e0f1c004851505420ea40d2404b808a0ea40364043877e0e5a01fc23f073200ce321864b047a0a5404c84a4805f012c65c81ab1ab1007e00f802f0066159c015803f076a0f1c14283c500860a3c23286f70c3204b40248f150f2a1152024c0c30145010e37b801f076a00cc2b3802b078e0a1430c812d007e0a3c05c83971d664014861869d064a07142d3846b07da018c038401f803e00fe01580330ace0c0200fc01f1d023fb401f80330ace1164065809d064a00ac85986b1044604b402b802f051a3e1c02583db0dee04f47468f150b9e0fb4054823f01a2169a00fc03f025a00ac0198567051e1bdc1ea816f07ae007c142403f805642cc7f68e81005e0a3c043802705720a341ed828522b609cc04a403d837a1c3c7d9403380be016c045807500b60f1c01582850116020c02d83c700be015c27d812d005600bc051828f006601ec03f82531d363b9409282ad04e6089c13a84fd001a010c1e480c302a2166406c8137007a07d413e875f114227bc00187c31eb2136c020850709663f82019c08b00b60f1c02f8055007e0f24015802f051e1194019403d807a03142c686810b5d00ce3ca8f15031e015c096802b005e028c06186c7005600bc05180c30b2a05e42cc80d902a2003414786610156159415d809308720214156842307fa012413281371eb200cc450827d09b100fe1c6803e80ab016c045838d007e017c02b802b08ce0924045840d08aa016c1e384fb025a00bc051805500de02f431440558056119c017805b078e0a3c02f812d00ae020c0458455081a065408b8661057608c4055824909fa05ec27d819909b61c04427880f0126108c26383fd00aa3c1c226800d0b22138c069804d05fe02d405f84b5004212ec0f582331eb2194c13382791f45024e0fe80510b2a05e2045c08300b60f1c015802f051e01b41cb9005062a032c0458093012b0c9435886a50d3a00ac017828f0dee198414b82bb068207341fd81b30bce10fc6014093962600ac051807b1d3619841138199001a136c4de8113109a284c08089cf099e26d2045c02b0509020e02d83c700be00ac14786f700c6186415f406380c60f1c015828f0c35016e02f8057005600bc7408fed064a016c3638083012216642a64083864a06542c080930f2a3f1419290b3025a028c095859d0b3214341828187065a0cc4155820901dd016e7f683250d6200ac8598e8100be016c111819480b7017c0158e4f1fda0c94740812d005e028c04a830100b618541498e4c80bf00ac017828f076a021c74780271fda0a3415c8185216606241ed869d0d62020c1428e9b0cc20b6c1048273039a061c1fd808b01d219ec224805e81171bdc27d82ad06920b2a041c02b076a009c04383db1d1e062485981850b32061c330827e80eb0e2437b8619011501ce427884b100e1c4406f816080c3270c4e2845f138d00be006828f075a3b041e386591d963f24017818f014e1a8c73a8f6307920c7401f831f0446166406c82150dba165421d8075055a13f43ca86e308360c9c1bd829b0cc2187c2f285f100c201cc45088b11426226a017c659051e0eb476083c7063a3b2c71c803f042a0424017407384ca148428180730abd016e0968f81078a1852015c3af0756004a007c00f03c604b200fc0a105e9004e00680f10076028c18c801f002617ac361865301be0dfc41d822509b641ba00fc0450b0e011402d81fb01460e6c1d8800d003e13ec1458309081e0edc2f583d301be19a441d8e630f2a01342d384c70962132401584bd0282014412281350fd5007e01d82c5104e1e94429801f207a111a02dc0f3002600ec051802703f600342f580df0ca620ec74480f707b6020c02d87470e19016e01d804503f61e5402685eb001a194c07b80df10821e342d38239004e00ec0fd85eb07b60d7410c820d040211b402d40f7876e1d5c27d405b808a07ec2f586c3004e00ec18c83db06ba0864106802b0286016c0f28201091a12b202dc5eb007605ec7ae805b04021c32015c1e3080a00ac08b841e81e7161c02240f18f2a011202ec80f0d0e10d43c082d30ef20a0401a881b121e000411b80db008e2f1c6e7863506ce11f409f4005825a0ed422383b500ba199c2d08005007503b64a984fa81970c8c065409b8296053403c809a81cf0be400440d38af60fc2064c27701e102ce64782cc80af1bdc02b405f866e017a053c3ad03d9021e1d580868103067c1a5400b8ada002a006c00d136501ce3d483a4801b01cc00689eb12fa07cc4f3407380e62702003c007029101ce4f487951fa900364f48563080604b47f9800d1fb1015e1d580a6805b) (ReplayFast.packedGroup 6 0x1fd442185f5006e00f432e802d00461e5405984570b3a072400b402d805a028a01ec5f50146037c42188410fea004c1d989ef006e001c016c02d0ac626e201bc0130146159c01183ed085e19f403289e501823fe2017c6670146006401980df10821fd4421880f0d8617d400980370d9a02242b38023005e00f41f681fb0b8618140bb403d8ace008c1d9867d020e01942aa402f8ace008c06f88410fea210c40786c3007a243421781fb018e00ba01ec56700460f9c1f681fb009a170c2d385fd096214b404640378066028c00c80df1076398c2f7897e8067028c49f89ed008627c44f68021127e17d401e84fb01da00dc27d80a30d7a27c43668667115222b400c884f109a1de440787930fea01dc168868704c2011c025812d009200cc4e2404b8026028c1da81fb13020d8c4058dda807b028c4f6801313e2008414a83b3007a0f3c4c09049062e0d8c11a90cd109a1e4c1aa40379e26260200cc04b00a2060401b801880a3007c009404b8026028c00c8795003e0e8c004403781460e8c1cd8013003e24f449b89350ac624e415a805302590066009801f0302199c37780a313da008449f86cd0d7a00644e2803713b616ac12782130aa6213c0e185430ff21bf419484f50e4100660c086cd127e0e6c05180190087276c3628980803324fc009803d09f603b402190b300320124096818503120932024d04b109e0b043c08477134d010e14083b5058204b44c08425134d00de009801f030200844f686cd014600dc1da8ef3025a0fac4c040378736028c00990b3003205ec01b89d1004606440c78599030d00de35e86cd0dde13442458037210e20b4317884d104626dc1948e12807b004c1d98f951e3a19ec859869d022a01a2017c045077200bc1e7834500460f9c02283b903ca079c14a801f033e151c85c807902d202c401e8f6d1f920f3c05182f1037e0814033403d87720e2c0174017808a00f41dc8589002d00f60228295025a00f400b80290732430c05b403d87660112019c6db1301005e0198017001900ce022829500660e641ca81df0d3a1a941d3807f079e082a019c567008a1b4414a801f0b3200347e485f5014600bc1cd83cf05e20c440df8663103a3a5424f8235216e0184058807300f2047c37e812513de27c416187eb1c1e040c69f402f852a009c85982f1037e19b41ed402d8bea274c4e889cf020a24e200bc567008a16440598557032216642ca80451f920a544eb802d004a005c1ea80c9023100b60228fc9014604b43688295003e0e6c1e782f1062206fc331881d046a0184058807300f2047c37e90010fd60de200bcf9507b6005c78a830b005a0c341fc817900a100a6022801f0b32114c0148059060e02c47a34029800e1e2c0068045003e166427d802f00520f1c1e28033012202c4206819d00f6028c116800905f212ba019c4531e8e0cd2017c4fb000e04b40068599006600bc08781d108aa05d2019c59905d60f841e040318062010428385c90c26184434c402f81ce4142015c567127a250400486cd102215fc42689370fea384c49a40299f6a0e242bf8044804703c47f980f1001e06440c7802300521f9c06540238792008a014c02307a2048c1c840238f2a001c01180290d22003c3138f3900fa3e8400d834d08f100a601790ae804700cc096802b004602e40148389008900a6014803d01c23e8201ec02b01721f9c0228191007a0acc024403d80560f1401140298056008c2d382ef077e0f1c1e280e308de10ec1318029003e0112014c0e3066602e407a802901aa0a8449a8863127a14e441f4033805600bc0f0402b80563c5400740078b02001c7cc802f831a03c2015cff3008900a676884a9035206ac6334023805e1852007c00d001e0f24015800f004604b401481af027a004c1e880628057003c1ec8023025a00a40d8837500963a040158cef05da00f414a84fb05f225042b989388057012c00781ff07a218c2014c00f0792003c2d2802b0dba00a40118d3d1ca210cc89184f3202100ae096804b0056017c1af402b801e04b402582ed01d600a42988023073618c4009839b025a00ec022817d0f2a149c81189d107420f641eb800d127207e42d284631eae2332014c00f0b460f2472940238096003c096802305da00a40948057008500a6015802300ae012c00785a300660f5c21783ed2046158429384150052087436580128057012c6df4023801e012c011801307a20e02011c00f00661b7400a805b00960f642d190111f66008c088861d00521b8403183cb005604e48c082d9032636f46df8dad1b5236d46dd8cc918fa058c12b8485085202ea02dc04b001e016c009805f00c70f5c190405f87a2003a02dc09f052a00f202bc00f07a2012c41e80130f2a003c0ff812d0022166c176404b8792003a019c6f50d521a7c37b800f008a0f5c2d180330a4a100402583ed121a2ee437b803b0dea04b4356817d1886307c2aa89cf0dca4092025c00f188a00ce37b804500260f5c2d183bd02ce05b2007c12d001e1bdc35584a700260efc1e281dd008a1b74026816c801f00cc2d384b1001e04b404086e90172071c02589ad097e138c227819907ba102c863404b8ab63b1412a4033801e04b405c804d1f75003e02580330dba003c00f83bf025a00cc36e800f078e14540258619025e3acc02d81a48097))) (q (q (ReplayFast.packedGroup 5 0x206c48782d1054e1a1c06d86110dca029404783f68007001c022801f0016004c7e484fb001204b4099801500060be400bc1f312690056003804500263f2427d866b000a194c004800b0bee412c427880f0d66007c42687f50f020ea400886ed05a6141c16b8687096200546a986f900ba057c42f851c802b01147e483a9015e0f1c05680d6801700240098007008a3f2427d83a9002204b418e86f7138e260c099801f12820be40058f9d0dfe009401c813d1ae218f4321864b0a920d742ce82170052062a005c007008a004c7e484fb003e250417c800513de1adc0048983025a271c09988b511620ea4008865307920f141e38d53015e35b45c8820d055a0d946b2834f002a002c6bc89d30b2a008a00ac15f05020be4372853705a23d6440b80dd0eee0a9a004c0070012011400982c71f9213ec32c894105f219ac326818907520ed40c28467004e001432981fb13de1b441ed83e50d6e0d741bb8785035a061c1c14009800e17dc0228013076a0ea40138fc909f60b1c32c8667000a07ec1ed83e506ee06b40728f13109e21343bc8781101e1fd4004800105f200d440d82d10d6e0b4c71d880b04b6011a003c0070f2a00fc0024007800e004c2c381fb009a169c1d483b5002a009c76082b90d460f6c32583e9099209b200ac3b50495001e0098795000e00ec0ed86f7003e3f241d484670a92066427d804d0f2a04b426d904b109e21343bc8781101e1fd400a8009001f003c27d866b000a194c009803505f20b44000868705a6184c35b84b1008e169c40583c903dd005627d904b109e203c3c080130f2a001400a85850a32005c1688477000217f430283c31341005e49a85631271001e1bd8054800b17ac00289f1003e005c07685f513da008400386cd13a2006425880410ad624344e24019802627c400f83a9000a001c23389d1004219e44f686cd002e03b42fa8667063a24344e290870ad61344427884d101e1f6c34285fd003204b406685490a76142200cc679076a06142c482b900d62002002c01313e2007c1d4801709f624fc14080ed0bea0c7445488ad002a269c4f686cd0032422c020884f109a08ac40787f513b63e8c32e85fd0c2626dc2e98f8f0d76260411481fd008e1094405812d000a00741ed40198ace15bc01189d0802f3f24009c013003e0064051803301be20ec731801709f6006c78989310036005c27d80a3003200cc06f883b1cc619c4000401b802e13ec33580a3003200cc06f8843101e17d44a082f90d0e12c43bc82a901421dec4ee801b0331005e0198013005e005c7f98444802f004c01780a3128200cc4f7860113ba0ecc00c80df1082) (ReplayFast.packedGroup 3 0x16742d18023001d0046022801f127a24c400b89368007001c022801f0012004c7e484fb001617dc825884d0fea213c40787810cd60ea400880050ca61bb405782ad0006270c4498937111e25d435b82f910360b44343805d046e011c1e3804e8007004c0038045075202bc106801f0012002c2fb8fc909f600440968579000600540998d851afe00ac1e382f91ad90056825884f101e1e043bc866b000a194c4bf89310d6e1abc17c8281121e11dc15381570d0e036c01840038016002409685790026001c02283a9015e083400f8fc909f617dc825884f101e1e043bc866b000a194c193800310ee25fc49882f90502)) (q (ReplayFast.packedGroup 1 0x240968007008a004c7e484fb001617dc825884d0fea213c40787810ef219ac1d480050ca6004417c803505a2000416986870c261adc023880b0006) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26079 : (runProg 6 (evenMask 217) (s26079,get4 s26079 0) p26079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h31 h46 h64 h78 h91 h96 h102 h106 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s26079 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4958 u91 91),Z811,Z811⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨Z2668,Z7502,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3994 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R Z5408 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6781,Z1984,Z1984⟩,Z2878⟩,⟨⟨(R u1 Z395 1),(R Z4641 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u32 32),Z5802,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z6998,Z2207,Z2207⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z619,(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),Z619,Z619⟩,⟨Z1472,Z6146,Z1472,Z1472⟩,⟨(R u112 Z2429 112),Z7242,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5027 u126 126),Z897,Z897⟩,⟨Z1815,Z6501,Z1815,Z1815⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7602 u31 31),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z228,(R (R (R Z4037 u14 14) u78 78) u124 124),Z228,Z228⟩,⟨Z1090,(R (R Z5479 u91 91) u126 126),Z1090,Z1090⟩,⟨Z2021,Z6885,Z2021,Z2021⟩,(R u121 Z2936 121)⟩,⟨⟨Z464,(R (R Z4743 u14 14) u78 78),Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R Z5864 u120 120) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,(R Z7073 u31 31),Z2234,Z2234⟩,Z3357⟩,⟨⟨Z706,(R (R Z4854 u14 14) u78 78),Z706,Z706⟩,⟨Z1509,Z6209,Z1509,Z1509⟩,⟨(R u112 Z2498 112),Z7300,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z941,(R Z5170 u126 126),Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z6582 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z7667,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z316,(R Z4182 u126 126),Z316,Z316⟩,⟨Z1127,(R (R Z5547 u106 106) u120 120),Z1127,Z1127⟩,⟨(R u102 Z2060 102),Z6914,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u57 Z2952 57)⟩,⟨⟨Z526,(R (R (R Z4767 u14 14) u78 78) u127 127),Z526,Z526⟩,⟨Z1334,(R Z5994 u31 31),Z1334,Z1334⟩,⟨(R Z2267 u48 48),Z7164,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3418⟩,⟨⟨Z735,(R (R (R Z4872 u14 14) u78 78) u120 120),Z735,Z735⟩,⟨(R u96 Z1637 96),Z6293,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2581,Z7389,Z2581,Z2581⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3978 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),Z5287,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6678,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u102 Z2789 102) 117)⟩,⟨⟨(R u4 Z347 4),(R Z4309 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1167,(R Z5728 u120 120),Z1167,Z1167⟩,⟨(R u46 Z2137 46),Z6943,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4791 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1397,Z6070,Z1397,Z1397⟩,⟨Z2347,Z7199,Z2347,Z2347⟩,Z3475⟩,⟨⟨Z753,(R (R (R Z4895 u14 14) u78 78) u124 124),Z753,Z753⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z7441,Z2635,Z2635⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4977 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6456,Z1787,Z1787⟩,⟨Z2674,(R Z7522 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1039 53),(R (R Z5421 u91 91) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2001,(R Z6797 u31 31),Z2001,Z2001⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4721 u124 124) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1210 96),(R (R Z5816 u126 126) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2215,(R Z7006 u31 31),Z2215,Z2215⟩,Z3319⟩,⟨⟨Z639,(R (R Z4817 u14 14) u78 78),Z639,Z639⟩,⟨Z1476,Z6170,Z1476,Z1476⟩,⟨(R u112 Z2436 112),(R Z7248 u31 31),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R Z5045 u126 126),Z905,Z905⟩,⟨(R u4 Z1827 4),Z6514,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7640,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u102 Z264 102),(R (R (R Z4041 u14 14) u78 78) u126 126),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1100,(R (R Z5497 u91 91) u126 126),Z1100,Z1100⟩,⟨Z2026,Z6893,Z2026,Z2026⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4748 u14 14) u78 78) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1289,(R (R (R Z5872 u124 124) u126 126) u127 127),Z1289,Z1289⟩,⟨Z2238,Z7083,Z2238,Z2238⟩,Z3375⟩,⟨⟨Z712,(R (R (R Z4858 u14 14) u78 78) u127 127),Z712,Z712⟩,⟨(R u96 Z1527 96),Z6226,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2507,(R Z7323 u31 31),Z2507,Z2507⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z5212 u91 91) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6602,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R Z7688 u31 31),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,Z4198,Z328,Z328⟩,⟨Z1135,(R Z5558 u127 127),Z1135,Z1135⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z6923 u31 31),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,Z6010,Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),Z7178,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3425⟩,⟨⟨Z739,(R (R Z4877 u14 14) u78 78),Z739,Z739⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6302,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2600,Z7411,Z2600,Z2600⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3982 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z5306 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1962 102),Z6716,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4332 u91 91) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1175,(R (R Z5759 u106 106) u126 126),Z1175,Z1175⟩,⟨(R u46 Z2147 46),(R Z6962 u31 31),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1409,Z6094,Z1409,Z1409⟩,⟨Z2412,Z7220,Z2412,Z2412⟩,Z3493⟩,⟨⟨Z757,(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),Z757,Z757⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨Z2646,Z7450,Z2646,Z2646⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R Z5008 u120 120),Z875,Z875⟩,⟨Z1796,Z6470,Z1796,Z1796⟩,⟨Z2683,Z7567,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4014 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z5456 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,(R Z6820 u31 31),Z2007,Z2007⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),(R (R Z5836 u124 124) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,Z7042,Z2222,Z2222⟩,Z3331⟩,⟨⟨Z645,(R (R (R Z4822 u14 14) u78 78) u120 120),Z645,Z645⟩,⟨Z1495,Z6185,Z1495,Z1495⟩,⟨(R Z2453 u127 127),(R Z7260 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R Z5055 u124 124) u127 127),Z914,Z914⟩,⟨(R u4 Z1834 4),Z6542,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7645,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z289,(R (R (R Z4045 u14 14) u78 78) u127 127),Z289,Z289⟩,⟨Z1114,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1114,Z1114⟩,⟨Z2030,Z6904,Z2030,Z2030⟩,(R u121 Z2944 121)⟩,⟨⟨Z499,(R (R (R Z4753 u14 14) u78 78) u91 91),Z499,Z499⟩,⟨Z1305,Z5962,Z1305,Z1305⟩,⟨Z2242,Z7108,Z2242,Z2242⟩,Z3384⟩,⟨⟨Z720,(R (R (R Z4863 u14 14) u78 78) u106 106),Z720,Z720⟩,⟨(R (R Z1551 u78 78) u126 126),Z6246,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7338,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u91 91),Z5227,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1887 53),Z6622,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),(R Z7784 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z333,(R Z4252 u127 127),Z333,Z333⟩,⟨(R Z1153 u31 31),(R (R Z5583 u120 120) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2095 57),Z6929,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1344,Z6034,Z1344,Z1344⟩,⟨(R u46 Z2299 46),Z7185,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3441⟩,⟨⟨Z744,(R (R (R Z4881 u14 14) u78 78) u126 126),Z744,Z744⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6314 u31 31),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2607,Z7424,Z2607,Z2607⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3986 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z5339 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6745,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4354 u91 91) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,(R (R Z5777 u106 106) u126 126),Z1179,Z1179⟩,⟨Z2160,Z6976,Z2160,Z2160⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),Z6114,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2416,(R Z7229 u31 31),Z2416,Z2416⟩,Z3503⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R Z1734 u38 38),Z6402,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2656,(R Z7455 u31 31),Z2656,Z2656⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z888,(R Z5012 u106 106),Z888,Z888⟩,⟨Z1805,Z6486,Z1805,Z1805⟩,⟨(R (R Z2713 u120 120) u124 124),Z7586,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4020 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z5468 u91 91) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,(R Z6839 u31 31),Z2012,Z2012⟩,(R u121 Z2932 121)⟩,⟨⟨Z436,(R (R Z4737 u14 14) u78 78),Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R Z5858 u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z7053,Z2226,Z2226⟩,Z3351⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4849 u14 14) u78 78) u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1499,(R Z6198 u31 31),Z1499,Z1499⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7295,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z928,(R Z5105 u106 106),Z928,Z928⟩,⟨(R u68 Z1848 68),(R Z6570 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7650,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z303,(R Z4130 u91 91),Z303,Z303⟩,⟨Z1123,Z5534,Z1123,Z1123⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6908 u31 31),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z2948 57)⟩,⟨⟨Z517,(R (R Z4760 u14 14) u78 78),Z517,Z517⟩,⟨Z1328,Z5978,Z1328,Z1328⟩,⟨Z2256,(R Z7128 u31 31),Z2256,Z2256⟩,Z3412⟩,⟨⟨(R Z730 u31 31),(R (R (R (R Z4867 u14 14) u78 78) u106 106) u127 127),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1593,(R Z6260 u31 31),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7359,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3974 u14 14) u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z978 4),(R (R Z5273 u106 106) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6646,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2760 53),Z7821,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4282,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,(R Z5709 u106 106),Z1160,Z1160⟩,⟨(R u121 Z2123 121),(R Z6937 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4785 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1366 u31 31),Z6054,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2342 u110 110),(R Z7193 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3469⟩,⟨⟨Z749,(R (R (R Z4891 u14 14) u78 78) u124 124),Z749,Z749⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6322,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2611,Z7431,Z2611,Z2611⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z5395 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6761,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4574 u106 106) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1186,(R (R (R Z5786 u106 106) u124 124) u126 126),Z1186,Z1186⟩,⟨Z2194,Z6986,Z2194,Z2194⟩,(R u46 Z3177 46)⟩,⟨⟨Z595,(R (R (R Z4807 u14 14) u78 78) u91 91),Z595,Z595⟩,⟨(R (R Z1444 u91 91) u124 124),Z6130,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2420,Z7233,Z2420,Z2420⟩,Z3531⟩,⟨⟨(R u96 Z792 96),(R Z4935 u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u102 Z1739 102),Z6418,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2663,Z7474,Z2663,Z2663⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z4964 u91 91) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z6453,Z1770,Z1770⟩,⟨Z2669,(R Z7503 u31 31),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3995 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z5411 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,(R Z6784 u31 31),Z1986,Z1986⟩,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z396 1),(R Z4643 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1205,(R Z5809 u126 126),Z1205,Z1205⟩,⟨Z2210,(R Z7001 u31 31),Z2210,Z2210⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1473 u31 31),Z6150,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2431 112),Z7243,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R Z5032 u120 120),Z899,Z899⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7603 u31 31),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4038 u14 14) u78 78) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,(R Z5483 u91 91),Z1093,Z1093⟩,⟨Z2022,Z6886,Z2022,Z2022⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z466 u14 14),(R (R Z4745 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5865 u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7076,Z2235,Z2235⟩,Z3359⟩,⟨⟨Z707,(R (R (R Z4855 u14 14) u78 78) u120 120),Z707,Z707⟩,⟨Z1518,Z6210,Z1518,Z1518⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7301,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R (R Z5192 u126 126) u127 127),Z942,Z942⟩,⟨(R u68 Z1859 68),(R Z6584 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z7668,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z317,(R Z4184 u126 126),Z317,Z317⟩,⟨Z1128,(R (R Z5549 u106 106) u126 126),Z1128,Z1128⟩,⟨(R u112 Z2061 112),Z6917,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2953 57)⟩,⟨⟨Z532,(R (R (R Z4769 u14 14) u78 78) u91 91),Z532,Z532⟩,⟨Z1335,Z5998,Z1335,Z1335⟩,⟨(R Z2268 u48 48),Z7173,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3420⟩,⟨⟨Z736,(R (R (R Z4873 u14 14) u78 78) u124 124),Z736,Z736⟩,⟨(R u96 Z1638 96),Z6294,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2582,Z7399,Z2582,Z2582⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3979 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z5290 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z6682,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2806⟩,⟨⟨(R u4 Z351 4),(R Z4311 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1169,(R Z5730 u126 126),Z1169,Z1169⟩,⟨Z2138,(R Z6950 u31 31),Z2138,Z2138⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R u4 Z566 4),(R (R Z4793 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,Z6074,Z1398,Z1398⟩,⟨(R u46 Z2354 46),(R Z7206 u31 31),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3488⟩,⟨⟨Z754,(R (R (R Z4896 u14 14) u78 78) u126 126),Z754,Z754⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z7442,Z2639,Z2639⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3797,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4978 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z6458 u31 31),Z1788,Z1788⟩,⟨Z2677,Z7528,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z5423 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2002,Z6803,Z2002,Z2002⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4723 u124 124) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1213 96),Z5823,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,(R Z7007 u31 31),Z2217,Z2217⟩,Z3321⟩,⟨⟨Z640,(R (R Z4818 u14 14) u78 78),Z640,Z640⟩,⟨Z1479,Z6174,Z1479,Z1479⟩,⟨Z2438,Z7254,Z2438,Z2438⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5046 u127 127),Z908,Z908⟩,⟨(R u4 Z1828 4),Z6522,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7641,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u102 Z270 102),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1103,(R (R Z5500 u91 91) u124 124),Z1103,Z1103⟩,⟨Z2027,Z6898,Z2027,Z2027⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4749 u14 14) u78 78) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1299,Z5923,Z1299,Z1299⟩,⟨Z2239,(R Z7086 u31 31),Z2239,Z2239⟩,Z3376⟩,⟨⟨Z714,(R (R (R Z4859 u14 14) u78 78) u106 106),Z714,Z714⟩,⟨(R u96 Z1528 96),Z6234,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7333,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z966,(R Z5214 u91 91),Z966,Z966⟩,⟨(R u68 Z1864 68),Z6606,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7699 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,(R Z4214 u106 106),Z329,Z329⟩,⟨Z1141,(R Z5562 u120 120),Z1141,Z1141⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z544 u91 91),(R (R Z4775 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1339,Z6018,Z1339,Z1339⟩,⟨Z2295,(R Z7179 u31 31),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z740,(R (R Z4878 u14 14) u78 78),Z740,Z740⟩,⟨(R u96 Z1644 96),Z6306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2601,Z7412,Z2601,Z2601⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3983 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1963 102),Z6719,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z365 68),(R Z4334 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1176,(R Z5763 u106 106),Z1176,Z1176⟩,⟨(R u46 Z2149 46),Z6971,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4797 u14 14) u78 78) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1410,Z6102,Z1410,Z1410⟩,⟨Z2413,Z7224,Z2413,Z2413⟩,Z3495⟩,⟨⟨Z758,(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),Z758,Z758⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨Z2647,Z7451,Z2647,Z2647⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5009 u124 124),Z882,Z882⟩,⟨Z1799,Z6473,Z1799,Z1799⟩,⟨Z2684,Z7568,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4015 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z5462 u91 91) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,Z6823,Z2008,Z2008⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4734 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u120 120),(R (R Z5837 u126 126) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,(R Z7044 u31 31),Z2223,Z2223⟩,Z3337⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4823 u14 14) u78 78) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1496,Z6186,Z1496,Z1496⟩,⟨(R u112 Z2485 112),(R Z7262 u31 31),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,(R (R Z5056 u126 126) u127 127),Z915,Z915⟩,⟨(R u4 Z1836 4),Z6546,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7646,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z290,(R (R (R Z4046 u14 14) u78 78) u127 127),Z290,Z290⟩,⟨Z1115,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1115,Z1115⟩,⟨Z2036,Z6905,Z2036,Z2036⟩,(R u121 Z2945 121)⟩,⟨⟨Z512,(R (R Z4754 u14 14) u78 78),Z512,Z512⟩,⟨Z1310,Z5966,Z1310,Z1310⟩,⟨Z2244,(R Z7109 u31 31),Z2244,Z2244⟩,Z3385⟩,⟨⟨Z723,(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),Z723,Z723⟩,⟨(R u96 Z1581 96),Z6250,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7340,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3886,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z970,(R Z5233 u126 126),Z970,Z970⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6630,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2755 53),(R Z7788 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,(R Z4254 u91 91),Z334,Z334⟩,⟨(R Z1154 u31 31),(R (R Z5584 u124 124) u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2100 57),Z6934,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,Z6042,Z1349,Z1349⟩,⟨Z2313,Z7190,Z2313,Z2313⟩,Z3445⟩,⟨⟨Z745,(R (R (R Z4882 u14 14) u78 78) u127 127),Z745,Z745⟩,⟨(R u96 Z1649 96),(R Z6315 u31 31),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,(R Z7425 u31 31),Z2608,Z2608⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3987 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R Z5386 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6748,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z372 68),(R Z4382 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,(R (R Z5779 u106 106) u120 120),Z1180,Z1180⟩,⟨Z2189,Z6977,Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),Z6118,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2417,Z7230,Z2417,Z2417⟩,Z3505⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z4919 u126 126),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R Z1735 u38 38),Z6406,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,(R Z7456 u31 31),Z2660,Z2660⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,(R Z5013 u106 106),Z889,Z889⟩,⟨Z1808,Z6494,Z1808,Z1808⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7588 u31 31),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4025 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1076,(R (R (R Z5469 u91 91) u106 106) u120 120),Z1076,Z1076⟩,⟨Z2013,Z6845,Z2013,Z2013⟩,(R u121 Z2933 121)⟩,⟨⟨Z440,(R (R Z4740 u14 14) u78 78),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5859 u120 120) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z7065,Z2230,Z2230⟩,Z3352⟩,⟨⟨(R Z650 u78 78),(R (R Z4850 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1500,(R Z6200 u31 31),Z1500,Z1500⟩,⟨(R u112 Z2489 112),Z7296,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,(R Z5114 u127 127),Z935,Z935⟩,⟨(R u68 Z1851 68),(R Z6574 u31 31),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7654 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,Z4134,Z304,Z304⟩,⟨Z1124,(R Z5540 u126 126),Z1124,Z1124⟩,⟨(R (R Z2054 u38 38) u48 48),Z6910,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u57 Z2949 57)⟩,⟨⟨Z518,(R (R (R Z4764 u14 14) u78 78) u120 120),Z518,Z518⟩,⟨Z1329,Z5982,Z1329,Z1329⟩,⟨Z2258,Z7129,Z2258,Z2258⟩,Z3413⟩,⟨⟨(R Z731 u31 31),(R (R Z4868 u14 14) u78 78),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6262,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2560,(R Z7363 u31 31),Z2560,Z2560⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3975 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R (R Z5275 u106 106) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6653,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z7825,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4290,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,(R (R Z5715 u106 106) u126 126),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z6939,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4788 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1367 u31 31),Z6058,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2344 u110 110),Z7195,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3470⟩,⟨⟨Z750,(R (R (R Z4892 u14 14) u78 78) u126 126),Z750,Z750⟩,⟨(R u96 Z1653 96),Z6326,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2613,(R Z7435 u31 31),Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z5396 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,(R u117 Z2845 117)⟩,⟨⟨Z387,(R (R Z4582 u106 106) u126 126),Z387,Z387⟩,⟨Z1189,Z5790,Z1189,Z1189⟩,⟨Z2195,Z6989,Z2195,Z2195⟩,(R Z3180 u64 64)⟩,⟨⟨Z599,(R (R (R Z4808 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨Z1447,(R Z6134 u31 31),Z1447,Z1447⟩,⟨Z2421,Z7235,Z2421,Z2421⟩,Z3534⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4946,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u102 Z1744 102),Z6422,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,Z7477,Z2665,Z2665⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R Z4969 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,Z6454,Z1776,Z1776⟩,⟨Z2671,Z7509,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3996 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1036 53),(R (R Z5413 u120 120) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1995,Z6787,Z1995,Z1995⟩,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R Z5812 u120 120) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,(R Z7003 u31 31),Z2212,Z2212⟩,(R Z3237 u31 31)⟩,⟨⟨Z637,(R (R Z4815 u14 14) u78 78),Z637,Z637⟩,⟨Z1474,Z6158,Z1474,Z1474⟩,⟨(R u112 Z2432 112),Z7245,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R Z5034 u126 126),Z901,Z901⟩,⟨(R u4 Z1822 4),Z6506,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z7633,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R Z4039 u14 14) u78 78) u124 124),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1098,(R (R Z5486 u91 91) u126 126),Z1098,Z1098⟩,⟨Z2024,Z6890,Z2024,Z2024⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z4746 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5866 u124 124) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7079,Z2236,Z2236⟩,Z3372⟩,⟨⟨Z709,(R (R (R Z4856 u14 14) u78 78) u124 124),Z709,Z709⟩,⟨(R (R Z1521 u14 14) u32 32),Z6214,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7302,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z950,Z5202,Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z6592 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z7673,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z321,Z4190,Z321,Z321⟩,⟨Z1129,Z5551,Z1129,Z1129⟩,⟨(R u112 Z2065 112),Z6920,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z540 u91 91),(R (R Z4770 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1336,Z6002,Z1336,Z1336⟩,⟨(R u112 Z2273 112),Z7176,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3422⟩,⟨⟨Z737,(R (R (R Z4874 u14 14) u78 78) u126 126),Z737,Z737⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6298,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2598,(R Z7402 u31 31),Z2598,Z2598⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3980 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z5302 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1951 102),Z6702,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z352 4),(R Z4314 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R (R Z5748 u120 120) u126 126),Z1172,Z1172⟩,⟨Z2140,Z6956,Z2140,Z2140⟩,Z3072⟩,⟨⟨(R u68 Z574 68),(R (R Z4794 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1403,Z6078,Z1403,Z1403⟩,⟨(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48),Z7215,(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48)⟩,Z3489⟩,⟨⟨Z755,(R (R (R Z4897 u14 14) u78 78) u127 127),Z755,Z755⟩,⟨(R u65 Z1698 65),Z6362,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z7444 u31 31),Z2644,Z2644⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5002 u106 106),Z864,Z864⟩,⟨Z1789,Z6462,Z1789,Z1789⟩,⟨Z2679,(R Z7536 u31 31),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R Z5429 u91 91) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,(R Z6809 u31 31),Z2003,Z2003⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4730 u126 126) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1216 96),(R Z5830 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,Z7028,Z2220,Z2220⟩,Z3323⟩,⟨⟨Z641,(R (R Z4820 u14 14) u78 78),Z641,Z641⟩,⟨Z1485,Z6178,Z1485,Z1485⟩,⟨Z2440,(R Z7257 u31 31),Z2440,Z2440⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R Z5049 u126 126),Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z6534 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7643 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4043 u14 14) u78 78) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1108,(R (R Z5501 u91 91) u126 126),Z1108,Z1108⟩,⟨Z2028,Z6901,Z2028,Z2028⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4750 u14 14) u78 78) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1300,Z5954,Z1300,Z1300⟩,⟨Z2240,(R Z7098 u31 31),Z2240,Z2240⟩,Z3378⟩,⟨⟨Z716,(R (R (R Z4860 u14 14) u78 78) u106 106),Z716,Z716⟩,⟨Z1531,Z6238,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7334 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z5219 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,⟨(R u117 Z2752 117),(R Z7702 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,(R Z4246 u126 126),Z330,Z330⟩,⟨Z1148,(R Z5564 u126 126),Z1148,Z1148⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z545 u91 91),(R (R Z4776 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1340,Z6022,Z1340,Z1340⟩,⟨(R u46 Z2296 46),Z7181,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3428⟩,⟨⟨Z742,(R (R (R Z4879 u14 14) u78 78) u120 120),Z742,Z742⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6310,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2602,(R Z7414 u31 31),Z2602,Z2602⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3984 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R (R Z5310 u124 124) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1966 102),(R Z6722 u31 31),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,(R (R Z5766 u106 106) u126 126),Z1177,Z1177⟩,⟨Z2151,Z6972,Z2151,Z2151⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),Z6106,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2414,Z7227,Z2414,Z2414⟩,Z3498⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1715,Z6378,Z1715,Z1715⟩,⟨Z2648,(R Z7453 u31 31),Z2648,Z2648⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R Z5010 u126 126),Z885,Z885⟩,⟨Z1802,Z6474,Z1802,Z1802⟩,⟨Z2690,Z7575,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4016 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R (R Z5464 u91 91) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2009,Z6826,Z2009,Z2009⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4735 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5854 u124 124),Z1235,Z1235⟩,⟨Z2224,Z7048,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4824 u14 14) u78 78) u126 126),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1497,Z6190,Z1497,Z1497⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z7263 u31 31),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z5087 u127 127),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6558,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7647,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z301,(R (R (R Z4047 u14 14) u78 78) u127 127),Z301,Z301⟩,⟨Z1116,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1116,Z1116⟩,⟨Z2040,Z6906,Z2040,Z2040⟩,Z2946⟩,⟨⟨Z514,(R (R (R Z4758 u14 14) u78 78) u106 106),Z514,Z514⟩,⟨Z1311,Z5970,Z1311,Z1311⟩,⟨Z2245,(R Z7119 u31 31),Z2245,Z2245⟩,Z3386⟩,⟨⟨(R Z728 u31 31),(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u96 Z1582 96),Z6254,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7344 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3894 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z973 4),Z5260,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6634,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2757 53),(R Z7794 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4274 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1155 u31 31),(R (R Z5585 u124 124) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2102 57),Z6935,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4783 u14 14) u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1363 u31 31),Z6046,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2321,Z7191,Z2321,Z2321⟩,Z3465⟩,⟨⟨Z746,(R (R Z4889 u14 14) u78 78),Z746,Z746⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6316 u31 31),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2609,Z7428,Z2609,Z2609⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3988 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z5388 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6749,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1181,(R (R Z5781 u106 106) u126 126),Z1181,Z1181⟩,⟨Z2190,Z6979,Z2190,Z2190⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),Z6122,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2418,Z7231,Z2418,Z2418⟩,Z3506⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4926,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1736,Z6410,Z1736,Z1736⟩,⟨Z2661,(R Z7458 u31 31),Z2661,Z2661⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,(R Z5016 u106 106),Z891,Z891⟩,⟨Z1813,(R Z6498 u31 31),Z1813,Z1813⟩,⟨(R Z2715 u120 120),Z7594,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,(R (R (R Z5471 u91 91) u106 106) u126 126),Z1087,Z1087⟩,⟨Z2016,(R Z6853 u31 31),Z2016,Z2016⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4741 u14 14) u78 78) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5861 u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z7070,Z2232,Z2232⟩,Z3353⟩,⟨⟨Z651,(R (R Z4851 u14 14) u78 78),Z651,Z651⟩,⟨Z1505,Z6202,Z1505,Z1505⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7297,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R (R Z5155 u106 106) u126 126),Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z6578 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7655 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z306,(R Z4150 u106 106),Z306,Z306⟩,⟨Z1125,(R Z5542 u106 106),Z1125,Z1125⟩,⟨(R (R Z2056 u38 38) u48 48),Z6911,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u57 Z2950 57)⟩,⟨⟨Z520,(R (R (R Z4765 u14 14) u78 78) u124 124),Z520,Z520⟩,⟨Z1330,Z5986,Z1330,Z1330⟩,⟨(R Z2264 u48 48),(R Z7142 u31 31),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3415⟩,⟨⟨Z732,(R (R Z4870 u14 14) u78 78),Z732,Z732⟩,⟨(R u96 Z1635 96),Z6282,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2576,(R Z7365 u31 31),Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3976 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z5277,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z6654,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7835,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4294,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,Z5719,Z1163,Z1163⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨(R Z2345 u110 110),Z7196,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3471⟩,⟨⟨Z751,(R (R (R Z4893 u14 14) u78 78) u127 127),Z751,Z751⟩,⟨(R u1 Z1663 1),Z6330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7438,Z2623,Z2623⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1018,Z5403,Z1018,Z1018⟩,⟨Z1981,(R Z6770 u31 31),Z1981,Z1981⟩,(R u117 Z2848 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4584 u106 106) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,(R Z5792 u120 120),Z1192,Z1192⟩,⟨Z2196,Z6990,Z2196,Z2196⟩,(R Z3232 u64 64)⟩,⟨⟨Z615,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z615,Z615⟩,⟨(R Z1469 u31 31),Z6138,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2423 u48 48),Z7236,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3536⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4951 u127 127),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u102 Z1750 102),Z6426,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,Z7480,Z2666,Z2666⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4971,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6455,Z1782,Z1782⟩,⟨Z2672,(R Z7513 u31 31),Z2672,Z2672⟩⟩,⟨⟨Z175,(R (R Z4008 u14 14) u78 78),Z175,Z175⟩,⟨(R u53 Z1038 53),(R (R Z5417 u126 126) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2000,Z6790,Z2000,Z2000⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),(R (R Z5814 u124 124) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2214,(R Z7004 u31 31),Z2214,Z2214⟩,Z3317⟩,⟨⟨Z638,(R (R (R Z4816 u14 14) u78 78) u106 106),Z638,Z638⟩,⟨Z1475,Z6162,Z1475,Z1475⟩,⟨(R u112 Z2434 112),Z7246,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z903,Z5042,Z903,Z903⟩,⟨(R u4 Z1825 4),Z6510,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7634 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z4040 u14 14) u78 78) u124 124),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1099,(R Z5494 u91 91),Z1099,Z1099⟩,⟨Z2025,(R Z6892 u31 31),Z2025,Z2025⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4747 u14 14) u78 78) u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1288,(R (R Z5867 u124 124) u127 127),Z1288,Z1288⟩,⟨Z2237,Z7080,Z2237,Z2237⟩,Z3373⟩,⟨⟨Z710,(R (R (R Z4857 u14 14) u78 78) u126 126),Z710,Z710⟩,⟨(R (R Z1526 u14 14) u32 32),Z6222,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7304,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z956,(R Z5207 u127 127),Z956,Z956⟩,⟨(R u68 Z1862 68),(R Z6594 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z7675,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z327,(R Z4194 u91 91),Z327,Z327⟩,⟨Z1132,(R Z5557 u126 126),Z1132,Z1132⟩,⟨(R u112 (R u102 Z2067 102) 112),Z6921,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z541,(R (R Z4773 u14 14) u78 78),Z541,Z541⟩,⟨Z1337,Z6006,Z1337,Z1337⟩,⟨(R u112 Z2275 112),Z7177,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3424⟩,⟨⟨Z738,(R (R (R Z4875 u14 14) u78 78) u127 127),Z738,Z738⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6301,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2599,Z7408,Z2599,Z2599⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3981 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z5305 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1954 102),Z6714,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4330 u91 91) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1174,(R Z5753 u106 106),Z1174,Z1174⟩,⟨(R u46 Z2141 46),Z6960,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1404,Z6082,Z1404,Z1404⟩,⟨Z2401,Z7216,Z2401,Z2401⟩,Z3491⟩,⟨⟨Z756,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z756,Z756⟩,⟨(R u65 Z1700 65),(R Z6366 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7447,Z2645,Z2645⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z5004,Z869,Z869⟩,⟨Z1790,Z6466,Z1790,Z1790⟩,⟨Z2680,Z7550,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4013 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R Z5454 u91 91) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2004,Z6819,Z2004,Z2004⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4732 u126 126) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1219 96),(R (R Z5833 u120 120) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,Z7038,Z2221,Z2221⟩,Z3325⟩,⟨⟨Z644,(R (R Z4821 u14 14) u78 78),Z644,Z644⟩,⟨Z1487,Z6182,Z1487,Z1487⟩,⟨Z2442,(R Z7259 u31 31),Z2442,Z2442⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z913,(R (R Z5054 u124 124) u126 126),Z913,Z913⟩,⟨(R u4 Z1833 4),Z6538,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z7644,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,(R (R (R Z4044 u14 14) u78 78) u126 126),Z281,Z281⟩,⟨Z1113,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1113,Z1113⟩,⟨Z2029,Z6902,Z2029,Z2029⟩,(R u121 Z2943 121)⟩,⟨⟨Z493,(R (R Z4752 u14 14) u78 78),Z493,Z493⟩,⟨Z1302,Z5958,Z1302,Z1302⟩,⟨Z2241,Z7107,Z2241,Z2241⟩,Z3382⟩,⟨⟨Z718,(R (R (R Z4862 u14 14) u78 78) u106 106),Z718,Z718⟩,⟨(R u96 Z1537 96),Z6242,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7337,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z5220 u91 91) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),Z6618,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z7738 u31 31),Z2753,Z2753⟩⟩,⟨⟨Z332,(R Z4248 u126 126),Z332,Z332⟩,⟨(R Z1151 u31 31),(R Z5576 u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3001 57)⟩,⟨⟨Z546,(R (R (R Z4780 u14 14) u78 78) u120 120),Z546,Z546⟩,⟨Z1343,Z6029,Z1343,Z1343⟩,⟨(R u46 Z2297 46),Z7182,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3430⟩,⟨⟨Z743,(R (R (R Z4880 u14 14) u78 78) u124 124),Z743,Z743⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6313 u31 31),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2606,Z7423,Z2606,Z2606⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3985 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z5312 u126 126) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1969 102),Z6728,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z367 68),(R Z4350 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,(R Z5774 u106 106),Z1178,Z1178⟩,⟨(R u46 Z2154 46),(R Z6973 u31 31),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1417 u32 32),Z6110,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2415,Z7228,Z2415,Z2415⟩,Z3500⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1726,Z6394,Z1726,Z1726⟩,⟨Z2649,(R Z7454 u31 31),Z2649,Z2649⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5011 u127 127),Z887,Z887⟩,⟨Z1803,Z6482,Z1803,Z1803⟩,⟨Z2696,Z7576,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4018 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R Z5465 u91 91) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z6836,Z2010,Z2010⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5856 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z7050,Z2225,Z2225⟩,Z3341⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4825 u14 14) u78 78) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1498,Z6194,Z1498,Z1498⟩,⟨(R u112 Z2487 112),Z7284,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z922,(R (R Z5100 u91 91) u126 126),Z922,Z922⟩,⟨(R u4 Z1838 4),Z6562,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7649,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z302,(R (R (R Z4048 u14 14) u78 78) u127 127),Z302,Z302⟩,⟨Z1119,(R Z5532 u106 106),Z1119,Z1119⟩,⟨(R (R Z2051 u38 38) u48 48),Z6907,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R u57 Z2947 57)⟩,⟨⟨Z515,(R (R Z4759 u14 14) u78 78),Z515,Z515⟩,⟨Z1316,Z5974,Z1316,Z1316⟩,⟨Z2250,Z7120,Z2250,Z2250⟩,Z3390⟩,⟨⟨(R Z729 u31 31),(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u96 Z1587 96),(R Z6258 u31 31),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7353 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z3973 u14 14) u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),(R Z5266 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6642,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2758 53),Z7818,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4278,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,(R (R Z5586 u126 126) u127 127),Z1158,Z1158⟩,⟨(R u121 Z2121 121),Z6936,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1364 u31 31),Z6050,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2336,Z7192,Z2336,Z2336⟩,Z3467⟩,⟨⟨Z748,(R (R (R Z4890 u14 14) u78 78) u120 120),Z748,Z748⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6318,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2610,Z7429,Z2610,Z2610⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R Z5393 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6755 u31 31),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z378 68),(R Z4566 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,(R (R (R Z5784 u106 106) u120 120) u126 126),Z1182,Z1182⟩,⟨Z2191,(R Z6983 u31 31),Z2191,Z2191⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),Z6126,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2419,Z7232,Z2419,Z2419⟩,Z3528⟩,⟨⟨(R u96 Z790 96),Z4929,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1738 u38 38),(R Z6414 u31 31),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2662,(R Z7459 u31 31),Z2662,Z2662⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R (R Z5019 u106 106) u126 126),Z895,Z895⟩,⟨Z1814,(R Z6500 u31 31),Z1814,Z1814⟩,⟨(R Z2716 u124 124),(R Z7599 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z225,(R (R (R Z4036 u14 14) u78 78) u120 120),Z225,Z225⟩,⟨Z1088,(R Z5473 u91 91),Z1088,Z1088⟩,⟨Z2020,Z6884,Z2020,Z2020⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z4742 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5862 u126 126) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z7071,Z2233,Z2233⟩,Z3355⟩,⟨⟨Z705,(R (R Z4853 u14 14) u78 78),Z705,Z705⟩,⟨Z1507,Z6206,Z1507,Z1507⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7298 u31 31),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R Z5163 u126 126),Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z6581 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z7657 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z307,(R Z4178 u124 124),Z307,Z307⟩,⟨Z1126,(R Z5543 u106 106),Z1126,Z1126⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6912,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,(R u57 Z2951 57)⟩,⟨⟨Z523,(R (R (R Z4766 u14 14) u78 78) u126 126),Z523,Z523⟩,⟨Z1331,Z5990,Z1331,Z1331⟩,⟨Z2266,Z7156,Z2266,Z2266⟩,Z3417⟩,⟨⟨Z733,(R (R Z4871 u14 14) u78 78),Z733,Z733⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6286,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2579,(R Z7367 u31 31),Z2579,Z2579⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3977 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z5283 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6666,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z346 4),(R Z4298 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1165,(R Z5723 u126 126),Z1165,Z1165⟩,⟨(R u121 Z2128 121),Z6941,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4790 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,(R Z6066 u31 31),Z1396,Z1396⟩,⟨(R Z2346 u110 110),Z7197,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3472⟩,⟨⟨Z752,(R (R (R Z4894 u14 14) u78 78) u120 120),Z752,Z752⟩,⟨(R u1 Z1666 1),Z6342,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,Z7439,Z2634,Z2634⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3993 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R Z5407 u127 127),Z1023,Z1023⟩,⟨Z1982,Z6776,Z1982,Z1982⟩,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z4614 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R Z5794 u126 126),Z1198,Z1198⟩,⟨Z2198,(R Z6992 u31 31),Z2198,Z2198⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z618,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z618,Z618⟩,⟨(R Z1470 u31 31),Z6142,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2428 112),(R Z7239 u31 31),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3539⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R (R Z4956 u91 91) u106 106),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R Z1762 u106 106),Z6438,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z7501,Z2667,Z2667⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26079 ok26079)
