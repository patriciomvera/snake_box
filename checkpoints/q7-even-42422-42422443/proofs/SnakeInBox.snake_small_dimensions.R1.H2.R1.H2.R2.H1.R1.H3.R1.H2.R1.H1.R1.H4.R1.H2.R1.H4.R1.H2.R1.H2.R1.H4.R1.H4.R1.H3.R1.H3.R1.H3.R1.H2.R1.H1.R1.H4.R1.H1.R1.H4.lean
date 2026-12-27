import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 105014166282391) (lf 1035953265466703900) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228243487) (lf 1135033565236215908) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 675621314274443284) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7379454317793767374980) (lf 138549068546053) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1384489) (lf 1008908582655574060) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 1130506871300915232) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 7969840199041750106134) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 927853682350473292) (lf 11879456909) (lf 11879456909)) (node (lf 34637904994343) (lf 1008926174976098350) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 5534689831825006821388) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072827) (lf 846764697184600096) (lf 2072827) (lf 2072827))) (node (node (lf 50031738724379) (lf 86867055984668) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 927853679062138956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 7231979437793722482700) (lf 123709622509769) (lf 123709622509769)) (node (lf 3457327) (lf 990893079400251448) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 123705863954577) (lf 6863008537417445982238) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015844192414) (lf 1130488178395004942) (lf 105015844192414) (lf 105015844192414)) (node (lf 1908841) (lf 7969714097152671875092) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 1026915281966759980) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637749925) (lf 963864884029325356) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1130506872374657072) (lf 5973352521) (lf 5973352521)) (node (lf 130857723297968) (lf 7305631313796454940698) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1220629) (lf 123159127826510) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 7896134305132256542774) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396576851988690042896) (lf 7010438364923710062604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 8117315080136474017828) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 95663149137948) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 1135026966555738188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 8117540246923703418892) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227975) (lf 990896377800818750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 122887) (lf 100064618266652) (lf 122887) (lf 122887)) (node (lf 10773096719422698307588) (lf 8043708244528061857822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 3825606689) (lf 1022424877485293588) (lf 3825606689) (lf 3825606689)) (node (lf 811051) (lf 8117423157731438084116) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 918834384642424837) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 138553498894380) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1022438074309378108) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 7231979445490303877146) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 981902375437156438) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686289) (lf 7600977394952135344186) (lf 11879686289) (lf 11879686289)) (node (lf 64327672078421) (lf 6789122472035066576908) (lf 64327672078421) (lf 64327672078421)) (node (lf 3211543) (lf 891803991993270310) (lf 3211543) (lf 3211543))) (node (node (lf 51129237020685) (lf 963872580610506780) (lf 51129237020685) (lf 51129237020685)) (node (lf 11584834534455803985946) (lf 1135026966689955918) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160135155916) (lf 675618015739559950) (lf 123160135155916) (lf 123160135155916)) (node (lf 3375445) (lf 120952588042320) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014184452) (lf 126450682527749) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 1026943870946803742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 1130491477735243802) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 6493974572352735019030) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574514024582) (lf 963872583899070522) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460059277) (lf 1008918478394589230) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 1022438074980466758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986667575) (lf 8560027928508030550048) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 126458870415365) (lf 3825475609) (lf 3825475609)) (node (lf 12685041829) (lf 138550948036666) (lf 12685041829) (lf 12685041829)) (node (lf 119311441748167) (lf 7010555458514021908492) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 891809489551409200) (lf 3227941) (lf 3227941))) (node (node (lf 52231030448159) (lf 138552290164764) (lf 52231030448159) (lf 52231030448159)) (node (lf 4094124061) (lf 1008926177660452950) (lf 4094124061) (lf 4094124061)) (node (lf 123709823844512) (lf 846754801579950094) (lf 123709823844512) (lf 123709823844512)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 105014032031887) (lf 8043555122140730982430) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 1022420478901846028) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062975421309026468) (lf 6936669407425293664276) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812062219) (lf 819749699107340332) (lf 1812062219) (lf 1812062219)) (node (lf 7046766631) (lf 918828887621337132) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 1022425977802244128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909391) (lf 8117423158830949711894) (lf 909391) (lf 909391))) (node (node (lf 1812111379) (lf 981896877879017548) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 1135033561612337198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 6493920523659648335884) (lf 52232104501263) (lf 52232104501263)) (node (lf 139105000063196) (lf 7969849211738563002400) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 102815008776331) (lf 1035914782559158300) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015777091751) (lf 8486430127586663841868) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 855760901323079692) (lf 14564384921) (lf 14564384921)) (node (lf 3277113) (lf 855787289602146364) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 123156108132496) (lf 1008908581716049950) (lf 123156108132496) (lf 123156108132496)) (node (lf 4228358193) (lf 1022424877082640398) (lf 4228358193) (lf 4228358193)) (node (lf 15638257893) (lf 8117306064141126238228) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 138550008184837) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 138550008512556) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1022435874480783408) (lf 14564270279) (lf 14564270279)) (node (lf 15839592624) (lf 720660609083113498) (lf 15839592624) (lf 15839592624))) (node (node (lf 10182981044251920580612) (lf 138552290615374) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781442908838841073806) (lf 123157516812342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 7969669056758351577100) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7010609514903689986084) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 1026916379263352860) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416639145) (lf 1135033563625603148) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820175514) (lf 5682263785514463297550) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3440973) (lf 990896377935134782) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 5637373957) (lf 1171591) (lf 1171591)) (node (lf 15369281699) (lf 1135020366398865438) (lf 15369281699) (lf 15369281699)) (node (lf 11806195463340117327904) (lf 124804502634516) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1941731) (lf 891794096388620308) (lf 1941731) (lf 1941731))) (node (node (lf 87420906365067) (lf 981884783251111990) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055082509) (lf 1008906383766503470) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1130524465500487742) (lf 13893197963) (lf 13893197963)) (node (lf 2056371) (lf 8117450182627737239578) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 138552827101189) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499315) (lf 1008918479199895610) (lf 1499315) (lf 1499315)) (node (lf 102762974708232082422267924) (lf 720652911562194956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326231) (lf 6936804530807277813808) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663780156267462668) (lf 1035930175722176540) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559979) (lf 1135032464248176718) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553499295948) (lf 8117261024846317568014) (lf 138553499295948) (lf 138553499295948)) (lf 3490133))) (node (node (node (lf 1384583) (lf 16912523292) (lf 1384583) (lf 1384583)) (node (lf 127004935774371) (lf 1135032461026951198) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026930679425286276) (lf 1130507970409906202) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 8117288050842128351254) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 123157785665594) (lf 3288473615) (lf 3288473615)) (node (lf 130304812916909) (lf 8043708253324154880046) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 127558583386192) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 6789194540624220913696) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 16913268871) (lf 10805780631) (lf 10805780631)) (node (lf 12684927125) (lf 8486466146488078221370) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415255) (lf 8117360102938608271372) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 972874282844225584) (lf 3227943) (lf 3227943))) (node (node (lf 34636696870927) (lf 126450682986524) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 1035951073959657558) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 882783597659455502) (lf 827491) (lf 827491)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 855771900802187406) (lf 1135001674700914718) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228309039) (lf 1130522263121756172) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798886) (lf 7969687075554907602964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 927836090164428844) (lf 13624254603) (lf 13624254603)) (node (lf 3825606697) (lf 8412634126500250615852) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1130524463487221792) (lf 1646665) (lf 1646665)) (node (lf 1958095) (lf 972859989193064470) (lf 1958095) (lf 1958095))) (node (node (lf 12013707411) (lf 1026932874152804428) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155303) (lf 8043618185729653817398) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 7231790286609372577804) (lf 131405532684431) (lf 131405532684431)) (node (lf 778303) (lf 882793493264105504) (lf 778303) (lf 778303))) (node (node (lf 120409073868939) (lf 963864884028997660) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015642841239) (lf 123158993207372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 882782499087351820) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 8117540273311982485564) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 16912539653) (lf 106501) (lf 106501)) (node (lf 2617548835) (lf 918821191039942686) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 1022438071222370318) (lf 4228259873) (lf 4228259873)) (node (lf 1908965) (lf 792714904586289172) (lf 1908965) (lf 1908965))) (node (node (lf 112711552868493) (lf 95666437783598) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 8486466138791496826924) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1022424879901212728) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 6936768489915630878746) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 119855693643860) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 8486466144289054965814) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 6493947545257412608012) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 8117360117232259432486) (lf 3162383) (lf 3162383))) (node (node (lf 51131384569883) (lf 918834384642424860) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416639129) (lf 138552290213966) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 666610816484802574) (lf 51133398294605) (lf 51133398294605)) (node (lf 3440975) (lf 107758448410692) (lf 3440975) (lf 3440975)))) (node (node (node (lf 139269) (lf 117656804573212) (lf 139269) (lf 139269)) (node (lf 8412490009117514285188) (lf 138549068988446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1130507970141470742) (lf 13624713411) (lf 13624713411)) (node (lf 1958115) (lf 972858889681436692) (lf 1958115) (lf 1958115))) (node (node (lf 96217938911371) (lf 138550679355397) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 837765193840148526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1022425980218163268) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 84668704227354) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1253401) (lf 1026940568519524357) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 8043708259921224646714) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 6493992581253686394892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522845) (lf 7010609521500759752752) (lf 3522845) (lf 3522845))) (node (node (lf 18144022454287) (lf 123158993141788) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 138552827101268) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 7231844330904412749838) (lf 6376087631) (lf 6376087631)) (lf 3178841))) (node (node (node (lf 1384581) (lf 783713205641134110) (lf 1384581) (lf 1384581)) (node (lf 100617059360931) (lf 1008901985585709100) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687899719) (lf 1022438072027676698) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941709) (lf 792716003158392854) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 1035930177802911802) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 963865983540953134) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 138003474006108) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577798329) (lf 792721501656055840) (lf 16577798329) (lf 16577798329))) (node (node (lf 12416393365) (lf 138553767026788) (lf 12416393365) (lf 12416393365)) (node (lf 103366039732372) (lf 8486484160886587736122) (lf 103366039732372) (lf 103366039732372)) (node (lf 9076770979996205891734) (lf 828739302619283468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391789) (lf 846777891324133432) (lf 3391789) (lf 3391789))) (node (node (lf 52228882882575) (lf 1026938369496236060) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 1026943874973335642) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 990869989521752078) (lf 1859779) (lf 1859779)) (lf 3506533)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 2214846493) (lf 7895990176750040891422) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309471) (lf 137998105296908) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 981879282806915077) (lf 11476885643) (lf 11476885643)) (node (lf 12416524455) (lf 1008919577772015660) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1130507971215212582) (lf 7047028807) (lf 7047028807)) (node (lf 16040714415) (lf 6789122479731647971354) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 113258623828046) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 918834385179476022) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776862350) (lf 5682272791614206427148) (lf 130855776862350) (lf 130855776862350)) (node (lf 3449251) (lf 990879885126402080) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 819750793317302300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7010591510958326464662) (lf 1008923977966075980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 891789698342109196) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 7969876249829001691198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 94567060045852) (lf 1155205) (lf 1155205)) (node (lf 12013854883) (lf 8486421095098641645598) (lf 12013854883) (lf 12013854883)) (node (lf 499769) (lf 1022405086275698708) (lf 499769) (lf 499769)) (node (lf 893003) (lf 7010609506107596963860) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452195) (lf 8486484153190006341676) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1130507972691607612) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 828747000140202010) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 126450682986501) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702701) (lf 1035951071812173878) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 7969687071156861091852) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 8117414160427787976742) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477261) (lf 123157516566556) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399003) (lf 1135024767666667598) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890977997) (lf 7010438366023221690382) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211601) (lf 108857960038470) (lf 3211601) (lf 3211601)))) (node (node (node (lf 335889) (lf 15033475100) (lf 335889) (lf 335889)) (node (lf 56628540153895) (lf 8486466131094915432478) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161633475) (lf 1022438071759241238) (lf 14161633475) (lf 14161633475)) (node (lf 1859787) (lf 7010456384819777716246) (lf 1859787) (lf 1859787))) (node (node (lf 6420178585566483398790) (lf 918836587625283642) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511147) (lf 1135009372356165678) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 124807723860036) (lf 51132727140365) (lf 51132727140365)) (node (lf 974935) (lf 8560280126788628873242) (lf 974935) (lf 974935))) (node (node (lf 5972893719) (lf 138553095921754) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 963872580610719802) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 8117315066942334484492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244321) (lf 882802289357127728) (lf 3244321) (lf 3244321))) (node (node (lf 34636831121431) (lf 963883575726948380) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224218816401005428890) (lf 125359358771284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376054815) (lf 792711606051405838) (lf 6376054815) (lf 6376054815)) (lf 3342681))) (node (node (node (lf 1646737) (lf 86870478979102) (lf 1646737) (lf 1646737)) (node (lf 8486285992611741450374) (lf 1008906383632285740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 1022413883174158368) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676909) (lf 8117396137233185439766) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 138550948438074) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 8043744282121173909550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 7010402336126691033100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16510681272) (lf 8117396142730743578656) (lf 16510681272) (lf 16510681272))) (node (node (lf 14564139161) (lf 783713199668314140) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 138553499009082) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603545) (lf 7010609501709550452748) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522861) (lf 882806687403638840) (lf 3522861) (lf 3522861))) (node (node (lf 88521357615255) (lf 138553095569436) (lf 88521357615255) (lf 88521357615255)) (node (lf 516155) (lf 1135033564565127258) (lf 516155) (lf 516155)) (node (lf 107598678076773038304280644) (lf 5903633724897170210836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 105014166282383) (lf 138553766739996) (lf 105014166282383) (lf 105014166282383)) (node (lf 516143) (lf 1022398488668962828) (lf 516143) (lf 516143)) (node (lf 128108474179749) (lf 5903651739295679725588) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 138549069389854) (lf 1138699) (lf 1138699)) (node (lf 2751782949) (lf 8412553061706957799468) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1022421579755667488) (lf 127008023044291) (lf 127008023044291)) (node (lf 909415) (lf 8117414151631694954518) (lf 909415) (lf 909415))) (node (node (lf 11879587985) (lf 112155823800325) (lf 11879587985) (lf 11879587985)) (node (lf 26941189316623) (lf 1135026964542472238) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 5682263784414951669772) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056411) (lf 7231979448788838760480) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 963857187447488540) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855638) (lf 7896134317226884448332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 855760900383555596) (lf 15101272279) (lf 15101272279)) (node (lf 3424567) (lf 7231979464182001549372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 88521290481808) (lf 7896026205547059920926) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015844126878) (lf 1022405085873045518) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621353597059530792) (lf 8117288049742616723476) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 42333143965709) (lf 1026915282100977708) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589993) (lf 981879282807242796) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 1130507971886301232) (lf 7047094345) (lf 7047094345)) (node (lf 130857723297968) (lf 720660608143589402) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 46731190542357) (lf 123159127842894) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 8043708257722201391158) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 7231799293808627335180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227913) (lf 7231916400593078714404) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 963865983540641820) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653868811560468630) (lf 1035951073288568908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 972854491634925580) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260743) (lf 104459913527358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 102263507337244) (lf 188423) (lf 188423)) (node (lf 10773348921001831055364) (lf 1008919576832491550) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 466993) (lf 1022435872601735188) (lf 466993) (lf 466993)) (node (lf 614443) (lf 855765299369590804) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 918834388467810358) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6862972516324592599178) (lf 1135032461966475308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1130524465366270012) (lf 13758980235) (lf 13758980235)) (node (lf 2023603) (lf 855768596964950042) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 981902375571374166) (lf 118208171532435) (lf 118208171532435)) (node (lf 797232803100295312) (lf 918836584202731578) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 6936696424625011425292) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 990883183661285414) (lf 3227927) (lf 3227927))) (node (node (lf 51131384569877) (lf 981886979388424220) (lf 51131384569877) (lf 51131384569877)) (node (lf 11584825526706189451290) (lf 1026943874168029262) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 138553499295962) (lf 5903651735997144842254) (lf 138553499295962) (lf 138553499295962)) (lf 3391829))) (node (node (node (lf 1106053) (lf 126452763508764) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1035951070201561118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 1022420479841370138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 6936696430122569564182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 981886982274367546) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 1135019267960963118) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 124807858077766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023655) (lf 7010510433512864399392) (lf 2023655) (lf 2023655))) (node (node (lf 5972959257) (lf 126458870669414) (lf 5972959257) (lf 5972959257)) (node (lf 12685090981) (lf 8043744288718243676218) (lf 12685090981) (lf 12685090981)) (node (lf 119311441748119) (lf 7231916387398939181068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309861) (lf 972874282441506864) (lf 3309861) (lf 3309861))) (node (node (lf 17044242358287) (lf 117653516222492) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 8486484176279750525014) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101296800) (lf 8117423154432903200782) (lf 15101296800) (lf 15101296800)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 105014031999119) (lf 1008900885134540830) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341815) (lf 1022421578413490188) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 837764092583575557) (lf 9597722763) (lf 9597722763)) (node (lf 3288670245) (lf 7896125292435443646508) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 124805307826208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909359) (lf 855766398881218582) (lf 909359) (lf 909359))) (node (node (lf 1812127763) (lf 123158993608780) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169870) (lf 7600896327959819272246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 6789068428839538032652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139105000063164) (lf 8117423164328507850784) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 120407194820747) (lf 138549068546076) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015777091735) (lf 1135020369485873228) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 882782498147827724) (lf 15101272265) (lf 15101272265)) (node (lf 3309881) (lf 7969885255928744820796) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 1008894837821472912) (lf 8486340030305348829214) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228325425) (lf 1022425976594284558) (lf 4228325425) (lf 4228325425)) (node (lf 1908967) (lf 8117315071340380995604) (lf 1908967) (lf 1908967))) (node (node (lf 81000834017446539126980612) (lf 138550008913964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 8043744281021662281772) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1130524464560963632) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 8117306067439661121562) (lf 958547) (lf 958547))) (node (node (lf 10182981046451145187332) (lf 138552290631758) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781505959783715651726) (lf 138550679601206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 8117243009348296425484) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 8117414159328276348964) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069845) (lf 1035923578652311580) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416639129) (lf 963883575726997582) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 5903624714399380570126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457357) (lf 1044939574134685758) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 8926167068) (lf 1237127) (lf 1237127)) (node (lf 11611218085) (lf 963857187447930910) (lf 11611218085) (lf 11611218085)) (node (lf 1597507) (lf 1022401787874983958) (lf 1597507) (lf 1597507)) (node (lf 2056429) (lf 990873288056635412) (lf 2056429) (lf 2056429))) (node (node (lf 96216999387275) (lf 123157517213750) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538393350157) (lf 1135007173332877358) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 104460249186366) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 882790195668746266) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 138552827486294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1532083) (lf 8486421110491804434490) (lf 1532083) (lf 1532083)) (node (lf 102762974726246480931749908) (lf 7969714092754625363980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3375389) (lf 7010591507102250238000) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 138550947823644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105016045559963) (lf 1135033563759820878) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 693632414249074702) (lf 52232909938767) (lf 52232909938767)) (lf 3424599))) (node (node (node (lf 1646727) (lf 16911663111) (lf 1646727) (lf 1646727)) (node (lf 100617059377319) (lf 1135033560538595358) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 1022424877887946778) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315497005) (lf 720658410059857942) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 130304007577741) (lf 1008919577906233390) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 1022438076188426328) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781943) (lf 6936768493214165762080) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 1035953265466703877) (lf 12416393367) (lf 12416393367)) (node (lf 103366442500260) (lf 1135024766324490298) (lf 103366442500260) (lf 103366442500260)) (node (lf 1108004270019068102) (lf 792710506539778060) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260711) (lf 990888681353740336) (lf 3260711) (lf 3260711))) (node (node (lf 52228882915343) (lf 16912121884) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 138553499238486) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 882783598598979598) (lf 843875) (lf 843875)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 6862972508620426952734) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228309023) (lf 1022438071088152588) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563297027211302) (lf 8117261028144852451348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 94563637493765) (lf 10403045515) (lf 10403045515)) (node (lf 7046897705) (lf 1135019267826745388) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 124805307940896) (lf 4899528773) (lf 4899528773)) (node (lf 1958063) (lf 990874387702579222) (lf 1958063) (lf 1958063))) (node (node (lf 14161191059) (lf 1035940073407561804) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 1008908583326662710) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855776895174) (lf 7969660049559096819724) (lf 130855776895174) (lf 130855776895174)) (node (lf 1720439936224313406) (lf 8117450185926272122912) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 837756402512576650) (lf 123156845395996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642742935) (lf 1035940071327039564) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 891789697402585100) (lf 52233044189211) (lf 52233044189211)) (node (lf 3473723) (lf 972880879913992252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 86870478536732) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 7896125284738862252062) (lf 11208532131) (lf 11208532131)) (node (lf 516145) (lf 124804099981326) (lf 516145) (lf 516145)) (node (lf 1908937) (lf 7969822183543728963604) (lf 1908937) (lf 1908937))) (node (node (lf 774698310208405636) (lf 981880385204600878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234467) (lf 1135024765384966188) (lf 11611234467) (lf 11611234467)) (node (lf 1044953874296258756) (lf 1130524465097834552) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 974899) (lf 8117360110635189665818) (lf 974899) (lf 974899))) (node (node (lf 47830836371475) (lf 15033475156) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719405) (lf 1135024766056054838) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 6789095450437302304780) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 792724800190939174) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 927841584031383580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515689) (lf 8043744299713359953998) (lf 1515689) (lf 1515689)) (node (lf 51133398294557) (lf 5682272792713718054926) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457359) (lf 972885277960503364) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204805) (lf 119852807454725) (lf 204805) (lf 204805)) (node (lf 1368103) (lf 8043744273325080887326) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 1022424877619511318) (lf 14161584323) (lf 14161584323)) (node (lf 2056431) (lf 990873288190951444) (lf 2056431) (lf 2056431))) (node (node (lf 113810124955787) (lf 138550680002614) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 7896044228741662457902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 124807723745348) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852564565) (lf 8117540254620284813338) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910037) (lf 1026940570734198874) (lf 1677910037) (lf 1677910037)) (node (lf 12282388643) (lf 1008919578711539770) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 8117306059743079727116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490079) (lf 8117414165925346115632) (lf 3490079) (lf 3490079))) (node (node (lf 34636831121435) (lf 1035940071326973980) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 123159932780628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909873183) (lf 8117288046444081840142) (lf 52232909873183) (lf 52232909873183)) (lf 3211609))) (node (node (node (lf 1646725) (lf 837756401169678366) (lf 1646725) (lf 1646725)) (node (lf 127005338427555) (lf 8412499018511429255212) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687883331) (lf 1130524463084568602) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941677) (lf 8117360108436166410262) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 1035930175722176519) (lf 3288604689) (lf 3288604689)) (node (lf 130304812884109) (lf 981880382318870574) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 5460875833932270125068) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577667257) (lf 6936804522011184791584) (lf 16577667257) (lf 16577667257))) (node (node (lf 14563877013) (lf 138553900974085) (lf 14563877013) (lf 14563877013)) (node (lf 103366442385556) (lf 1135026965347778618) (lf 103366442385556) (lf 103366442385556)) (node (lf 1108004270018969750) (lf 7969822179145682452492) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3440941) (lf 8117423177522647384120) (lf 3440941) (lf 3440941))) (node (node (lf 52231030431767) (lf 1035945568885194780) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341815) (lf 1035951074228093018) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 972855591146553358) (lf 1859747) (lf 1859747)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 1008901984646184990) (lf 2214830097) (lf 2214830097)) (node (lf 105015911243935) (lf 1022398488803180558) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394310) (lf 6936696429023057936404) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 981879285692973100) (lf 13624369291) (lf 13624369291)) (node (lf 15637749927) (lf 8412643133699505373228) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1022424878693253158) (lf 5436416069) (lf 5436416069)) (node (lf 16040927409) (lf 6936696432321592819738) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013756563) (lf 963883575726948357) (lf 12013756563) (lf 12013756563)) (node (lf 105015105904807) (lf 8043699250522946633782) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071970524325265550) (lf 5903633720499123699724) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3514795) (lf 87967239110688) (lf 3514795) (lf 3514795))) (node (node (lf 981886983751221386) (lf 837765192095219740) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925158) (lf 1135024767532449868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 972854491232206860) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375425) (lf 8117450202418946539582) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 95666437472284) (lf 1220741) (lf 1220741)) (node (lf 12013887651) (lf 1135019266887221278) (lf 12013887651) (lf 12013887651)) (node (lf 4094042145) (lf 1022413882368851988) (lf 4094042145) (lf 4094042145)) (node (lf 892971) (lf 7969840197942238478356) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 138550142418949) (lf 1171471) (lf 1171471)) (node (lf 12550791339) (lf 1135026964408254508) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 1022424880169648188) (lf 6107553867) (lf 6107553867)) (node (lf 13651122103079349665842) (lf 7010609509406131847194) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517546404981246148614) (lf 126452763508820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702697) (lf 138553498976310) (lf 11879702697) (lf 11879702697)) (node (lf 981902380672499858) (lf 8117261023746805940236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227925) (lf 8117423167627042734118) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521677) (lf 138550679355420) (lf 51129505521677) (lf 51129505521677)) (node (lf 32439015923739) (lf 1008926177123582030) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 7231799294908138962958) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244369) (lf 972886377472131142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598033) (lf 15033491484) (lf 598033) (lf 598033)) (node (lf 56628003266595) (lf 1135024764445442078) (lf 56628003266595) (lf 56628003266595)) (node (lf 8338874188302428700867) (lf 124804636852246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 7231817313704694988822) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 927843786880041018) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 7600977388355065577518) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 1044959921273897028) (lf 51132458639373) (lf 51132458639373)) (node (lf 974903) (lf 6125057710773940551712) (lf 974903) (lf 974903))) (node (node (lf 2214797333) (lf 138553095938138) (lf 2214797333) (lf 2214797333)) (node (lf 12685090995) (lf 981886979388637242) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038939215151126) (lf 747674510265991180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 7969876242132420296752) (lf 3277089) (lf 3277089))) (node (node (lf 52229017165847) (lf 981897974504865820) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227823600260169882) (lf 126458870415444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6375989279) (lf 828740403070435342) (lf 6375989279) (lf 6375989279)) (lf 3359067))) (node (node (node (lf 1384601) (lf 963857190736281630) (lf 1384601) (lf 1384601)) (node (lf 8486322021408760414342) (lf 8412535047308448284716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393167559) (lf 1022418281220735008) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484301) (lf 828744801116946454) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 138550947823623) (lf 10805715087) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 1008923975952810030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 7969633027961332547596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16510550200) (lf 828750298675085344) (lf 16510550200) (lf 16510550200))) (node (node (lf 1269787) (lf 819741997224149020) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 8486529196882861523002) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 7231970430594467725324) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3359023) (lf 8117450199120411656248) (lf 3359023) (lf 3359023))) (node (node (lf 88521357615247) (lf 125359358771228) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309039) (lf 1035953273654001764) (lf 4228309039) (lf 4228309039)) (node (lf 107598678058756990325784612) (lf 6493929535256949604372) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3506535))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 87421577519247) (lf 138553900974108) (lf 87421577519247) (lf 87421577519247)) (node (lf 516127) (lf 1022401787203895308) (lf 516127) (lf 516127)) (node (lf 1062977070778040516) (lf 6493947549655459119124) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1006739467) (lf 138549069406238) (lf 1006739467) (lf 1006739467)) (node (lf 3288670247) (lf 8486340038001930223660) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1130507970812559392) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 846759199626461206) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 112159112200268) (lf 1204243) (lf 1204243)) (node (lf 34637904994319) (lf 138553498910766) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 5903624713299868942348) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056379) (lf 7305766425083811184672) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 981871586225405980) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 8043708269816829296716) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509721) (lf 7969849200743446724620) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178809) (lf 7969849227131725791292) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 1008906382692761630) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015575691422) (lf 1022413881966198798) (lf 105015575691422) (lf 105015575691422)) (node (lf 1621353596925313064) (lf 720657310548230164) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 42334217805837) (lf 1035922479140667397) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815465) (lf 123156845723692) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 15973843120) (lf 7969714100451206758426) (lf 15973843120) (lf 15973843120))) (node (node (lf 10182728842672787832836) (lf 1026933971449659397) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010555477762724118670) (lf 1008919578443104310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513254010252492816) (lf 7305586270103599759372) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3260681) (lf 8117360116132747804708) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521691) (lf 981880382318559260) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 138553499156556) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 8560262104693537964044) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3342663) (lf 8117540274411494113342) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 112159246352412) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 8412643126002923978782) (lf 11611185315) (lf 11611185315)) (node (lf 466977) (lf 1022438071625023508) (lf 466977) (lf 466977)) (node (lf 13355938164704931299370) (lf 8117450179329202356244) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81605370723237347941498886) (lf 927841587856785462) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 1135033561478119468) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1022424880303865918) (lf 13893198019) (lf 13893198019)) (node (lf 2056419) (lf 8117423161029972967450) (lf 2056419) (lf 2056419))) (node (node (lf 118209782210711) (lf 123159664713814) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 7896125300132025040954) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 7010483400919983849484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277079) (lf 91265773994022) (lf 3277079) (lf 3277079))) (node (node (lf 51131384569869) (lf 123157785034780) (lf 51131384569869) (lf 51131384569869)) (node (lf 11584834533905444192282) (lf 1035951073422786638) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1135030266232520908) (lf 7010456380421731205134) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3424597))) (node (node (node (lf 1187975) (lf 126452897726492) (lf 1187975) (lf 1187975)) (node (lf 88859811120685952419553286) (lf 138553498779678) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 1130506870898262042) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 7010483406417541988374) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 981886982408585274) (lf 1140973581) (lf 1140973581)) (node (lf 97318390243469) (lf 927837186387722286) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 124809334456400) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023639) (lf 8117315077937450762272) (lf 2023639) (lf 2023639))) (node (node (lf 5973155865) (lf 126458870685798) (lf 5973155865) (lf 5973155865)) (node (lf 12685090965) (lf 1008923976758116410) (lf 12685090965) (lf 12685090965)) (node (lf 135804250415303) (lf 792710505600253964) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162407) (lf 990888681219424304) (lf 3162407) (lf 3162407))) (node (node (lf 34636696870935) (lf 119852807913500) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094009373) (lf 1135026967226826838) (lf 4094009373) (lf 4094009373)) (node (lf 15101264032) (lf 855762000834707470) (lf 15101264032) (lf 15101264032)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 720663361889681550) (lf 8412490003615593103390) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 1022424876948422668) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 7305604288900155785236) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 3825541157) (lf 8043699245025388494892) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1022435873407041568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 891795195900248086) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 123158993625164) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155307) (lf 837769591886659638) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644899552838074382) (lf 6936642381429482881036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104999932092) (lf 855771896439357472) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 120409073901723) (lf 783720896249823260) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505339063) (lf 963882476215369804) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272217) (lf 7969876222341210996748) (lf 15101272217) (lf 15101272217)) (node (lf 3359035) (lf 891816086621175868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 94566925828103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123156108083344) (lf 1135009371282423838) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 124804099866638) (lf 4228325409) (lf 4228325409)) (node (lf 15638257865) (lf 792714903646765076) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 837765197128482862) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959791659) (lf 1008923975818592300) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 1130506872911527992) (lf 14564270277) (lf 14564270277)) (node (lf 958515) (lf 8117315074638915878938) (lf 958515) (lf 958515))) (node (node (lf 83572884127876) (lf 117653516222469) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959783715618958) (lf 8043744286519220420662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 675616916227932172) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 8117423166527531106340) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025421) (lf 138550142418972) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515703) (lf 981897974504915022) (lf 1515703) (lf 1515703)) (node (lf 1126020317460381850) (lf 7010429358823966933006) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490125) (lf 891820483728162884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 9060384796) (lf 1368199) (lf 1368199)) (node (lf 15369314469) (lf 981871586225848350) (lf 15369314469) (lf 15369314469)) (node (lf 4765294659) (lf 1130488178931875862) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 81370169344020) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 123157517230134) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124849165) (lf 7527109347266800336942) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 124807321206846) (lf 14698504331) (lf 14698504331)) (node (lf 1859763) (lf 8117459189826991996954) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551489900678) (lf 138552827502678) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466531) (lf 1135019268766269498) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 8117288045344570212364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3440925) (lf 8117396151526836600880) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 112155823800348) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 981902372551442516) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087639) (lf 6936696425724523053070) (lf 6376087639) (lf 6376087639)) (lf 3473751))) (node (node (node (lf 1187973) (lf 16912539676) (lf 1187973) (lf 1187973)) (node (lf 127005338443943) (lf 7895990184446622285868) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878649892996) (lf 137999044706330) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941733) (lf 8117315072439892623382) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 1026922978682372154) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 8486430111093989425198) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 124809066037336) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577650871) (lf 7010555469509138186272) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877015) (lf 138553766739973) (lf 14563877015) (lf 14563877015)) (node (lf 103366442500244) (lf 1008926175781404730) (lf 103366442500244) (lf 103366442500244)) (node (lf 972895731106496662) (lf 7231952416195958210572) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3309863) (lf 7010609525898806263864) (lf 3309863) (lf 3309863))) (node (node (lf 52231030431771) (lf 981902372551442460) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091053) (lf 1135032464785047638) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 8117459183229922230286) (lf 1876195) (lf 1876195)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 7600842271570151194654) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 1130524462145044492) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 693635712783958036) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 94566926155820) (lf 11476787339) (lf 11476787339)) (node (lf 11342766245) (lf 7896134299634698403884) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 137999447474208) (lf 5436416071) (lf 5436416071)) (node (lf 16040911055) (lf 6051252716781923729434) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 138552155930629) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 8486340043499488362550) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 8117234002149041668108) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3162371) (lf 8117459193125526880288) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 1026915279751708700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 135802505322663) (lf 138552155996236) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 7969885229540465754124) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3506491) (lf 990895278423507004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 94560953008133) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 8043699237328807100446) (lf 11476967587) (lf 11476967587)) (node (lf 516129) (lf 137998239514638) (lf 516129) (lf 516129)) (node (lf 1908905) (lf 8117396136133673811988) (lf 1908905) (lf 1908905))) (node (node (lf 918813498284261508) (lf 123156980342830) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550774955) (lf 1008926174841880620) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 124806918553656) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 792718203121172506) (lf 811091) (lf 811091))) (node (node (lf 47832447049751) (lf 15033491540) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 1008926175512969270) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 6936669403027247153164) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 7010591501604692099110) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477269) (lf 100061195714588) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515673) (lf 1008923978100293710) (lf 1515673) (lf 1515673)) (node (lf 51133398229021) (lf 5903633721598635327502) (lf 51133398229021) (lf 51133398229021)) (node (lf 3490127) (lf 990899676470018116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598021) (lf 119855693643804) (lf 598021) (lf 598021)) (node (lf 30239724216359) (lf 1008923974879068190) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729795) (lf 1022425977131155478) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 138550680018998) (lf 113811198697611) (lf 113811198697611)) (node (lf 90673421238059478307602444) (lf 8043618181331607306286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 1022435875822960708) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023543) (lf 972862188216320026) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1035947767908483077) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 8486430117691059191866) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 747674509326467084) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 8117423173124600873008) (lf 3178785) (lf 3178785))) (node (node (lf 52229017165851) (lf 138552155930652) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1035947767908483156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087583) (lf 720654012013346830) (lf 6376087583) (lf 6376087583)) (lf 3227993))) (node (node (node (lf 1253521) (lf 918821194462494750) (lf 1253521) (lf 1253521)) (node (lf 127005875364007) (lf 1135002775152082988) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 124804905287706) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 792716004097916950) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 1035930177937129530) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 123156979941422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 5534662810227242549260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15638143161) (lf 7010591498306157215776) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416458905) (lf 138553901228134) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 1026943872825851962) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 8117396131735627300876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3457325) (lf 855785090578890808) (lf 3457325) (lf 3457325))) (node (node (lf 52231030431759) (lf 138552827101212) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341807) (lf 138553499271258) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 990869989656068110) (lf 1876069) (lf 1876069)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 10625473221738958618640) (lf 8486285987109820284958) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015642808479) (lf 1022399588314824718) (lf 105015642808479) (lf 105015642808479)) (node (lf 9076870068535266394278) (lf 7010483405318030360596) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 981879282806915079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653541) (lf 8486430109994477797420) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1022418282294476848) (lf 5973286981) (lf 5973286981)) (node (lf 15906709681) (lf 7010483408616565243930) (lf 15906709681) (lf 15906709681))) (node (node (lf 14161240211) (lf 963883578881130574) (lf 14161240211) (lf 14161240211)) (node (lf 105015105904783) (lf 1008918478931460150) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523156041) (lf 6493929530858903093260) (lf 44535523156041) (lf 44535523156041)) (node (lf 3383707) (lf 8117540257918819696672) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 918829986595848220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 1008926176989364300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 990868890010124300) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 882809986878046270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 95666571690012) (lf 1351813) (lf 1351813)) (node (lf 8338730055520019054755) (lf 927828390294700062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 499761) (lf 1022420479438716948) (lf 499761) (lf 499761)) (node (lf 909387) (lf 8117414150532183326740) (lf 909387) (lf 909387))) (node (node (lf 25840603750411) (lf 138550143131694) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745452171) (lf 1026943871886327852) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 124807186874428) (lf 13893214411) (lf 13893214411)) (node (lf 2056439) (lf 8117414153830718210074) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279848181766) (lf 16912121861) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702673) (lf 1135032462637563958) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 693631314737446924) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277077) (lf 855775194974240806) (lf 3277077) (lf 3277077))) (node (node (lf 51131384602653) (lf 918836583665713180) (lf 51131384602653) (lf 51131384602653)) (node (lf 11584834534455804051498) (lf 8412697195586731589710) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139103053766861) (lf 7305586271203111387150) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260753) (lf 990900775981645894) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 125351036682245) (lf 598041) (lf 598041)) (node (lf 56628540203047) (lf 1008926173902356510) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 137998776385558) (lf 1613893) (lf 1613893)) (node (lf 2056395) (lf 8117261029244364079126) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 102263507550266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 918829987132964910) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 124807857963078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798679) (lf 7010501426313609642016) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 125359359041636) (lf 3825410069) (lf 3825410069)) (node (lf 12416606373) (lf 123157785247802) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215052822) (lf 6789194529629104635916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178789) (lf 8117450194722365145136) (lf 3178789) (lf 3178789))) (node (node (lf 34636831121423) (lf 123159127375900) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 16913268820) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 7010609502809062080526) (lf 123709890961569) (lf 123709890961569)) (lf 3391835))) (node (node (node (lf 1646745) (lf 981871589245796382) (lf 1646745) (lf 1646745)) (node (lf 8486322024707362447494) (lf 1135007173198659628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127007486189767) (lf 1130504672277626912) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484269) (lf 7010609507207108591638) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 138550948454458) (lf 11879456911) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 8486466139891008454702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 8117206980551277395980) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 135255501242552) (lf 7010609512704666730528) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 32437673631771) (lf 837756396002066460) (lf 32437673631771) (lf 32437673631771)) (node (lf 30239992635415) (lf 1135032462905999418) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854838808) (lf 8117414146134136815628) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3408175) (lf 891813887597920312) (lf 3408175) (lf 3408175))) (node (node (lf 105014166282395) (lf 126458870415388) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228309023) (lf 138553767755876) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076771388835266596) (lf 7010438369321756573716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309929))))) (node (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 105014032031895) (lf 7895981169550786134046) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 1022405085738827788) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070778040484) (lf 6789095454835348815892) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1812045835) (lf 783720902088310828) (lf 1812045835) (lf 1812045835)) (node (lf 3825541159) (lf 1135009372221947948) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1022424878290599968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 7231979443291280621590) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 981896874993221637) (lf 1543675923) (lf 1543675923)) (node (lf 34637770711055) (lf 1135032462100693038) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 6051198665889813790732) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104127525053) (lf 855771895499833376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120407194820755) (lf 123155905757212) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957911) (lf 1008919579919499340) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 8117423153333391573004) (lf 14564384969) (lf 14564384969)) (node (lf 3211577) (lf 8117423179721670639676) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 123156108132504) (lf 1135007172259135518) (lf 123156108132504) (lf 123156108132504)) (node (lf 860289795624386718) (lf 1130507969604599822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638257893) (lf 7231862348601457147924) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 1035922481221517356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881001) (lf 1026915279752036396) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 124806381568048) (lf 13490512069) (lf 13490512069)) (node (lf 15973810352) (lf 8117288053041151606810) (lf 15973810352) (lf 15973810352))) (node (node (lf 83418980732527781374738436) (lf 138552290164741) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 1135020368009478198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513254010118275088) (lf 675616915288408076) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3293449) (lf 8117396144929766834212) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 123156979630108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405154423445192728) (lf 1135032464113958988) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126020867820241050) (lf 990868890144440332) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3375437) (lf 972881979425620030) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 113258757996572) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 8486430102297896402974) (lf 125905692565667) (lf 125905692565667)) (node (lf 401441) (lf 1130524462681915412) (lf 401441) (lf 401441)) (node (lf 1958125) (lf 8117459186528457113620) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590043142) (lf 963870384741597238) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941055131685) (lf 6863008546213539004462) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 1022435875420307518) (lf 14698537163) (lf 14698537163)) (node (lf 2056403) (lf 855768597904474138) (lf 2056403) (lf 2056403))) (node (node (lf 6715326495144419672198) (lf 1026938371710943318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 8043699252721969889338) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 7231844329804901122060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293463) (lf 990883183795601446) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663781805736280076) (lf 1026922976333217820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559987) (lf 138553499172942) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553297944780) (lf 7231817309306648477710) (lf 138553297944780) (lf 138553297944780)) (lf 3473749))) (node (node (node (lf 1253511) (lf 16911663109) (lf 1253511) (lf 1253511)) (node (lf 96218610196643) (lf 8486529181489698734110) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412634141899923931268) (lf 1022421579353014298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693645) (lf 7231844335302459260950) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 123157785649210) (lf 2214731791) (lf 2214731791)) (node (lf 103915728511117) (lf 7896134300734210031662) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 15234482256) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023607) (lf 8560036935707285307424) (lf 2023607) (lf 2023607))) (node (node (lf 10268893333) (lf 16913268869) (lf 10268893333) (lf 10268893333)) (node (lf 12416491669) (lf 8412679170193105797178) (lf 12416491669) (lf 12416491669)) (node (lf 119311441649815) (lf 7969786150348663422988) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211559) (lf 96763332132912) (lf 3211559) (lf 3211559))) (node (node (lf 52228882915351) (lf 15033073692) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 1026943874704900182) (lf 12685107373) (lf 12685107373)) (node (lf 123709823844512) (lf 7305793436785970806798) (lf 123709823844512) (lf 123709823844512)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 8486276979910565527582) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341791) (lf 137998105182220) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 693635711844433940) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 11476770955) (lf 11476770955)) (node (lf 7046766629) (lf 1008918478260371500) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1022438072430329888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 82469680971798) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 1026932871938015237) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510351) (lf 7896044233139708969014) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 7010429357724455305228) (lf 113813078204559) (lf 113813078204559)) (node (lf 1139548160517701820) (lf 8560145022098342395936) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 120409073868947) (lf 819749693805658140) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 981896874993287244) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 8117450174931155845132) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3391803) (lf 103360401899580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 95666437472263) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 7600977379558972555294) (lf 1335331) (lf 1335331)) (node (lf 516153) (lf 1022435872199081998) (lf 516153) (lf 516153)) (node (lf 15638257833) (lf 8117360107336654782484) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 927837189676056622) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959808043) (lf 8412679162496524402732) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 1130507972423172152) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 6789194537325686030362) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 119852807913477) (lf 1237015) (lf 1237015)) (node (lf 8781505959233624260750) (lf 1008923976489680950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 5903651734897633214476) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 855774095462613028) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069837) (lf 837769590141796380) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416639145) (lf 123159127425102) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 8117234003248553295886) (lf 1810525) (lf 1810525)) (node (lf 3539277) (lf 891820484667686980) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 117656670355484) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 123155906199582) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 8117540251321749930004) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 1026920779524898870) (lf 113810124972175) (lf 113810124972175)) (node (lf 90671650296583557193433100) (lf 7600896323561772761134) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8043708269824413548682) (lf 138001460740158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 990876586591518746) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 123159933132890) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466515) (lf 7896134307331279798330) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 720652912501719052) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 828759094768107568) (lf 3490077) (lf 3490077))) (node (node (lf 18144022454295) (lf 963882476215304220) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399583387) (lf 123159664312404) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938719) (lf 7010483402019495477262) (lf 52232909938719) (lf 52232909938719)) (lf 3490135))) (node (node (node (lf 1253509) (lf 774706006386376734) (lf 1253509) (lf 1253509)) (node (lf 127005875314855) (lf 8043564137036567134252) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1130522264061280282) (lf 1630279) (lf 1630279)) (node (lf 2072813) (lf 7231916392896497319958) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 1035930175722176517) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884133) (lf 1135020367472607278) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 124809334472796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577798361) (lf 8117360113933724549152) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805780629) (lf 138553767010404) (lf 10805780629) (lf 10805780629)) (node (lf 101167016476820) (lf 8412697184591615311930) (lf 101167016476820) (lf 101167016476820)) (node (lf 1108004270019068054) (lf 7305739392490930634764) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375405) (lf 8117414170323392626744) (lf 3375405) (lf 3375405))) (node (node (lf 34636696838159) (lf 123159664312348) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198956) (lf 1135033564296691798) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 891790797853736974) (lf 1892579) (lf 1892579)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 783713202218582046) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 124803965763596) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805324288199) (lf 6493974571253223391252) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624270987) (lf 963864887183458348) (lf 13624270987) (lf 13624270987)) (node (lf 11879653543) (lf 8043708252224643252268) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1022424878559035428) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 6493974574551758274586) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 138552156397644) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 1135009372893036598) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855776895118) (lf 666609716973174796) (lf 130855776895118) (lf 130855776895118)) (node (lf 3416479) (lf 891800693458386976) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952621714) (lf 138550008184860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135802505322647) (lf 8043744298613848326220) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625000986) (lf 8117459182130410602508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 94566925828124) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 1008918477320847390) (lf 11476983971) (lf 11476983971)) (node (lf 4094107697) (lf 1022401787740766228) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 828743701605318676) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 123156980359214) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234443) (lf 8412697176895033917484) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 138001058086968) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 8117396139432208695322) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 125353251864660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526737) (lf 1135026965079343158) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 7010609516003201613862) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521685) (lf 981884780365135900) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 8486466157483194499150) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 6936651389728249266190) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178833) (lf 990900775847329862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204817) (lf 119855827861532) (lf 204817) (lf 204817)) (node (lf 56628003282983) (lf 8412679154799943008286) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 6936669408524805292054) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 918836587491065914) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292645) (lf 1008908582789791790) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1022438074846249028) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 990876586725834778) (lf 974951) (lf 974951))) (node (node (lf 3825410071) (lf 138553095569413) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 1135020368277913658) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7969741114352389636108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 855780692532379696) (lf 3211553) (lf 3211553))) (node (node (lf 18144022421519) (lf 113255335444508) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150619963546) (lf 138553095569492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054863) (lf 747675609777618958) (lf 6376054863) (lf 6376054863)) (lf 3277145))) (node (node (node (lf 1384593) (lf 927828393717252126) (lf 1384593) (lf 1384593)) (node (lf 6715398561535624495238) (lf 8043600165833586163756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 137999044821018) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 7010591492808599076886) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 138550947823621) (lf 5436219409) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 138550142730286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 5903597691702104670220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16510681304) (lf 7969822190140798730272) (lf 16510681304) (lf 16510681304))) (node (node (lf 14563942553) (lf 138553901244518) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 1035951072080609338) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 828739303558807564) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 7305793459875714990136) (lf 3506477) (lf 3506477))) (node (node (lf 86441664369572614550798350) (lf 123159932780572) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 1135032465053483098) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 5682272796012252938260) (lf 57731139018789) (lf 57731139018789)) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1135002774212558878) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844192430) (lf 1022401787338113038) (lf 105015844192430) (lf 105015844192430)) (node (lf 9076870067985174806694) (lf 720657309608706068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 123156846125100) (lf 1155085) (lf 1155085)) (node (lf 12416524453) (lf 1135020367338389548) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1130504673351368752) (lf 7047028805) (lf 7047028805)) (node (lf 15973843176) (lf 7231844337501482516506) (lf 15973843176) (lf 15973843176))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 1135019268497834038) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 6789077436038792790028) (lf 44535523155985) (lf 44535523155985)) (node (lf 3178761) (lf 990879885260718112) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 927837185984806940) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 8486484170782192386124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 76972122832908) (lf 121510733439179) (lf 121510733439179)) (node (lf 3342661) (lf 891817186132803646) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 100064484048924) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 7896134291938117009438) (lf 1351717) (lf 1351717)) (node (lf 499745) (lf 1022421578950361108) (lf 499745) (lf 499745)) (node (lf 909355) (lf 846758100114833428) (lf 909355) (lf 909355))) (node (node (lf 43433863667727) (lf 138550143148078) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550758563) (lf 1035951071141085228) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1022435875286089788) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 846761398649716762) (lf 2023651) (lf 2023651))) (node (node (lf 100615985504407) (lf 16912523348) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686313) (lf 1135033562149208118) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 6493974566855176880140) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 8117450189224807006246) (lf 3162391) (lf 3162391))) (node (node (lf 33537050976269) (lf 102260219002908) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455804051482) (lf 8486484171881704013902) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218701) (lf 8117243010447808053262) (lf 139103322218701) (lf 139103322218701)) (node (lf 3342673) (lf 118753564754000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598057) (lf 125353251864604) (lf 598057) (lf 598057)) (node (lf 88858040197222780681601030) (lf 1135026963468730398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042021443) (lf 1022405086678351898) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056363) (lf 693636812295585814) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574581174406) (lf 102263641767994) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 8043699246124900122670) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1022435875957178438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 8117306070738196004896) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 125359359058020) (lf 5972893717) (lf 5972893717)) (node (lf 12416606357) (lf 1035930175722389562) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038389123694614) (lf 6936768482219049484300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195173) (lf 882802290296651824) (lf 3195173) (lf 3195173))) (node (node (lf 52229017165839) (lf 1035941170838618140) (lf 52229017165839) (lf 52229017165839)) (node (lf 4094124077) (lf 138553900974164) (lf 4094124077) (lf 4094124077)) (node (lf 15101296856) (lf 8117414147233648443406) (lf 15101296856) (lf 15101296856)) (lf 3440987))) (node (node (node (lf 1646761) (lf 123155906617374) (lf 1646761) (lf 1646761)) (node (lf 8486322024707295297670) (lf 8043618180232095678508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 1022420480244023328) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906480301) (lf 7305757412386998288406) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 927853678659469317) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1135024765519183918) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 639588119208902668) (lf 1695823) (lf 1695823)) (node (lf 15571026104) (lf 8117414157129253093408) (lf 15571026104) (lf 15571026104))) (node (node (lf 50029859676187) (lf 918821190502694940) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307581975) (lf 1135033562417643578) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549287205720621080) (lf 846753702068322316) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3440943) (lf 990893079265935416) (lf 3440943) (lf 3440943))) (node (node (lf 88521357582479) (lf 16913268764) (lf 88521357582479) (lf 88521357582479)) (node (lf 516151) (lf 138553901973606) (lf 516151) (lf 516151)) (node (lf 130307766132933) (lf 8117243013746342936596) (lf 130307766132933) (lf 130307766132933)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42664b4808101fa42642e88517178d42665bc896907f2020419e8b0506822b0436b86830aee4114389825304ba209459d8817073e0e6c3e5812f21c242645f550e18b1202042c7833d083e108c86fc145073d43760bb90c582060202656c25d19310666329819912e318c434f41999942194c0cc8971054618d43504ca18ca6327e319869e92e3194c4b886a498fb1bd42f2497183324314329896f12e20204081869f0dea43720ccd0c503321af437c86350c6631f46568443088a328486f8c8098fb431435e86f90c6a18cc21e843f0872327c63e90df820625bc4b88080a18b437c31890c4a1bf1af437b81790df143762f28bfca18b0ed435e86fb0b1a2ff20ccd0c50331436612e8705083e436286dc75f0e41436613e8c988e4b018439287d6a1a7434c39150d78a4e43563ea90d3902a1eea868c34101014336329869ea197197c32990270102406e024832e8ec320543b04fc9904e42cc8534bf782f202020ccc70516fa1c0c5fb83dd140606047e485af03322fb41fc87e28333406c3818bf70e0a2df4501818103320fe463441998e062fdc3828b7d1406060480d819914d2175463b419997fa06642c182010bc9406e7e485af0e062fdc3828b7d140606041ee901b032e432c10387e317da06642e147e38db2173429785970fc61fa43ca88290782432631f871283331b1c35e90c8832f06640108196a197406c865870317ee19743298ccf0ba2145c5e450cb8e062fdc36386bd040a333c2e68bfd17da43262c1856ea0371c141fc8b7c9f932ff43818bf70e0a2df450181810ca643245d385b518e63f248658c15203600840cb90cd0bc5433e2e88bb8a0371c0c36486c50d7a1c1480d819b021e311c0d98c91219b07f467887111991432e17386a49f931c0c5fb870516fa280c0c08ba70b6a31cc4b78ac3014a3f2460a50c98cba194c38286a509f2431e17383eea18b1b1435e86310df20d8c30350c386721a4c19550c1878242e42ce50bf8a62115c24350bd87460e6c08a816b029142ee1458240a1731e5c3ce87e48457040c11550b7902e1f2a3dac7e90f69402e0c085b5201542d63ce8796a167202c3fc504d8c8a41343c950b186660c2a857c4850c3541261f99048a15b418433150518bd64142855c0fd01b542a632c86cb0b55429e23a860ea14b19bc38550a3834a06dc70550a1814a1184270509f897a13ca84ec4af01013f1e310869e9f871c147e183d91f8e0d5c1ac906aa1371c940304fc38e0a198415f82c11f851e2e3f3878aa13314bc2ad471d8e3a1dba84bc6710d3d425634986a4a127200c32250918ce6131c83d50698e0a1b3c1ab835920d216b2847c5370059423615d8662a117130c331508981ae145a843c8210fb5421638282c103220f62773c6911dcd420e08a814ea0971c141a8904aa103033c1a1507f854a0d0a82bc70520ad15ce3768145074515b62b986c10ad941f63488512a0f71a4433150798992131401650778bd6184a83ac5ef0d2a1214374861ea0bf12f482f507385360a5430350718bde17cc13c506f8e3a1ffc32248018c8a0c24400881d0ef91c6e38d87e2a0db20743ee506b899a41a6265802c8987130c25f802c8e2f1c5c3ee506780520652832c09b08b204740165063a0a62092830c5f10be600b23d5c80b0f55417e33f8ee6a0bb14b42d88594a0b7035c15d841b0655416637681450739415e0c68fd0a0ab1b3c2ba5053902e1fda828c4750c25413e3fc880b0f994116155840306661c4c8228308a09b202c401504b88320f4a7f9cff30e2541261a383bca08f14ac2ac478190161e02822c7811016209a821c0e101be008403a81488e4b20243925041889e122281fc103045902ce01c82e7016540f639c903b90361d5a81cc5310b4d044608981110da140de1a583d2a06b1a4c05c80b30ce2024415e8662a0670d241ce5031807a0ac411a863104a140be01d81710101408630c84ab204140b61198250a057013c22a84bd090d40a625384f29dcf1c1415a86629dc312f43314edb9db63b9c1418ee09db70a241478edaa04301348105027809a0a640405025856219fc811c4c10cc5408613d802b0915407e0ba8222a03b013c2558080a037064c0cc811d0e061b4280cc2ed2021405e80880b50cfe0bd280ac3cb0325404e07f8222a02300e4059475f90361d7a00ac04d0029403e14a804d046609ea00ac27b002a0202806c04d052e09f2805c3c30d72166a804c7010cea1c2a803c6db08261c4a802c811102e1e427efc7031fbd400e2078fe90fdb3f6c38947198b6e118436980a50bd217f43f687190ee71dcc3d48fd70c861382800c0750b1d3ffe34c851a9ffb061c0c5802c9fa714c43818fd30b5a132c2444ffb90421e3238bc71710453fe60a282149fef1b9437d4229845216b27fac47f00593f5e3358fd69fe73f6c1e04ff186960dc23e0c7db0a5a118438e87c10a893fbe107831504193fb62f686049fd71d0c40a87349fd3103c0be8fe787c63f9615683c09fc712b437b4fe18e0614c47efc4c70b493f763818fd29fb7208c7ecc81d0f1d3f5e05282d29fab1cc440c87b69fa7131c7e8c5310b593f3e3228823103a20027e6c35106ae09ea7e5c1830781207e410881e9f93023405b4fc78b561b3c1ec4fc587ca02940e34fc38b5608a629b85390059089e11380750451) (ReplayFast.packedGroup 6 0xec41d7512d978e3abe2eb8bea9abb11142238d5d03423aba895c6e50ada15bc22b8488a2532f1c2e88bf48bcf43bc2f351279b0e39040d98f0aa24b05dc1165123895212b422d50ef8b1643ba886d10d13aa2e542d98ba0a243067c0d98d3aa23f05b40b586faa23b16342f2511b8d2212f428b51198b1215b21d7c3af0101445e88b81b70376345a88bce530366369a88acd451c3a07047854e499c9a36c42818e489ccf37947d185031f3d0e8e025804d074537466e88e6703c63a7a889cdcb1b62069c67f51119d4e39a40f18dd2a21f006400d8194a21b44342db85b517ad44364f585b113f139167228ec9034e363a885ca65043227fa884c6e7076204fc1ce50ed8d22327a3c6c5eb0d0e1b7c12e86108e3b1c743c64f298ac61bea71dc5ef10211e0e3c888170f060e0a605c6f10d3d1dd6405877492cf069c62f495988ea338a4a5c6910d4124a601d803d1fe123e674b8e17034e34fa28cc6910a3122b61579048902318ac371895890070b6433147f78f36094c19883088f671a44352479b8c561a3c35047978a5e17342cb461390161eca29fc40307f222b229ec4491a86069c74d4449833e06cc69a42fd9c0636ac0f58e2480c7150c87640158892194436686130c5625d4310803f0c0a25bc037806d007600f4038807303320bf43bf88ab2206234c00a86df07fe0dbc37a893f0a7a23e4031886912521e5a29ec6d30cd217a43c783470f1a1e4441088170fd620442fc86bb0a7e14f4621406391a61afc365806f0026018c401841b10d2220c0a38219189e15bc09a894a8f2f00ec01c8507987e302c0d98c8288930bf43bf88ab0d26141c309862b00de01b401e807100e6066422487972206234c00a892911f20fcc1ef83ef1e51112617e877f0d26141c309862b00de01b401d803d00e201cc0cc9103002a1e5c49487f71156440c46988f90f1e1e34410879b07be0fcc10b8039074a112416483ef1af124a6036803b007a0aec1a5832f06de0f6c0fd901e8f2f0bf43bf8507007600f440187f705fa1dfc455910311a6141c40188f90f1e1e4440b88110f1a20843f583df068e184c31589750dbe00fc302896f0cd2188401d81990dea1bc43cb480380de01b420d82228ff3177481f47f787de0dca3cbc93f0bd21b4c2fc86bb0a5214fc29e86d106b638ea283c6130c5625d401f860512de0bf43bf88ab2206234c36f86690d2618842f4803b007a1fdc1b7834b07fe23e4156878f0f261e5c405879d0ff2200c41586830e2643ec322846f096a141c28989288fef1bd44b3478f855a0f7c824477f807200f419c82b105ed0bf6309862b12ea22f43438621007e18144b785e90806440c46986df04ba18443fa87f7103a205c3c7877f22120bf445588d586662352884c8bd00da00e401e807106620d0c18482a9055e0bec1f388f8a20f195c35251058f021e4a802d0050d75259e2f28966a20700ec01e9101869244023bdc8210ef50bf601d8039007a0bdc17e82a9056a0f7447c9049077a234c1a29101875a0dba87fc30f062a0f6a866c06d00e20d0a4acc68f0c39235615583088c27184c494880d8d221a7a309c6130bae259c4a587ff8dca1f2e2c186f68c27259c344803f0c0a25bc2f4869f0d1e1a4c4ba88bd0dae100c3898827104a202c40b87f90f96184c37b85830ffe2352309c6e7101a234c12e861291ab15dc2c1894b127e1b64823480d8dc61b944ba87ff88ea252a3edc6e70df118162f686048f631fdc40b87b08c0b18c4302419983324334310862b11aa25d436b86830e0a23e43818959007200fc2f4865d09ee245c33384b9127e1b4c29684610b6217e43f588210fb61ffc406859b0c8a0eec35d47ef90161fba87ec705062a108a87dc6830c1d1c8e40a872300c143e629290d3a1a6018286dc06121b6090287bc16b010143d61888278a1e7437486286faa1e31f4439fc8190e7d43be2c68080a18b05d4862480f903a203c35d48c58a06231265bc21d196e1d0a876d0eb024e206e3e9873990361ce2875c49d0afd43a60838138a1cb17342e88bb4a1c32eec2eb8be091ab194c46a86a4a1b32fd45d285b117b9433e0b68146a0772fd42e68bea8e5340ec39450cb83360832806c8170f053f2617c836305ed32e640b88110d751f5640a87d48e6320643984cb7902a1d62650cca1219e2f92650c5cd0bae2f0246ad0cd0332328435e8cb70df60ed446a4cad87f20ffc58b48d58c6a18ac35e86fb0c4217a438186c70cba194c46a833d2196020480e83f1062a012c4bb85710a2a1a0c36b90e11f92253246ac6350c561af437d8705075a403446a8cad16fe2b6458b840321b132b680688d50102040c1a08705083e0fe4642843f07de32e246ac705083e25dc45f88d5080632b284cd0b30f25413e36e8559209e183a65bd0cd0dea18ac31a8621033217a465087030cba194c84c858d0b0643848728cb70db2197432987050092013c47e897707f214543418fc98e263f2449550e790361ca2872c94d196f437465b84451929438687085cd0ba225345dc808121c703f428b50e192b62f9404085d701fa145c5e050998e062fd486686f50c5618d431081990bd2328436486bd0cba194c3828b7917fe1a0c36b90990b1205b45f58bdd0b9a14bc36983f90e26209c412880b102e1fe440886110d76094c1a3839f1675)) (q (ReplayFast.packedGroup 6 0x47f63598712a3f70d241b651f986a609e28fbc3ad0df547d61a483ad06d547ce15882f8a3e30ac419551ef8562198a8f6c52d0b2d47ae23085fca3d312ec346850ca3cf0f3436851e5a0f2198a8a5d14b07b1478e37486d08f1b18843c651e183021f8a8efc167028d47761a583d8a3b7093c30351d984ba0c228ebc5eb0dbe32e2099c68d0265475605f868d0615474e16b8372a3a31c8c39a51cf868e0efa8e6c16d0299472e07f84f6a3930a6413e50ad8322063c1e890aca38f05f41df51c586960db28e1c3cb032d47060b48146a37f093c33c8608a37b0fa43874fe587be3f928ddc6990cc546e615a83d2a36f0d2c36850d387b20aec2124523a1a6148a8dac2b5206d46ce0479010a363091417a51af82ea020287dc4c121f546b62da8598a35716e42f151a98e9e071a8d3c6d1234b114c23251a38f3a1eea8d0c6210ded467e34b861aa33b113c243519b8b7e45a28ccc58b0c5a1bda065c2bd01960caa8cbc29b04ed46561ee870aa327407c37f5191844617928c7c6750e11463625484ab0ded462e15d832ea31319d47f6518788c243128c2c09301b1460e37c84b10df5460608a816b028d1fee01484888f6b12ec29787f50ff641b43da87cf0b3a14340f1855ea2ff01843b6825ea2fb0cac19682b904f545ee2ac90b70fbd45e615d83d2a2ef103c3f69154a2eb024c07051738b763f82849c667212543162d890c5208945c62df85e2a2df208c8369044a2db04ec8b5c73f0e3d45a633d8708a2cf024c85551658126036a8b1c64d0e11458608a8192a2bf177437f515d897a144a8adc6dd104e209485990b7100e156431085770dfd17e62fc854522b31f243f851578b821c228a9c67b0b7a1c228a8c6130fc1448633d870aa1ff12e42ca50fb8b72169287ac52d21d312ec2ca50c58a8a1e7c3ef50bd822a051a85dc6210bf1429e29885a4a12711842fc505d855e0f12827c0fd01bd04ce15587c48263113c245400f826204cc007871ea08b12e482e5043808e454a81ac04922a140c62f5904ea01712e48055017874642f27e9c039206908a638182289e530a7481848218072405a40ec6dd214d20663459044902f013c7e947198cd61c62308c5eb0c2120563608f28902706dc890480b8e0a43fa224c1b50891202602190e8900f17ac87d4805809a43d23fec2a321891fce01a90ba8fd3012c82145f98bd217e2092c0330249183e2f5860e848700d41214241806a0902231c03708c502ae01880aa814f00c405340a9806202a209dc043027504e60218138827b010c09e4137808604da094c0330251030602080c0818b010406240c38082030a063c041018d0986022826084c70114131425f808a097a095c033025509960228264824f00cc0934477808e11da3b8c81d0ee11f0e40e87c28f7b20843f9476b90121daa396c8090e591cde40487368f4720243de47a190121e8a3b4c8150ed11d0e40a87428e77205439d479d902a1e823bcc79d0ef11d463ce87508f9f1fa43e747c98fd21f223d6c7e90f591d4e3f487528e9f1fa43a747c59016424a3cfc8170f891e663cc879e8fb31e643ec47bf8f321efa3d2c7990f491f9e3f387fc8edb1f9c3b647638fce1d8a007c819001d1d9640c87648d77204c35d4645900e1912393c8050c89018639380608e431c84030471f8e3e01827f9c40d0d1606041578ff2a2ab17542078183077e1ae41e086430d6618fc38987dd904620743ee859c8bf717a42fd45fd8bd217f28a1c049228544c63399130a24717c489150cf8096433a855c0492155430e33887b283331c040cc50bf809e42fa854c2b12185429638090a48167040405950738bda41ca820c04f2081416e34c905aa107012c8414fd18e063f4281cc703207140de3829036a05b0a5481650218536408280cc08d203109de026827684f3013413c427b809a09ea13fc04d04fd122e027848a891f013c2474489809e1222243c04f090d1236027848c84fb013413e4251807a09427e6c04d1f9916a638185a88b4f1c0c2d343db8e0a0f6a2d6c7030b59169638185a48b571c0c2d5470d8e021c3205bc039016d02d601c80b4847b17cc11e445b8be2116a096c03b0259037602480dc81c30124070461f8bde187a0a4c04b0291052e025814a829f012c0a7414d8096053206fc04901bd036602480d881b7012406d40b9807202e20a3c04b028d181e2f686068c3b17bc30e461b8bde186a233c03f08cd119601f846488d700fc2354469807e11a2236c03f08d90f4e38283d287ab1c141ea43d78e0a0f5a1ecc70507b118262f686088e1f1c04387470b8e021c2a384c7010e11181633686048eff19cc3bf50718e0642a238ac04d20e1003e38a800ea2a7125487c515181b2025404b8662a29f122c2f884570da14536368811f1e91452e32d82c1057e1b448a4c5330a6a00b27a4c65b1e91018e0af803700c53d2632c809d20c13bce7a48ef308863baa7a4c445088e3d228a3c459099e008429d46118d0618428a2c6bf0ded450e04b80daa28301240268328902317bc13a8810a27f44fc2eb85db14b544fe524913d8bb22ee289dc6310ded3cd677184451e6944e65fa85d514c942be37286910bde18ac857512ba25644de027856ca26b1b5c3895133888a3bba898c3410f653bee22184471df544be36b86d917dd0ec610185e4875f) (ReplayFast.packedGroup 6 0x31ee87290e098f3327463d844318f1327622284471939316e6718ced0aaa316a954c3390d414a9e087808d20c14a963f290b5077d25662eb8958a54717345b247258e4a15ea8d1d1a30a414a86323864f06554a7e0b6856702954a762278468a537131c28b52998eae1ce40925297853209ea94ac10120214a4e1a886eb07390f4e1ab82bf07a5465e30f91970c354a4608084f6a51f19c407f84f8a51b012c0248214a51306348349288a51713042dc85a8a513063494383daa0d31b3c83452878cc20afc1608228a50b040c89252838d1e18ac34f52818cde49fe1f4870a8d531aa44d349ad8dce0e72354c98d13591a9e35486470d4d20762f5881ca4fb05a40a4527b82d60532834c5ad099a41a2901c5310ad543161229262a1771b9c38292029357063492149a9898e144a4d2c29d0685268e0a2856c93430d24376839c933b189c347869e9337087c2c285e4933341bc3b7498da33626744d0898d08ba118430289a8931b19bc385919b133a266433583ed1319266633792730b7626942d789a12336267441d883d133217344d186e50b061bec37b86330ba2267c3d987fd0bc9266625c852d1336165486287e10e3615dc3f7882921761b5437186e71356266434183ff0e2542ee4cd913b0dee42ec4d452798442179293bc7ef0fc149d63d687f09fc711b42578fe2a4e719bc3845271895e11b24cdc99b13521b4c4d0499b934e26b433a90090e1216ec4d286310c0a0fa440686071336267c1b186f90dfe1b9437186e7095a268c8ce89ab083e0fe42e884751f3d49be31486fca4db19b4318860706ce1bfa935c3490da149a6156898ca4cf08cc13b52658d860daa931c34b1fe20dac0b8812ca4c31b0437e525f8dce0eb4819525d82e6163a8edc67923b5496e31a80150101496637786d0a4af044478152558296494e08c81170da1494604580f9202202d492380d9097a1a6424c46978d2e0c9a8f7c0fb03f6088a3d2c7a50e3d41562a18107025113f6323865509ed13d627e864d09e93c3e27884e90cc53c161ab82bf07b13c0e0b7812c9dc311a423286771dc11e9639f8765026e097c0e682ff01b11e663d2874888c7118c3cc872e990704dc005825e8bff05d411645f5895612322b0c6470caa13e224cc67f23dd0e8607f912487371264391439986920e6a132c6ed028a41542b940978cfa1c3a02cc3a10d860e6202bc05700b20e9a04ac4911e0e125424d8f051e06113c23282651dda320c783849b1e0604046a280fd1b9e021404b84951e0a17d478480951e1a3c3c2ff85609e1f3c341328eed19063c1c24d8f030202351407e8dcf010a025c2518f0f092a3c142fa8f09012a12f428b86150bfe04c2641cc8304ca3bb404a803f1e0e12542518f051e1e0a9480e524f823602341e6819aa497046c3685249824a0014053426584ca3c3c2518f0699074924781460b821e04b2132c5f504ca3c22301c60308d1025604a8f090beb12847834243811a02d204ac05f092205b40bc8e651dea02546418f07092a126c2518f051e063c3c09884810c32182c771837b08d217d43018edd0462090c13187650eb9321622781310c5211a2641c0951e0e1586248849509363c148ce8f02812b124404a8f07092a126c7828f03089e119204acf07249e12f49248f0300ce01bc6418c85092a3c142b08565089e19c436886912236198c04a823b2495493e9248f030a9e05b473281731c3a041c0bc8ef500ba017c2488f07092a128c7828f0f089e410423486190bea180c7718edd06f608c409d8243249b1d8c3a3524b869e00b2924c49b1e0d185e04280c48bff021402e805b0a9e159c73281f101861cd43a18139101204140968e1c84cb1bd42218ef4812f124427f8c83190a125428e84a109463c147848f0f009e410422784870c2e18542b085671e1a14146e786d104ca492410780e1012e025433185ff08d1492601f809302361db61a6802c84cb321464184951e0a12847848491089e121c2b084a31e1e410430b86d10ace39942a786150c32013c01f805d00be0bfc1328e9d0126046c016822f05724924193876d01fa42ac1528747039a020440481731c39099624a8f0509423c24248844f090e3c342b38e6509463c3c82086191dc6153c305805d00b6017c0bd810b03ce083c09c92470e8e1d046a2876d21ce492413280a904620dec0d68edd1dea0d8c77e5249892212542518f051e1e4104305861904c23b8a923c08b01f2036a922c6cd0d7e0e7a921c4c70b593fd68a4922d0ad6050c7fa5241a0f2486a91fc29f04a10e6e373839aa13b00fc84e523d883e035c210523b8a6215ba91cc5cd1fe548de297852b17ad48d60858136a4670224061523181fa0c5487e9034a45f0e2c0a6462580c21f9c312522da29215ba098c4a7026148ae1188240a4530b941285227862a03f41a1522587120c448e452238c421bfa1ebc2b507ad48461a89210a44303fc05c521f82d2053290ec1250e721d0290dc6950cc548660468194a42f1a2c389521583c6373a909c3e906961c2c32783d8a3d70a3c84d473d8cce47aa396c72d0e79484620b82bb07b5483e25c84e0a41b421c3a5520b823a14ec0128194a41319f41f5870aa3ef1b9c8fb5207822a05228eac40105564752902c3ad23f5480e1a886d0a34315dc8d05201814a13828ffc6430789))) (q (q (ReplayFast.packedGroup 6 0x14629dbc10d029142b6260867121594ed619886a6a76713042d4506b8d9e0d3c83585aca763169c2d48539099a00b29d7c537099616929d6c24504794eae33884c121f61b2c33153a98d22145a9d3d3a31e091fde3fb8e3aa74b0ac433986629dcf19cc2638ee683ef1a2c2ed80bf03ee1c4a9d1c023004e0652007c043001d496e319925aa48317bc920514b8e0a452a856c705215940f60ad903ca63b055c98e47b58ba61ed28a7c04f229d4e0e2529382a6ff125c9bf432d83c60cb265bc10b196d4c060449300a5474a8c5b651778baa45da8c3c6d3230d4b7e1a392dea72f05649cb5391892e4e4216ac0ef05a94c0e0759302a5df0564977535d89964d72394c1550e5132162578c84a3331b8c8cc538b89564e2a9b1c3e926c548ae141922a87330eb41cc481d8d0a20724cec66d1339185e0728616a4530a74914522f82d648ba308c6d70c2120260a98808900f1b5c4034805852e20129cac0f927294be604592f8a4cf0a5493353a182de182a94ec4a725394b2e07c92caa33b129c8ce41998c960662820c4a7208140b601e902ca73f1a6406b832ea5bf0ab420583bc8edb0d3c3b651f38f2a1c6c2cd4bd98932139c17b412782be049a31dc33923e50c2e185866525be2f7231cc5d10b310c2e552866b172219a45ec8bdd231e279c8a98bd320120f742d7830b16ba2f743348bd907d24022185c6390c6e18ec1fc818107821e4c3ca87810e3616642e885d5175e293c88d90c30176035c198830b15e94e7638b871297ef0a8c5fb539b8dc648929ccc171261d4d06232934108d11c7e25080f70e3d4e5e2aa810b02754e5604592470d3203629c9c69923094e462a8850108ed4e3e02181590e454e3603f80790d260d0a9c5c61909114e2634886a3270f193428b53858b0615b29c1c29302ca1c8a9c0c6730d454dfe2a8857ca6fb04049ac537b81fa46127eacfd50a414de600f8468a6ef191c32b82f4a6eb1b942ba537381360264331537189a24c929b7c691097a19c4331536d8452063c01651b78e0a46da9b5c671097a446c9b4d2f1206b03f481a53678d821bea40ac56d0dca20542b54feb82de088a196d2ff02163faa192c32d0cae0c929b2c6af0c894d8e81b93558c9e1c3a8bcd35509e51d4e1a8917883ef1d4c0fb536181f645923a9c75310514d7e361836c822705bc096860b022616aa9aec025005214dc0c985aaa6b703fc9acc08d20214d5e33882a5213a13ca7ddcdf31f7e140c7dd53558cfe404427a53538d1e186a9a8c6c10ded4d3e0fe85a8a69b27fc2d98bdca69705ac1c58146a693426c9a3c7d70af94d161508372a63b0e9c98e8136a497047492540a9810a02a29a1c07b00ee08b2054c0e501514d0633b8606a67f0b7c331531f8a024c7a99ec07b00ee088a99dc0370936426a99cc4a901014cde25886a6a43b487409b533589624cc2999c54f256504a639c8128a0ab054c82a4feb9fd604da998c17725ed4cbe33986a4a5334a6410e532d895e11a2995c4ab09154ca607f80b4a64f03fc8085325889e129c2325323895a163a990c0f109ae02a298fc49508ed32de0aa81cf196e04e298ec78b0e8d481e0fc9206a637021407280c2a63318c433686a0a62f494c0a4439187220e5c36853158952121a1c6c08b01f202d21c2c38d070a1b42989c2a120394c4608792ea8737011c1cd40138026006c040401180220064040530f822204b21aec35d0da14c3624a85010a41492687392488e771eec3dc873b21ce049400280a8a6171b94371848aa613076c95953078d2a1872982c08f0122198a981c50503be030a301c4af0c054c060f1830301814bfe0f19232a5fb08248c2483d8ce620f297dc16d240d4be607c9010a5ef00e407f8080812f0fb404b52f58cda2032979c50f0a22198a978c30f0632198a977c555027147ae084812485ab0b2405542cf859e18ec16a457b806a056402184a523d5049e093881b0af54bb608a90cea5d705cc096500180f24002974c27925cf008c06c52e5854e0a7c30352e38ce213ea81ec21d207a049a970c089018111262248d03034634324bcc97d081a25e233ec67d25bf0fb43854c6398c606e40d18c04a5bb0bd417d810101694b6e0499060a48b012c026924499d3054c0838136893f127c66d849b19d14b6607c92d781160362631cc630342302296ac087014d4b4e07b80e918594b460b3810d02594b3e01b8035192d127e251849f19a5436e11890daa59b4b340da81a3186d4b3661e819f18c5492639c9248a5934b2460481b318794b260da92c8a57f0e248f84c8b8032019405a4c898d7e1b2c2b586510cb2144c61c8c8b1912323495692bf19254b2e04580dca59306e460152c78e8a04e2962c10900c54b0e3e2879307854b0667781a518e94afe280855117554af60b492bb8402088a95cc1590aa604e4878857aa56f039484d4729834203b404381cf014e1ca410e45238a02148a95ac02101694ace0aa8138a563033c28b52af8786190c2cd45f98cce11842fc52ad990e150c646483d86821a923f3c5ed0be211a2030c7e700c120ee41d883d01014a9e01d92a6a557208c7ec83bea31b463460981b3188946360db81bb1805438635f918c99db175c5214c9d8316061c83049658bb62ed24acc6bf0ca2196436585ef0096012402789650aea146c4a289591245) (ReplayFast.packedGroup 6 0x53967ee89eea5571a240be840f0bb64aac38953b58fde1dd484982d10c424ed2a71d3d1073d53869b98192a9bf4224330832aa9bb02ec19754db9ff61faa346c68d096e41baa6cc0d70425535e33982f6a9ab1b3c1aa84cb0b59534e33982f8a9a3173452a424d849a0dbaa67c0fb01b50d561a98354a99b52b44ff54cb82fa5102a64d3e50d49531e4e8846113f553161ff83f91625530e8eb8790895f182425754c186c21b428ecc2ab06664762a5fcba5297b16dc4ff54bb903e1dbaa3bc5310e0615bc10394771fa152e61618662a76f059c9db54b7890a1ba434a9196a96b0ffc2018ac8a9672b041f289fea3ab0ccc8ea48018bd61a1c12e8800849b093412482789ff310747fc54b18bb22f82a57d2710d3d52b61f08b78a95728dc2308a60a92b52545bc54a9831a4f0a87ac5d121e91a8e7ec86a299db06042d987e292cb25942ec8cec92cb259452a549f8d16527aa53c5bd214d529620e9032a04b1c0c3499024a9471c5c87454a188062b5aa4ed49d0bb617545dd508b8426083c04980dc8747013438286710d26484415d8271030a0e8c845549f8d122baaa4eca5d0ba2290a846c69321194e9634993a4a93712ac2b654998ade15b42998488a92f0a5c1a1536ba6d6430aa4ac3df1581524e0c8818f20c152460c090c0a91f0a9434f480f879e198a351c641101d189e31386a2a82719c4a09548da17247b222bc457090d522e6f18e8903ae3c2aa44c4bd09ed521e2308b74a90b05f474d521d820e054c90e5415a6e65052a41c1bf1a5d5206097855aa8ff0f841ef89929f9712b42364eeb855a0f7c1fb8fca8c1300fc01e8608895f3bac25751878a5a461a94cc19f2531437e37690dea8fb1a4c21253c9848a0bda1d1c6bf06a210649e4818907460614830547b85560ccc1685479a60a02daa3bd06b28eb19643685473894a4d22a38c18d251541ae1a6906a8d6f1db436846418c821adc1de523b8b061b9491d546fa5a2497aa36c6e7075a1bf2a35c34b07b551a62168f4ca8cf16342c1814aa8cb128c3915463834e3532a30c18d2791517e1a593c28c371b8c30d545d8d861bf2a2dc1e31be951660c091be8c3f0134027861ea8af198417b476b84be1dac3a254558ba643d28dfc52d237d10b62168f54a8a70d441ed545184660e7aa27c23304f1138e01b803109c5513621584411e154a66084815b2531512e01980370a954fe60c193f8997317ac65c5449898e16a2a23c4c7211151161a3878f0dc24012a21c1812881416620e9058885b10b4777544187ea0abc1e0543f8a863c72a1ec3e1055a0b441f080a51fca10c40e3543b87e6473aa1cc68f270149d693a942aa86f02946be543587c20fd41579420a867151435dc7c90d7550c62f586850f8950860c09421285f42e41e0542d8a621b42a15c5b1241d0d561aa802c8b3741b47ec859b2853190c1e054278d32131c3315425811a066aa11c46909e950860c091f284eb1bac13a839ea55f421c7fd92aea83f0084096541d83fa088aa0dcd7109aa35b2a0ad24b03354fce296818127e647ca65cc6dd1971423e94590fb0316061c8474bd9869a2f629f9c7df0fca32e485a864107894eb62568464a3e716c49f947b588ea1ed440e51bf8976166a5ecc2b3275919e615884510cfe0ac42f691bf049e2f62228c5ed0cf246fc22894149f9714b40c185b1097247cc7e544af8c1212bc303541987c20f7c4cb5417804a00a40c95415a37e476c257c4af08c9504e25e84f89eff00a40ce4d759efe135c6ba50238ce2408a168c0a50cd60b42a08c07b00ea0d0aa07ce1d034e3512a06ce3d1afa06cc77f540b8cd61f12a04c2a30685501e6e68e6303e23c02a02c1152695500e0df81c11dfd50066e98e6903e23c7a6dbd4011d0a077c6db540183b6075c6f053ff9a9e33dc0f88d1aa7fb05c430553fb856a0d2c1f383d8a36b0f9c8da53f98a5a174c9fbc4bb0b394fd6943906907b113be7178eb3034e35a2273c4e709de198a9f9c52d27d94fc6372856ea7df3adc77c81a11ae94fb625c859aa7d74c1405a52dda5ba023417d53e9897a4222228c4510cc54f9608080b8a7c7191c32a84f2a77711442355355895a11a2893d35507b1434e9f193e5036e449a30ec6e30c39377e6ef8eff03ae3a0a775c24900591d4e20b87529abf357c7755067804a419a1ead0d307a93ac620d93ba9d2f3a5c0d68d3e9abf357c0d08eb0a7cf01e403e8222a24f4f940d58e96a22b449c88a81b70376343a9f2ce05034a385a9f1ceef1c5e067c75953e19c6a3adc0d38d74a7bf013c241802ca7bb05b40a453db8206088a34bc2750d2d4f66025804904254f5e22c853aa1570c9c855832ea0e741cc13d53d586ae4e8c1ed53d384e20c92770c4c51dc14f468398278880310041fd83fd143d1006513840115954f3e27a84f9007e130a9e6c07b053204b41b753cba50e41a41ed5077a16641da80bc351242214c40c88537202e09c401653c986a210641ed53c78672416a9e2c6710d2212f488d851325f24a7427b50898d3242229e1c2bb08360f6a9e0c4bd0ce2446c97c84f8a01712e432287c5216a1f84805474f8f261e543ba874f05a2111c0e353bf811a02da9dec34b277a043c7f8923f06d94ef61a5926304a201ec14f812d06d946c615991b0961b0fe41ff8b0ca7770aec81b53b9819e)) (q (ReplayFast.packedGroup 6 0x84c394826504e209ac39d922d134615bc04c847b0d9e0cac3fe839c8e7705dc04084a90a31099620e82650ae64e7c23f82bd06a91ca606b86990206537a243c5830bbe1ca45bf93250b7615b42438b71028a08040ff8b55162a17441ff8e668e532d2c2ef872916aa2dfc2dd8b7116be27242db90f50fc21fbc30286e516f61bdc31090928e53177c110899b11e223d4243847b01021ca42e38fdd0e57131c0fd93a88e531a44337948f2a35121e2b681ff0a3111b601180270335119e14190da87371d0c3b48c828257021406041258da2492c2d0819a802f111c21a843f088a3d5c7ba8f892aa611b40e6801700f2038c08080fd1b123e8c6f2808506ca390c0ad821d0eaa1d5c39890e7018602a499084ff1cce13447ce844f08ce410200bc21727b20734aa982a31f4603d400b8fa70bca058c10e87570e720d94721839b025604942a181071f3a3a2c01f90f68737058c7d181cd01ea08741b28e430eae1ce409581252532150c0838ec71f3a3a2c10284a70a32399c4ee4017aaaa05e47d180f5042e4f640e69553054600cc0ad821d0eaa1d643ad87310e52005caab8f9d0936121c25884a91f563e7c1cd828f06c63cba243c0110102037401e83131e5e3cf414180452135005e9ec81cd1bca084c3958e670952159c0408017090d1cae06380c305fe021439d83428e531d6c3d187550e6205e47d181cd054613fc3948de50a32030c2548085010200e46c4472989fe555c7ce849b0a4911b621a84471eae10fc7c484451eea556caa983651c861cac03e807502d605e47458fa7020e018c7ce8729282211b4349810702b6333c6668ee1043a40f43aa936b0e7e4c949778f9e9dc3333c66681d7039e37947639165061e3b84978446d8ce219b42364729886a11147ba84471eae10fc7c4955b0e5605ac74582c505ce36243948ec705d2554c1b28e43020e05e403e8ccf199a3f1c19c898b01be075c6f24fc79f4e018c7ce83eb032e505c8a984648e770b9c6c440df81fa40d434880de8e5710d42228f75087e3e241b28e430e5619f421a8fa3087e3e242238f5705ce36240ad84451eea554c15182172ac23e7401f89ff10da0d0487785e48e5710d421f8f89088a3dd42238f5706c63cbc1ad955306ca390c0ad8fc700f2040407e8d891f46558c8218fab1f461cac25086f51f4d1cae8218fab1f4600cc6678ccd0e560a0c79e86f10da2114c87c85250e7613448d250f989fe4e2c733472b9bca01047d1872321f21cac27f8e670152410422784d108cf267423350439bca02140208fa300660a3c251872321f21cac733932101524dc47ce4fc786c63cbc1ad82a32aa60d94721815b0066333c66683431fa61a4c6c490431bca0104042955f2aca3eac1478fc70c9e19b4197955d1f46409c251872321f21cac7339321094e3e72ab2d09d1f46558e7ce956189ae126c39d8526aabf012c41981d71d15557601f885f0bee3e72821cccf199a0c4c1878f3d008a0a0caae92f122863e8c27f92f320863e7aaaec66f0d3a0fbc7d58fa307b6128c8b284ff21f1556e07a8fa2aab305340a386e524a5555e256803f009203f45fb5553aaa655561b28e42aaa7067c0d98ec71b125546173937ca07b041c10e903d0eaa150c39f8f9d02724bbc2a7919d1f3d553e1ac83daaa9b424c23092748ee702943358772a3770aec8dd554b8a5e172c874554980fa08b2907c5b5241d551e33886a4aa8b12e43e2508d8e0a4232aa1c70124d551ee1f2947aa80706cca0153d5857e4f52a13c703284d408e3819022a60303a498046278cda189aa89c6d92a251cf6369873ca91319c4a4450938da6424aaa0d01d010254fe02485188f4b01143d25117a22e3c7c71281c11a9d0e061a38381115919e634983390cf154f6349867306721a92a9dc66f0b761c22546c67d151949a615792688ac313e427a8561097e4cb484b53578ce21a7c9ab86a4aa7327d42db8b9a8c1319d430451c7a44208427ffc0d71ffd10261a38409238d54de15783bcaa6b0ce420f55338c424e02a8ec3e12a3954c62278466a3ff3f6483691fea55319cc34992a8aa5f1724a24540b8d12502a313c68f0c4d479634891e4a3ff47fc2ce552d8bd2199c34582af0f8954aea9581c5037a3512a95cf0b0372361aa94c17b2485549e33984c70d221ecc4068513067e4072a92c41f042145be8b78712a94754542e894a2aa4717645f2552185621a4c19c83268c7b42d441587950e3614bc2e687130c7a1672a8fc693065154760c091ceaa3719bc3d952018cd648029f6c5b527d95466a798792aa2f1a4484b54598b665162a8ac6890ba21c4a8b1d1630b51544e34485d70e2554462638fdd26f64ea2a19c68b2865543e1588328aa1b193432a86a0a35346a43ca54338d122bba8f1c5e908c250ca241c5310e061ba48f184830ad5542e15a8342aa131a4c34f550782fe17548f651e38bde478aa82c18114b9540e348936aaa030d2c1b8810f24c5120e1a6906b09063ff28f1c53123c553fe1f192de870309743c8900d070153f6296852b17c153ee0138192a9f301dca7bc0cd22f941de929814e8f9b41dc3e654f58a6216b481c84c10b911a36157868ca9e70ab4a0554a78982529aa05c4b7281553c614d827ca9df0fa481b864f24fd53b63348726a9d74dcc0cd54e9a05a0e7aa73c08d2651) (ReplayFast.packedGroup 6 0x3342073c0e701da30a4606820b062a022c07180d884bf097c2228c8684bf0e943b2825f06ee33141bd8c5302064af23b2c6cd28aa0db212fcc4102ba0a1c64b823104be1d943c283a68007334c1438045074e1e143c4876504be000c118909b192e127c24a803d053a407466852bba5763312ac0c37506f60ddc6298cc502d208040a3557f858a48aaab4c2ed25f11da604592948ec3022c0594263a8aa556c65d82c50372029a005cc2901ca027c02081cd001655f4ac0820703fa314c66c8c87020e055462087610e6a1da4131956919351d86042930319a5098e018876104c655fc65842638e861afc36686c50bde0a1c1bd82630e4604f4248854f08e2453c6685581820a31ac084810b1882314c01d804b1e9155fe1b28cbb06ce325c166922aaad355f4082809f0bde17cc026827b252e55a40388cb1194a3d240fe8441190d55f6662957b8e223362abcc3ff158d09fe2f785f305fe0c1c13f8c9a989f313c0e781d1183955de024804d065d202e40583eeaad317bc2f9829704f5406eab4804d0ca2196c20d901b2ad31b34ab4557581f63faa627cc4f03c6308aab9c03b0be617c4049810f005955c60bb87f8aadf0a6c13d52978bde17cc94b556d8aaa4d22ab5c48919a155a665493c2a55b4ab461c4ca9830a06248304c3b987632a2ab3c447190d55960b580132695558e08185feaac30a9c35f90f32aa5557e080955d802240424b3c967186f06cc0d08c36aab717b42f9942c997b303426c8cd29813302465d84d71979312e6258c1f03ae317aaabc29b04f1259e4b38c38996b32d42228c92aaab0ca421155538ca2192435254ed8d7e1bea868c5ed0be600f414e90d104a1537e2f785f10ace122aa6ec1690445525e32886490d41523e32886490d3d51d60698516987730ec2a18ca4a29b1afc36586cd0d8a08040fe914ca07b17bc2f8903ca8ab17b42f982e3285b0a7412853878ca2196c211832901f6088a96dc11525b5462608194088ee31dc43be48fd880623b636b94a291d3191c9c348e5883223860a2925e91b718cc31a808091b323f4474804f003e012403585770b06466c28c88df11c2236423288db0bae54ec4729045230e1f8447690b323121884314881d01453ef67e08df50a063ef2a14c691009e012425e8514a103422484053f98952144a9d8d3af1ffa4ec29fbc62b0c354c4e01e9312a1630aac858539f8096013c2ba50c5a0c21c0c3688537218a00b20fbc41503ed4e7605a80b90ce64c128efc10d23bd4ce60279338a3530f8c05291a91fcd4e2e10392eca6ef094ca6e51ad897246b2184c687061118f636c863ca6e318fc16851518976552c8a8850ca6c306cc6bc51ff83a237921c0c687055e0e021e2c5cd0a5e18f48ff83c5104643229abc52f27ed0e061848443070149d636c85d90e25483636e90508d6f1c0c32c84cd0d6d480638194750b59410e29b85390c9a410a8fec6df070144161fc85cd0db214bc1f081810b3a18f4a1444078bd20ab4a764309880e22b412e9105061147a61508250a32f4c140594fc589723f128b9c4bf0c452006155833310013f162da8599241a3f12828c68520a145c6265845a8c7312ec31c5161811a00b287cc68b08061c4a82ec70328591fb635c86b1081a1fb482e50f7841e024c10950db807a00ec1b750ad86d64e641b85043899a130425748f3855a5082233c04508cd174e05f94550ba623ca81ec4ab091140d6343860e8c7719cc31d5005846a0b0a7ffc6711ff313042dc84f29f8f0b6c94a4f9b81fa0c4ca4b4ee183f64d82666cccd149a17345254ccd8baa17645e64c8388fe144a5bfc6890d162b3a5bdc4b72a592dde33f84f296e31a4c5b4c3392a8d2d7e2e385de96ab150c71c4b4ba1724fe24b8c69125351f1633993770d49137634484b70f8a1e4c41391fd0779018625c85b10a5a199c23085e912e241148c387e10fbe1fbc3d587c50f3e424c27084dd0d06152c14784a301e2057c0304b158c42425a542c46124ea1cf23e6c12f04a61f342af4a2b868e401482447b58dba1ed24e4c481232d268e3499022933713042d648f58d3a198a479c7e10c2647a2477c033006e1532311c6712119129685685c884d717349ce8796838f1b9489d40a381462dfa091c6310d4d028e9398b770b5e23d45af88f311de16fc2dd89c916962dc429690450fc21f7c3f787ab0f3e071c5bd86d308c2199c8c38971212650ac2a5828f094a028c091806180c2188a0e3cb5f11ea41143f2875104d628ac0bf900907ba08640e380a507da2a124b8d04524ee1cf247ac26b14562ddc2ec85db0baa2da45aa917316e123c604991608eb7144c3abc4a909151cee0498192890f19b44b8447b898e3ffa135cb7716fe121c5af826b16d211ec5b885cd23361c245a585af097241144e487e10f561cec33e920115091d561b186fe8e771174230860516f5121e3378b7e88f72ddc5bf826b16d2454c2dd8b4b275e463c4e48b7b16be11ac2db84611f6a175c3888b551f36131c9a785e284d72ddc2c186e504d644ec5bd426b96fe2d7c5bb826b233619f43378b4b13922a1438484b70cce11842db80a50b7613845b887a70ba2421c822432b8572509a135c26b16ee2d545bf911b019e1a4425e88f50b7e45c410f935684d72ddc24382658b06179204cc1450dda1a6406b841d1ff2)))) (q (q (q (ReplayFast.packedGroup 6 0x1149688c40801708746438cd319b20114620803b021e4c4466a816301ce03b43e887310e7e002c02592db20c230a40419302801733540b18cd9018e0114620810f0d7e1b2c629856f256604f44a28a5506ea02a4ab9800a843b334c66c804518821afc32886590d9617bc2f8816f044e08b40e6807901f60874614851718d61414244826119a215d462985571769002e0058c0c84c3334c66c8045188200ec328865900964b6c0fc8c290a2e1414521421d808a310435f86cb0d9a05ec900821c84bf042c3fc8138848303ec112423182de03fc116421d8cb2192478185c30b82008433e84f723964042076ccd319b2011462084a10afa1fe4073810d18a5039e66c8045188200ec32886590bde17c42a787f90aa2314c668804b276e123ca3a9060818f0114620803b03b6077c6298c2900964b6a054c5f30be200e48b0405d88863292022c04500ba321a022c045196217bc2f980a9194a01142218cb0814f021c07780a68153000c64d88052af9017602284451961016e18a92fc808b017465295672afa05d402e80c7024202a4022806d00ca03fc07d914d181a069c0df8c6b19760f2c9c3404582ea031c64d805d194a0a1402d875f01ce01140768033283a088c63582010406314c614815323a24c02054c17500ba329402d875f018e326c07390e70152303407f8ca51936334c32886590cb6088c1018c290652336428b83030a0a267a0a6c0ff027705d4a0e40a98152029c96a808518d630a40fe80d981f6407a054c5ed0be60b14164923f192d017602d875f018e326c07380ed21ce00cc02e8c2901b23034042813b190e05d4081957d029a02a40538cbd058a335caad9189192e0bfc1418785207e073410085dd0256314c66a938f0e6905360ba81a7283a31aa09dc05d18520364606808500b61d7c0638c9b01ce011407690e70066056c13181b3192e0a0c3918759043a077466281cd0f120744629940518d5036602e8c290546016c3af80c71936039c02280ed0066194432d85ed0be648a40808c97050603641739551068631ac17f832f011204ec643815b03a21c8c39a80c0827705d4111822d2442106c8cd83ee81b317cc2f6922902421b341b8405d818e326c02d875f01ce053464b828301da0364643815b046204ec64b828301fa0a8c1a1922705fe33141ff805c829b0124151805b21ce17b42f9803d04a248a41b182c5181a32ec0df924925aa054c63592db18a5036607e82a300b61d7c0638c9b01ce03b464b8231050603641a19227198a1e1401981fb03fe03446358c530212054c1bf87a481b3036464d413b858a0902073ccd30bda17cc07b80eb01e232946148c0d24521da406cd57f192d031e0768cd305321c5406380f701d632941898c28818f031c94b838f18a6054c1c48cc504be00cc84d874504fe4892063c2990e2a0bfc94b8389198a0e3c62985ed0be603643a2873701ce32941898c2903de04ac0638c0d09fe140c9148cd1192e40f41478cda81cf4a5c1c48cc50516325c1b184291975016e3a0805b01b34a5c1c7838906ea314c0738cc480b704840198c9b008a0364629815300b603b43908cd301e2303436685ed0be603dc0758ca5185248a43b0837081db127c66940e799d207cc66c40d982761ccc0b5957b198a03b49228ca50c2e039c606814d1852082c18a80d90042051a073c7332af633140769245194a039c24880730c2e05ac0258c9b008a1d9c01985ed0be648a464b82310506098446d8cdb0c1a33442548cd519a6057c8718720829b1cccabd8cc501da491465280e7092205ac09d8c9b008a00cc072812b039a05342c38cd502be45fa073c617054605ac025956501020734100820b0072321c6148c0d01ce04aa30bc5ef0be201e407e81011852334c606861709fe140cab552458662554a076d57b198a05ac09d8c9b008a00cc17f80ed194a0a141818c290416051c01080d901c603ec6438cd302b61c8424fc4a1093e1bd466a40edaaf6331409d82ff084a07340768207190e31ac0739298a44b10cc652517f80b61c82871c0f501e203ac6438c0d185207fc809413b82760e2cabe48c581e21c8202dc283050a0a2464b8ca519b6515402d413b86ea1d046298153020e04ec66c87f98a9e17bc2f885530aae33543ab8cd08f1307343c48c2901fa0c5497e8c6b039e407c6434789839a075c643878582ea4f6a13fc2a30bde17cc13d92250e2a0e3c1898375198a314c61481ef19d1097e022804319360e3c629405b82421f4c65d86cd087e321c0ba810306e24c4c37a8cd119aa4dfc66c40038006040c02d837506f6314c0b4822301db08040ff8cc504fe30a202dd48f054a1afc02d807d00de019c879405b874a194432c805b0092013c9228cd3185214544628cd080b7040c35f86490df6496c3fc87088007097c02d80ed088a321c081816f000503b60a8816102ae321c629810319b21c4495d405d808a325c967823122fd016e02d825f00760a1c02286590cb617b42f9837506f60ddc6298cc5009604348ef90612b0207341058207013a321c6148c6b2452058407392e1259e4742001ccd3074a1b342f685f3000603c40758c0d185248a43b0836a80b70e9435f86f9074a097c0768c5306f6017402d86bf0ca2196437d817319a61254668800321c640f2076c4910d7e1beca6f8cd3092a) (ReplayFast.packedGroup 6 0x1bc036807100e642941ee802f007a0ccc41d8719116100f601d82c5219a00e401e803f1e461dfc6a8402f802a19bc3848061005e0e02030c015007621dc29f402f80760b148668015005e0ccc163882f116a546c2dd88b1115e22cc36985d100c10e0601d82c5219a0054037806d007201c403983811076134e05292812206107c6b04381802a42941ee866f2506134c431928122061b5c4218381107d134e155868b0cd217a401d82c5219a00e401f947b014a1dbc6b1906f09a6359200ac03b117a1a2c20180150ce219cc48b88ab10d251ec3b7877b0d2e235241bc691135120b620682af29211f2e2d990f48f4b16fc2dd89088eff1184052884a8ed713647ac469784a638ec881897504ba234a340c5a3033519ee34793f68c6f14b4a5144078d8619bc315891f0df1086e15d84170d2d00ee01d89290efe00543388681122e1184455806d007200fc43485b707ca02946bd8d8f07de171c1a594a921b6220c80f82191a8d00ee3408039007e182401d8c53233619ec4a7895d0e1214b43bf94890b5e227c3b589210d1212ec874871b080e49fc473403b8c121a043bf866f0e121c2c1ee803b1222242c44785e90da616ec484852d2206230c36d92810f96235a01dd1030cde1c2c1ee87090b5e1dfc304868100de01b401d8039007e18dc2dd822d10b2232c4ae889f014a0ffc23086671a22351c940821b13ae4a6447391cf055a1d3a31bc66f0e1218dc41687a50b811f2e1568a2a8f4b1b94337870b07ba1dfc30486810f96188494087a5106e228444d8889111a1b4c36d83ff068e4fca3d2c6810f4a23244a9885511c6424ca6d94fe8f4b1a0442787a510be23ac1ff88f2909f19ac849954d0fd602947fd883f0f1e210a416c66f0e1216bc3bf86090d02231c4a3889712821b6c1ff86670a5a528c427891d014a2034310954c8c6f19bc3bf86090d0214ac31b88c91136254c2f486d3288a49fc47146378db219bc38485af0efe182434085cd097241143f087ab0c6e20fc44488cf0f1319ac85046378d0241143f290b50fc21eac25c866f0e160f743bf802f07fe45bc31f863720921e24450882d11bb1b4c03047898cde1c242d786090d0249fc42190a111d51a0649f8789126e1dfc44a86690bd219bc384870b07ba24cc8cd86810b762414425893118862372494c03f0c0a25ba450c03f0c0a228248cc6e30c561bda340c6810d121a0c48c893b1c7618ac34f86a70c9a0c4c28b48dd91ba315449448a18efe228262bc6db1455314e33d8039007e314a62ac3e911b9314e26085bd09f5310e156900a9883010c8b64c299c42352c0d38ea4984b07ac0f18e6a981b37540f38db494ab3a7490a8e6493af086442c499fa54a165a4cdce2328c63a9a4a1cf13287e388a48fc35b0e1521ee33f82f690ef0fa449447f99a1a386c0d08e088fa3058471947bf88ea411a3d2c8cf0c12234a3c4c03f0c091dae3b5894e8bf31b4c2fc476b8ba224823b4c3e90ea51d9e376834920b91d8602680490cc21954197475f8eb221ec2eb88768eb317642ed891e8e67013ca9f472f894e54c2390c18506b24f0a38ac03100824ada30bc2db236518362e4899b0b85164e2c98fb10a063eba2c9c5090a0a3eb22b8d34d17e9152e36586590b49127e9698c2501d6329a112c16f04491136226847688531dac09b405b81fa016a1c7c72f0f7e149a164c2a721390a3e4f189e908ea275a141cc71033e311213fcceb036e310a12fc4ff2939011632886590a2d000600086510c92011434f42558a56152a09ec0ff1fd5044e07f8177044504365c585b51781000e0018ce70a06338a076cc5b01da15442a98c5481db337c2ab8c5681cf05a490340c780960454054405d9872323c0e08c06808b17b42f8932c801716bc2ef40038a0a142466e40018002000c2f1800a80070004324865909e6335c0228c4102261c248864001808a31040768c8702de55f4000810d0402051c9a583931962326c001805c80030004635800b01da321c2ee8cd519a6128466c8c530ff2079c0ac825f0e921f642be4001801603b464385dd19aa334c2508cd92afa011462086510cb2043c06381fd01ce30a428b80eb027a314c0f88159000104f60b786bf0d9617bc2f893b70ad6122403c822281db0114620827f18d64c441414001808a31040638c2901da1f4409e873f000204e209ec0410bde17cc3e887d70e621cfc84d813d02720a041ba800504f6030412a8c9a81db03b466a427f99b209fc141c2170bca002a13fc04518824b449758cd318a6008407a87f9196e068c0d08cbb181a111c0598ca484c71afc365804b009e15c2130c3650e1508c6a0f9010843b1924384400b8cb21b2c66c800b19ae169410e8c6b0b2608c460681af13ed08c600586590c9208c4279838c8463011462092d1043a31ac66c8c2903d6002c66b85930cb21b2c2d28a5d043a011462082310419087632c86cb0016169466c804518821afc32880c7043a3034953804b009e4e7c629851b0ff243944a1421d808a3104063809f0cb2192400584fb1852335c66c865119a6145c65e8505170d031e024957281072ab40528b98801733640228c410d7e1b2c3668cd3043a321c07a800b18d648040ea808318a605543fc825f196e1d240d081a30fb2303465d80ed19aa4bac2e18365004219f494a8c788107)) (q (ReplayFast.packedGroup 6 0x1463568541127a20c43078949082225b436980510bf6234c89886730bca1fc42d7880d0f661f2465488db0672255c10f951080a325b43698037006a22a433485fd0fe21f243d6894909fe234c9e285af122a0144271460f8c1e209c3f785fb806a00dc208869112da1b4c39e85fb162a2452307c60f23ee2342307c6830dae20c41ff874d0e2622042e692791196255c5fb88db288e1bfca0486a68a831ab4493860f0dbe25243eb88d10a8225b449e88e7104e2292473c6d30dba00d401b87ef216617f4828866904ba1a9c45483391175150649e8541114b0ffca8945418a5611d436e8827104a208c85990b720da3f64828825d1176476c454878f11ee0d2c2eb855f0ab20df409a88a511021504a54954b12ad22962958cb88faf183ca3646df8ffe183e35689270c4218c44b6860f11021a1401b80350dae10142ed8713104e1fbc452460f8c6225b431089270d5a239c3f5881f0f7a20744a486e50c1e23440a287d709564e12307c81d12921a1436f860f08de014c4ab83ff2a29239e3108035006e22962fd86d31279218610f822101011f5e0a294988a4b1a0c23a85d72061104631892f480ab104447340538dca480a028c05100a60154477857d0fae1e8c292474d8bb2401a2a4c037006615dc2c185490a562522356c9730d5a2554a9d89608d5b1ab449c85b310c11ab643086ad0e9a0f94452474d8cfa25ca3a5c74d0a5a1e7ca2546ad92e6329c49c86d312d619d4355927f01451aae35686ab006200cc0c081c9255e1d2a653c0310066329c0e4874d0f3e24e4654c52d2895329e0bd81810146484c4b94ca58db2528a2c9c16b0402164a00ac0152035327600a8ca899370054ab048db802a236a64bc01521891ade00a86b6990f005499c4c6b802a4f2a62dc0152761026600a8098894b00542524c55802a5502629c01523c9120e00a8482988700549fa4bf7802a549a1aac01506a92a1600a8ffc94570054a6a4a25802a51da1d1c0150745275e00a93de9353005480b4975802a423a4b7c0152511258e00a906a8edb00543b6495d802a4db24a9c01517ed253e00a9286928f005464e4941802a41a249fc015248124ee00a8ff4926f00548a54933802a48b2498c015229124a600a8f489243005483245e7802a179a1d7c015075d247e00a90ee923b00548794917802a43723fec0150ff9244e00a8fc29223005483c44c3802a130a485c01520c108a600a8228920b0054813476b802a4072016c0150059020600a80808c771c1438181968c4f1a2c135413ba74204ea1e8c3d10c4e3d9426b8f5c8c4f136c3b543d19ad2359426a8d62827704ec0fe83d10796089c210842323ee1a4c2ee883d24e60fba1e8c13b01fe040c07d81fd240a51f421284210c760f447f88329205a189c807413b83fa2414902842102764712484c66d04a124160fe83cb044e088c2c68901a3ee1082479c6c30df523b6033822291d7256c4a6892b0f6a25da473c25d11ad238e00a86c906b20d5c15a91e491af4834831951291ab09f48e4829b0dfd234e2c185de919f1b2c36086c720ed232e10f911c9193172c8a843c58db20f12233c03508cd09ae36c826a918f1b1c34b48c38e0a46ea3f6c68b0fd922f625e92b08f6b1a143da44c98cce2a12249c3e129951136249844c81ab132406a48b981fe17fa45ac5f122e504ae072812a916705c40b986fe91631b4c9da474f87ca1d3a457c6d323c51586338856091570a549e6442da89a10b2453c70327550fce1f9951c9143005425882a521b9227e229932c91370b949be447783e2054c083855708ee4b1a44bc015292641c244ac1d11b7d22466a68f19111f135c789488d809e012c298937491133a342818e8e910f07740ec8dc09107013c0248f1b1baa140c78b48779ec23c5c2208f7c90d3411493b909290c7545c8618671097a1a442f885ef00024cac22e851529124a4496b833925f1217e97880de90b30054a8b90c3054a1a4425e911b0a264dac07e901d0d961afc2c4911f0add2156a8b90c3054a19c434884bd282613cc080845d0002417c8468342909f0fbc1e6836e9097212c6cd84971b25212e24a84a11b29210e3389282814f0b2c0d680a6907f03f48c280db097a4bc209cc1cf027111de39b87a10186002423b483b820e4bba37ec6e70df91ec630787b10a1520be00a86c10dee4d9c15391ae900b01648fc839c8f4b035c34c841b23151dfe2eb85db14a51c76945838c8d2f05cc9874661875a0d44902836f07ce40b231bca25081628a2304c16b2ab1164e1c595588a9b081ca02454782b204e206ac2bd01aa027229fc3e91fe1134e2a686ab0a8d0e0600a808117ee0a9437c43098cda18c430342c7aa3a42e49f6407388aa4caa038c39d100a0e7a037c6470cae0bea036c2ab07c60b4438e88ac80c3135c7ce403f8cc213da01ec3f323f900ee0d9819f1a6100e61578308805f164c6f48deb0a02379a00ac01500c200bc33e803c805f00bc0308015007619bc3848039110e433444f92830d16546c2dd88a71122225444d86d70ba245ba01cc67d002900be03080150c1200ec01c82c5219a00f401788b910be0ccc269403d8076433400a8039007e19bc38492830b5e00f4485896318a6522436b8933129e18dc490403d8b5e00548cd87a52a362414489852d11da2402017c0150076) (ReplayFast.packedGroup 6 0x13da4d9cd4f1d5206b478045938402164c382842093630a4ca3249af990e12c48cf498f86260a5c13b44498a7a06e422447f9835206b4682453d8a7a1fe2231c463281d263672c8e9d03ae37124bdc97b03d2074c0f28db492f729540e881cf1b71001e181800688c706840cf84628eb30f7c56181cf03aa370223bc50908ed118e2228d0a880f086452143df87be2b0c60643df9b8639540f88ea8801b4004892400580c6150c002800d08c50ef624a850108ed036e33e89af19a20d341a78349068a270c8cd80db1082263c4d889b50cde0ab438483df0b5e16ec1de89b70f2a3bac38d897b21ea101c4d940db81b6270a203d51b0d22203448892b10a264224a0882a50ed5036e33787090b761c2c1ad83dd233626f44d78cd1069a0d241a586c3068a101c18486fb23061be42ee86212ade036c934898d083e0ef479a879304ba1fbc4df40db8c6a17741a7834928ce16342c18cd106961b34364869329d61a9419e8fef123e1dac0088c550842036c42388330eb2399a4e1c9bd135e0d2436189b91326429420383090f1e0d6c4fe89fb0f261e4437c87ef0c42279c1a290930da627448eb91530a5a27da4dfca0113a6424c4f449bd86c242924d7c34b138a0d2c4e5919b137a0d244d786c3068a1b6c337870b0e1226fc1ad83610b5e16ec37d8309138615dc4e3852d115d33461fc834b06920ffc4d74cc5833645c40164cbd8a5e45ecaa54cbba2d604da658d533103932a60ac85550af9329e08584a10f5d30960af816302ca3862598c2d905d24bca3ccc55527221e649844b15a4a649f2561c1d118492af62958a90956f18842fc4aaf8a5617e2553c18107892a6e36c85d920052a462db85f8950716ec8b14a7b8b7627ba539c9fd2336274a506ce0b1d3a06cc69b49958b9a41124b9cf0b1c82067c7624239847209ea4b6ca79026a2ab24b5c12f2222073c0eb8dc892c33c4426d8d4892af06940cf8e5291ff23fc55a495593de17344fb49519d823b0c26b8d3692934ee462a493d834e068470e493981fa0202497d0f7033524b649389872a0a28a2493c927138a05fc5b6492782fa060c4fb4925924a369c68b81ab1a7924964928ed703823852492c1a7035e394a3c1c3470db61e0c8e7491b8dae45da48ac04b009a0162397c04d0536020235dc72f0a25095629586bb04a91f0636987c123e5243e3868907a2421702481c1bf0372389247fc5cd155923be47794b114b923be2ea94d091cf1c5ca8a485d8b9a17444ec48499092351477e81bf1c39212642e81b5109118de6bf8e3f03663c02207c40f0c6d234e2a987ae91a31b94a4d86f69183193c323957691774b9c13b4639830218e2454c0110026066a451ce5f03ae372a449c07f00f6163a2fbcf9d1f5617dc797488b8d121c4ca8986690db62cc2431c34b07d2449a42cc85910c6540a440c8db0dfd21769b08e3890a70e6481691008fc70d34128409981322b0a35bc3ad0df10266852809907d22a0a04cc6b7156e2af48cd8a91154e02644ca46b7a4e616ec55e43c189961ada14fd0ad00f60a7c987836c813316cc0c083e107f21f8c557852d114647cca1a82c70fca1c6c5398a7b216a0f048aa85d1141a026454d48499c3a06e4687483584ee0a6414d86f890630a84153836e8fe31bb437581308faf0e6c1b5834d04ed1f3e0219397092e45aa3e4c0f70a4d1ebe0ac857d21e2151a1acc3d91e0a1b341ac8c528f3f193432a84e9260a4ca2231d32109ae118a2cbc5d50b2d1dce15584b928f619ac3bc9364885321a48d0918687370d241b54007850a0e6c39a80c1000a001c214475582e64c8a3a6c3e111591d2e20692168e7b12e42da85948dbf0a741b546d58dc618a437c46ada412028a355c1811fcd0f064148795077e1ae41e045598dc619ec315846f0dee15dc2ac46698d0644d21e0c99f07821acc864460fa85e46fa2fec66f0d3d17ee86185c0852b0a54a2745418cde4a0a269c4bd252203f40988514839700c401a8037006638a468384ed1c4d072631891da838f02340c9405180a2071c0e5866f0e121c2c2d785bb07ba19f441a889903920fa444541c9806200cc0c086ab0e9607220e5c1c70cfa224a0e3c4d3233649cc85285af0b760f740e592730b7616bc8cd8035006e071c483852d0a82243c36986690bfa4564a254541a276104436a86e711fe2304264c3ff2945071e85283dd24e616ec01a81c710a61c644a882cf861218c43aa41c78cd642941ee92730b5e00c401a8037285613243d387af210e1de482282cf0662546c2e690f5124a071c48d41cb806200d401b803312062124497866b241e1ebc3a887790396111c16744d3a33600c401b858309a624b4481866b24e616bc2dd8849125e12e4297920f0f4e1734843859489a715dc01a80370066150436986690bfa1fc43e484d30a9316bc9394541a33615042bb8035006e00cc4879273214a16bc1ee84d310ba1e7c3b945418aee00c401a80370066463c80485af07ba134c3e38775059e0cc409140518d5a01442bb8583127a252436e8541115215244b684110cda249c23a85d7208e1f3c41486310d3e43e434988ba8a9324f401a80370da619a42fe91590a91150635688310a8217ec48f833f0d4d17ee1a086a68a8320c42c684e3124e24f42c189490a5615dc310852489c719cc89888db1019))) (q (q (ReplayFast.packedGroup 6 0x409e01194faa03b0c243028361234d406e318937911b50d561aa841ea02f450c97844bf897e13e24cdc0491335402e18c904e845705dc11544bf897e508a186c30d062e198a7e1d4011f863a4c0eb8df4925307ac6e741438096050c105892899bf42644034cd78c96197427b48a38936119a2c9ccd71a390f7e2c983df1146076c66f5007897a450a4cfc183133d400ea7a85c2879b18ec925819503260f3482e4139821604e27fec8e3130d36de08a921891c717544fb47d18d9a238a3c4c5b70f111d666db940682b7056c3e8459382f61d621c5c38b0b2532a624b8ca88f8316c43e0468181361a027fac691256104e60aa81388eff17443bf4f2f81fe3cba046c11b01191e7e32e879e93531a448ae40538b06014a463c6c1118d105e20b89a88f631a143d8480187f620025fbd13117ed3fc67448ec503ce3ea270dcc471c3632427e1c1db03be36fa7e0cf59032d3ede0d281a118253ed60ea8fb183be372247cd30511f13ebe38086e50b1255642b195429f5b45a42d889d09f570f2c1d6841e9eff03cc07a8f649efb391c76681a71b2d3de6775850510411cbe3978326849b10741a4824d22013d6638291e69bf3346c0e08df89e9733dc0e08daa9e2f51248a185a891f323e48084e61947616dc52849db9cc23f046d384d71f69217642e89db0bae27b277fc67d25f1325622e800106460c74273475b8be217bc32c86510eb525865ce85cd173122464b0889089b73d6419b8c9524a11366a0d84d909b63de2730ce611b2213546cf4e6189b2136c7d849619e2e258270dc1b7033e31ca19bcf4b066e06940dd8d3c866f3aa40d78d4e866b0cdc19a80809c1303ac0728d9e9c07380c7048ea9037a3b5a704c1a303623c7a701cf011d7e06947ca4c4f9c36313c7018e230346384a701ce090362380a627ce1b189e06d47304e1b9dfe386c7048e3c9dff313c77f819f1d79255e7be89571d5206ac712495792ae06dc70a4f7d9dae394c0cf8f1e9eb34b046494c95992a33c40d28c769e97369c76b81a11e3d319663281a3037a31ca632ccc3034a3192682ccc1034631c2447d37d1a19204e4478d4c8a7b14f44098d051a5e07047014d05835e06ac68248219b5e33f40d38dc8846f008c11b88209d873d2c76181d503b639727a5cea71cd2079c78f4f499a5e346c0f38d4e9e6b05f40bf8b729e5f4ad47814f23821e4862284c5091f6d3c6e258858e9cb70fbc176836e95872b0c72d4de78dea0d8c6f38e0e933f14b44cf4ef38c061be272dce5b1de537c62e385e28a1314246f84c03980606840cf8d0a9e2f136426a8d469a071db41b8408d811a0f340c94c4f838638240d58e9a921750644e540af815e242c47cc67f05c2198a01dc03b11f1312e6278c4a9027204c29e81a50376340a774c1a7035606a46be4e958cfe0be272dc43f08723ba2166ce95059a3a6a6f5c315209d25ae4b58dea9b2734d46c98efe9c3f04041c04dd1a1b214f26ddc0b505e64c12671cdd119c607440e78dba92d725ac72d8e1e9c970b9c9f24e0f8da20d6c37c496b92d637aa4cdc0fd070114f629e899a9bd73b3c725819f1e3125ae0db81a51c1d22566f5896b112a4442788d46b07dd3c1621a84451e953bae7258d9d034e3b3a761ced7039e3a4a704c1b7037a06947044ec19cd207bc6e94dbda75e419a003c157000d00fe327803e9a6b36f469a8d7d03423af2717c1b1038a34ba6dec1a3037a36f2683d1430b5908e6807823906dd0f961f28a86986f341c71781bb036e342201dcc37007606846844d119a2236ba717cd69036638ba752c6490cb213ca3f1c36d0fc60dca747c3cb07dd3a361598c5a92171b34365890a9cdf0acc1144e6183523a9a72dc1ab1d4538ce3b6836c9c4f01ac033858e9c2f0db41b986cd05e1001e1bd80069c0b3bbc77f84371df1011e02180469bef0d341b74deb92d639726f4c5a10b85379e25684532681200e0b6814a8ff310c47b942e985d2200a29ec8131c26068468a4449889214f43fc94831c0530de01d8e04980734cc0d98e068c8f0f8451642f78c8e195c32894c105ed259e4b38c07186e300c0cf8c049a6b06ec0d28d349b8f0a9449c4dbd837234ea6c9cd4d035a3a9a6bdcd2b036637fa6a8cc8f18fe06c462f4d079dde341c70b4d4b815e02c48bc42fb8c92196c17d4d49a4960f2ca7542eb85b60bac3314d3fa2f202d2686cd0d1a7e352468281c51c45343668681b9036a06f468a4d0da81a06dc0dd8d0c9a93070ca018d4c9a7f350ca018e1a9a6f12a42464d11836606dc67e4d07838234fa675c2ad258528861ff83f914410bc6178933e937f1934a2b4047808e26fa673ceed1de207cc730498d804a3dfa4bdc98d12f5242e08f890a99c7371c0eb8e5a99bf077c6d94cdd8a2e295628c84c5091525ee52a897b1b8607bc72a4cdb839e07640ed8ec699b3013414b808099af39bc26b8e708fa330943e84939809224e266ac04d010126364bd898d03ba07646d94cd39b3603ac67d4cd186f60e9a500c759140131568a785148d6f1b9c35b4c0d809203e404048eb853a0a8c1b7462991d62212126c39f205a18a41264ac3887a3bca500cda91c06075c6fb49d3809e129c04049c78216079c95c49c38472403c1b849bf808236f20a5c115029526f61039082936f1b1c35e816902ee15ba4dac6490cb2) (ReplayFast.packedGroup 6 0x1a4c139826722f9050e37694a4802719c483540118dca0044365939f0025036e49a895f08c22432009c14300220874008814301b6060c113867d0002194436685ed0c9217cc2c486e50b0e16f434f86f523d2004c1b7860b25a2312ca558a4e830719644a38fd081b7050c008821d0286161c00887e70ca2196432485890dca170406d8a728287004436586e5273e161c00885890306050c44b824d87d6554a0a1c1430ae2060c00882272216323a0a1c5710306161c008865b0d9a1624372854f2aa64a141f583811c3e323c64e83db01c6050c6388c591f6e32da115c6f518f1060e2e480110b0e1f9c2c486e50cb21924aa980dba5220e02009c99b0d4900462c486e50b0e060c008870300261a5c82e822b06c214fc06d422b911a0f3206dc0130022454c0c192731c9655c42c486e50b0e266c337905d0e061a5c80e834d1f961d9c1ad834f01b61be434d822b219e1084a70897b145228dc207846312a108ae372905d0a621c0c2c48587111a258c1c083c103160cf4a5c4013802214c437291b70b0e16240c183ef12d20f32008c01107d2004a00bc0171e19004e0c18013045644e42e1857122163c7a0ced3690a29004e457801183061624372858707ba00440cb822b033a0f341f7866f24e63ebc8ab899b250616bc1ef84d1223628a45278a4314ba0fe447040118dca060c2c48587250a00441f787010d2e19bc4cd824d0d021a4c19d833d282a41840404011867e0d041e689390026004402590ca833b012c0248019003621fc0ce83de923737d40e88ed6915f1c140c186e50d2e4a142c486e50b0e46dc1a588eb0ac624e445748018302183a340c18324e655c42c486e50b0e266c3378701083e0844aa8924b282a1a042e0869b09ee379c37c47c7832625ea2e9c33b067a02021f5c3ef079b0cfc1a0808086170ccc01c42f79df63d3c2228ef083071b941ee830b030614c417b83eb0cde41741e6879b068a293c4f38baf17b61b5c95591b716b90fae5ee82f7830614c437291b70dca0c2c0c182f70cde0f3482e83450f360f742e990950f8e10141f58219138a27744fe89a70bb654dc7ed86688f8f0c2c0c186e520ba174c51483f907d6111c1ad8f048bf70fe42018a12879b1c0c3488fdd26e60f322e9c76708410fae1858183044e1b9482e8eed08860d6c77a42f7830614c437291b705ed0eee29885c90b49086e32686550d49060e185818317ba49cc2e090c317a619bc3cd8a4f13ce2f6c5d78a7302fe086436b869303ee2bd20c1c18307d22fd41858a650baa101410d8bc7215e430c5ff8ba50d061b5c8b7421b8616060c5328571080a14b426494a316761b5c5ff821b0cf62c1423785d284bf1174302418386160f740c18bdd0cde1e6c5ae8bd3149e0fac5ed418386160f741dd866f24e616bc0c1825f0f662eea12fca5d032e097c113892d13ee165e10c8ea883071e6c29685fb080a1f1ca5188010306455485c859690031ecc5a947c78baa1acc36b899f014517ee3cd8a2914c60fe436b94a30f66290a1f5c68312350eee5fa83dd0aee0fac83c90d907750fae5328b7916964552185c5fb0e0a0c2c298818d20ae22344a0905e861717ec47287c717ba49cc2e090c3175e19bc3cd83eb06162f4c5948aa517b629cc25d869310022bd23e3c5fb07d21f1a264c6db09911f1e2fd87c720f2239459d8bc717ea2e94857905b09722ffc58283e7158219ac40047c78bf6239427f86890f8e2cec8948bf5174a1b6c1ff916e8f8f17ec3e388e517ea17442b890f50e3620a459d8bff07fe19a2457c213079608323e3c6710f3517ee2c486e50f8e1c042fd853120ba22348329063115e2ebc372905d294e2234337879b0d122f6c5c885eb096e0fb41858b5d068a0f746758aa4915f529c7e5888d0a6219bc3cd86e5115e0fe4580834507ba0d341e0835b12c62a1437c817b08b618841df846f0f261fbc8599093100e2fea580c6e5294e22347e5866f0f3622bc2988ba307da0d141ee834d151e0f041ad8963150a0ab437c817b08b60f0c310846f19bd22be3e083ed16922714540835b12c602949df8d6d0886358a31cc693019a47c22fdc7c70cde1e6c93985af115e2d745e98bdb07f218e42fd8bae8c731b5ca8a882320da18e44f348af8f8e19bc3cd92730b5e1b94380869707ba22bc2e090c313ba2f145dd8b5314e60604341852d07f21a4c2cd8aeb0efa0fb41268a9923b22c92457c66f0f3649cc2d783dd0b82134445783f911c22fcc539869316020fb41ee8ab5049a0ccc01c8b3494e719bc35248e18a5a43d4a5187e50d661b5c85a83bf030229ca457c66f0f3649cc2d78b6d014614b436b94a307e20ffc4708b128f8f2f7417bc5890dca1f1c3818531273e0fbc1e090a720ba0d6c17b47c78aee15c445790790f8d22be1f786730ae241dc5fa47c787762fd23e0d48716910eee5d28b79178e1a448578bff0bd61a0c36b83bb26322ff21ddc52d0da6118433387c1115e15141dd95450f8d41e68618bc6a0ef174487a871b10521e6c5bc8bff07f219a2837cff50c9a1eca835c4fd0d4941a61d9808099d7258c0bd8ceaa0cb19bc34884c71fea419217bc5c90df2236c05882f71079419646d86a0a0c71b94a608308a0c3012c106505fa4b25432828c0a5206319ac3a7424d8dca05141d686b7049a497a80ec1992039)) (q (ReplayFast.packedGroup 6 0x3749c682e51a050d561f7834d048a0dba11dd2f1042100ee006823b00764cdc2c7816d02f208341aa895505ed0d5699b858f02e60d544ab853d1f5e31ea01dc23b001a15dc99b858f02da05e41068c3710ee49cc8a986f90b5e1884318803b13de279c4e88aaf13f500ee006823b266e163c0b6820d10ee454c61b817302f200ea43bd3370b1e05e45fd887705ee512466b4bfba66e163c0b9900117f60d1261bc6c10dde54342d64345a0e20d125fdd3370b1e05cc30685c90d96430c89683eb25f24094965487793de18342e485372186335c98a89dd203a21da074c6cb0d7e03a201dd1830b1e05b4106838d0076357422183c39c3235040d38e98868b14f473185a88477003411d834524e60d5699b85c10b1e430c0bc9004868b27fc9889001266e163c0bc8345218640121a2c5710b86090c61b844708863be211dc00d0aee1c0c0c6818b128e08ec4f789e70a5627fc939866f22a616bc2d085a313a20d5434893190d422adc4fd423b928e062c0c3818d0e0605ec713800d0aee3e4485292730cde454c3cd83dd0b5e16842d183550d224c6435086630d76188492c82a904760d14662846f19be19f45fd852b1732020c5b28aad20620f0a5fdcfcb07861e4c8598807157e2fec4588ba29f972dd45488b4899bf2d745ed8cdf07850d5699b858f02da1e6c8008e271a6e1a9c09186a524b23f2c349845b06aa422a7c8c00d1c4e400498890572186251c0c693370b1e05e456183ef01ba072436785a10a6e4d5472d8f9081bb062c0c6870307de40946e580dd1fe1415e0c685c90486316c68683ef0ce60acc9e449038e02224c8008e2702f21bcc2c78c87024a12b41a68cc48c6f240c31b435791260d5a825c4432265407633d901b88ea27f2802cc7b05ed3fc6401841f04252566371827a928f25644a34fafa1860e327c8c4c125c5240e4818d4f036a345a799c10105ca55721abd001190e146215fc2bf06ae08f2660c09301fa081466080dc91cf1b64473910481d31b344a39200800f03a40034305860a0c1c799426f84de4c1a782cf051eeb3dd42218f569e9f3ad46b581a71c613c16219842f1e9d3bee32686550d3d3bc6329865d0a2d3bb61b68ec78d861be2760c6c10df13a6e75d8e39034e35e26ddd2a1212913c62788dbb017113c627888f89cc71c0c326865509824faa6abce9b03ce398a580cb011aae3c32746cd7b1d3a07cc72a49b5800211744da498da38a263471942a185421f8a737c4051cbd33ae11a942c98ab1a443158c5494ab2954675938894ab1a4428b93890c562952580cd571601397e6f28ec703c63a2a726ced71d2607947f84e4b8c56555a712c513272614626e5c6e724d50776186842283a707740e991fe83bb3b1c0ee8dca9aaf355c66d8e5f03c239626f3c6f10da135ee0f381ed1cc9355e0e981cf1d15350e38184c71cde21fa0ebcde51d16075c7864d11978e2cec582805517fd33ae255851899af27bc2eb89dc99830c4c02c41d983b23b04a454cb78c5a1b8c23e919e992f350c0d78e9a881f103c514841316252e965d294bd17b92f1617592f896033aa40f28e6a873b1af4364839c8493180412494e295f71b9c40249bd9ae634a41bd8d568a972ec42a58af69227198c98290048a972f44595805517bd063e2a5818f0d9a1924387865b0ae23304a6683d9193a23bc677454b8a96063a485c6d90db62cba457cf8703763bf2093c553024d0d661a483ad23ea1b9ca74418f8e1a0d644578913031e52cc0c6890a831f0d644578913031e064433993af005a0d5c1e98c97236209145ec939b24c922be5bc8afb115e52544de835907f23e1c7c88beb160251247ca82070aa63a0a580cbeb16022f1a457cb7906b226f45a58afb115e2f12123c24706112f168968f9496971c0c2638e8d10fd2bee5bc8afb16952eee15c89a296972fac5808bc717ba4f04a5f4b0195820fe4a8988231fb21e3c8fb8b3a95f72de41ac89bd18b60acc1e294cd17d62f1c1fc912d13fe3e24a898f01104606947ec9441239e2c1420e8b3a937b5334485cbeb14ca17648858f0091ff0ed483443e5921650641f247d191b61bda21ec2b300590f163819090875f091485643598ae20f1458083af1f220d647ca8c7b12c21a447ca88ff18f61f9ca1b895486b33e5433982b50e0a23bc63d93c720961f441ac91b9137a4b7474192670aa63ce471d8b2f17d2097457d43afa9662c042b883c5075e31ec5a543af8ce61f4489890ed237210fc21c843d1df23bbc1d78339084a0ad4382887f098a19cc3e891b921da0d649e3904b04124b749338e3b091614625a5c43f1e3d2c062b883c510aa31ec78f843f1f2929ce11f8308933f1b643ef871b216e20a42ac866917fd1f7625d87dd2a29257e319901a921b18aca3643c597d62de45fa83f923ee2cec1a383c5030227fa457c3e113fd225e6ea81ef1cd521fe339907a8ff33b1c72181a71b110676348819d21851f9e97c80b70122145a397ccd709fa5052340cc910342305229fcd7b1cd114566888dd288c7390476281a71b0d0fae1f58e251a9e069c754442d9b3e39340d38ed087d70fac70a81a11a2d0fae0d9819f1a79099e21682671df10cfe59285d116690cee749945b1dad099e21687f928d1087615892a90d261cba0ecc21d03b2075c6f1421d9d1207746df4183864a) (ReplayFast.packedGroup 6 0x8ec4ff42478e2e19a211dc2cf250208ec167803b2076091c3c6834b0fb647dc48c93c315822ffc59d8b0504ba20623c6c23b20760b3c01d817b23ee24643c68beb17ea2ffc59d852f0d060ffc135899f0b5e2154448478da3ee05ec86c8beb17ea2cec297879707fe267a123c23b059e4fec81d817b056a1c141238beb12d21b6464e936f11221c6c41490f90f19091e86c8beb17ea091c3c6d53d160908ee167928104751dc620d84d284770b3c45686710ee21e34941823b0f822b044408b048f1b1dc415a878d28c2210c40148ad859e063401d952f069652a48fb8919100522465f58bf526ae2f1a440c81904a638ec5ff825d16761fd620c83988f833abc0c684c10b5a1b2c26987050fea0f244a787c112451fd69b78bc68fb7242c486823a8f830634a148c428f1b063477386cb24851dc600a82bb1345166e0758fd52465134e0c6928d12dd0b3e01d878d059e2d945ae852b0cde49cc2d789190b3616f45b6867d23ee2c4c2648b530d22545c25e90c30c6a145c26988908b372d7448c80a30d0619bc5a4867d23ee2a0458994c5014a0b4c56b869329925424310863124e22dd43e08d8d21261fac40f87bd12c2154440342d3a8f61dc48ec42cf85a61e3401d9273214a16bc2e0891907ba13441fc82cf179e2f845f494fd11c206042cd8bb50fea545c310880708de26a2167c3f9123242941ee92730b5e47845e98bf329fa17ac33e91f7156a2cd4a2286d3059e2fc2185c7750fb50b4e3c691530f1a00ec1858bcf17320f8433e8aad01060ab433591f7165e53fc3c9877511620b4c5398be6861700ec3c68a0d0616429448c91f7298a511c1ee8881055a22b445b94ff0f2642d43ba882b2a262e1c4588fd714e62f0a45bc2ad163a2ce4592866b0bd6175c26e48ad97222ca45ed8baf29fe17ac341951891032a9453c8abf153214ac1a385d72a2611d4412915b23ae0d8c369830901311f6e5398fd686171f6c3379273214a24642d783dd23ee107c4568691098e43b47fa87e7061622dc5708a71159223fc15680a50cd653fc9b395290e9d0c2e1858941066602940368d61119a5044a048880928329e44a38abe86172c745d1830b151d22b64a09513104e208c7ec86411159250654c8b2515d62e1c199806c915b527c4a088ad15c253cc53848ad855e22b458e940b14f1283633e878c92c353143348919014524f62da91e08c7306049ab421d883a0ce431c821c8f1b00eca568beb16f22f7429583f919da2fd48fb8b3b0f1a1a4c48c8bff127a1b4c2438bfc927b17ac1a383f917d61b644b486a3288a315c3fa8ac1055219cc49e80e9284d1e3648c8bff160a47dc59d803d115a0e943c986ff21661e324a3c03d088600e24a0caeb115a2c9249ec3390d262fac6588bc68b4f18342d349038dc649ba1e1cc03078522d615d950a9123035c1a148779e323b3c0d08d9c900734445f542838506323a3edc3f929410d169668c7e84771b6436b8be882db43e4a5d947a81bb111c21a87e104d61dd49b8403b82da27bc36c80dd13ee255401d85772002224c4ff92730cfa16bc2e0834327d227742a0901b197905b601d800d0476400444983450cde19f41a186931fde05b464f858e868b224c800823b01ba00ec939866f0b8219f41a1869327d2327c8008e270076254c11d800d01ba19f463d8cb5112640041a1869324e6170433783450dde1a7a1a2c6930cde1c041a2924b282a22d429d4357992631240d98c16868b19bc85287011eb2505434d8e0e848f100c313423b81ba00ec006823b2002170c2b8824718f60d14a098dd11b2625843aa8365112211149f7434591260d140b68173041e083462782e7244d0d164499001190e0d5c4d4838c848f0cdc701895705ce05cc118423b81ba00ec00685c30ae24c4481d91171e3e394caa881b51f29037601d87031c4e400444980dd13ce08ec12390a50cde03a443b89c507f224f44f786d90aee335c4ee9513250620944fe90b70f7d091e06e89fe8477037444990010e0600ec006818d030e062c4a389ff214a49cc33785a10b46240c123869121da0ba42c787db0685037644990011c4e00ec00680dd068a200c43b823a927b1a4426382e921120d0a43bd20912824f0c1a1423b801a00ec7139001112603741a288030cde03a438188770b3e24f4186823a927b42941f68342911f283449e8d45033e343a43bc7030b5a133477d925911b628ac0b6820f1fde107a1a2c5a720e2231c1a248038b92183433884c10d9e1b2c46388030d261a6c760834312a612b427b82e705ca0dc2401c4c10e06408c4a7880307de46cc224480385b20bac22440dd8e0600ec006818d030e062c4a380dd214a49cc33785a10b46240c123869121da0ba42c794110fb705b418694d8848f19bc85288932002091c2c7816d0fb60c3497882128fb70d0c84582e9083e1a6c3ed42478cde460c64f86e70d26200c20f908a81bb4c444a390011c4e00ec00680dd275e316c43b8d0d111e090c731824726aa352a43bcc5b031a0fbc1aa836322020ce45a58fab1006422a06ec94711261c0c01d85a30b920374348936f1352545c88d908105d6321401f40dd831a251c2d094ad10ee05e42e49001001a03748968f01088a3dc243bc947262216842e486710b46062c8008e27007600342c788db095a43b4891869f09ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b443046278eae177a30dc34906dd17e6995851884df1c441f540cf80760724067826f070211ec1fc910d0bf20f843138947068e186a30fc1fd03f226b230dcbef154e2fe2137c1c900761ccc067826f0442087c30d88db0e564d44921461b8bba51249d781fb0eae1462137c1c900760fe41c0841f04de232c8d586a30c160e344248bf707dd09be108820f25a21c7444740cf88fa1a54371861f019e09bc31c886088fb1a5423e862d0c3509be06782210d2a1b8c30f891f0c5e09bc31e8835260d033e2f284810d2a1b8c30f858d0cce107c35180cf123e18bc98382990df11a8e109814b0421199e34a86e30c3e09bc48f88bd1be1190e08c93d68c7318bc98382990dfd120626386950dc6187c94d851301a6120423e86390c7a218434a929b019e131c28986e30c3e034c24086390c3a18f6371862f04d24c1a31cca850451187648f85e484df1b8c317826e84db09b4317861c8c4f0f8457f8b0315c60fe449e45f996662b2c59b840d0bef0604313451fa7761aea1c0c47b0701147606b88e90e66232c52a90ed0ba50e0628e85c70bc6087c11085df0e661b9c46d858b07021a9a28ec971019e1ccc37388cb11b6138c35394090df111ee34888bd0ce21ccc465925b2a2d0df647f86fa859f05ac92a42a9880655e212cc3ff1621072601d81c9055209641be8b6b16ae14bc10e8b17059e13221bec259043a32b41be8bb916661b6c1f98fdb2a290df665688e703021a4c1f083f923c218f47f2810d16d22a7a12ccbe517822dcc1fc951310463f6441390b3043a2cdca7f8abb0ce60ce4954879b04b108761a4841d24be1adc88492d10c6218cc10e8852855300ec0e482a916ae0df456c44518a5e1b642da94a308ea14bc2da87cd0e790df65b98b6b0a5e1b6420194a3059f16cc5b042a980760724154818119420b3c5dc8aff09761fb41f0882c859f1b6416783118c721c6c41483f92a250b3e57783e11fe50aa66508be516062f041f086d90e96208c7ec8825216e209c859840d055e4124a9b8b370d721adc2ac82598c4220745fc424f8db22e1491c8ada839307241278b5711222d3425b8b6b0bae1a2436c88fb11ee2d8429582a9162e32b44528827104a184c85990b70ab2028c23a88d7103a142c823855f04b2147428f857906fa18943698cb8855314ac20e881108f6028a127c1c911221a4c12782a917722ccc5cd8689096e0b3c2438bec859f17a4333953d114e2aca154ccad11221a4c38186d905520b3c3449513104e208c3f790b31fb20f8432094f3062214ac22885f7090e02622fbc6930ce60ce4954879b2632188440e8c0088a31b4c84986a30c420d1c9548a7c86232aa4339833925521e6c31088ac859f1c0c3498891195a0aa45938bb1059e0c445e58255090e2f2212ac5eb0b6e14ac1f083470db2199c369846118ae475c12a86430f221ea4a1d81a709c10b3e49580e9176216dc1f08b27195a224438180cd059e2a7c1f782ad0f1e19ac052874f1af205ec38e91c685531b645c58b1f172a544c1f083470a56208c7ec86a3209253fc36982a9152611445d3424f91221a4c381841d049e2e6c5e884872a722fb423080010d6e47dc6e586210aee14a42fc424f849e175c1f083f91f1254f41f7447b88ea11ea127c8110d262ec45c5848707f214ac2db8bc908c21adc310863324e217e42468f9d0aa23e5a0e4c7f7083e07245b58b5715b22c5c65685d700aa028c347867b1c7618ac8ce9267090e17dc5be41c98fee107c440824f17722bfc5cd8b33096e1d343c987752a5a51ec5f681c91565093e65686d9049e2bbc5658af72a26175c1a3852b07c2208c3518f890da60fbc0e48b06849f50cc458824f2a26175c25b88271046332ca968fd929e61d3459e81c914f9093e593874d07c21e4c3e08775061251ec1278a9e91632e2c58f95131fb61d323fbc7f716d62d5c56c86d90bae43e44408b61169a14ac0b68a870ce64a0c0518475075a456a456c81d17bd1fde38188810dce22b445887f7129a2f4435b834923ee03a431086310aee1b445f6852915211fdea1988b707c21fda45bc5d70db22bdc29583f92a26209c41290b3216e1adc2ac8621103a2c223fbc5d70db212dc157840d0e96209c4118781216654b47ec864109ba19943fb86b70c4220743188c0091632e6c5718b950db2175c295874b104e209485990b70d6e1564310881d175122b637388810e0624ac5dc8bb1171614ac45683ef23ee48140748696915b1adc8fb81c90c4215dc5488bc8862338ec31583110d4d033671d826d233224642c6891f0ba603346dd48a7855a41343c748918d261c0c33890fb098216e445386cb274a13e415c91b300ca25d233cc679151122063388fff21f613042dc928b235614dc27c85df26b64d5418482e50245215623a915a90070f84a2147db9f1a3e2c2a98e7e84e309c41938cc1065d1f363f088c921660c1c906468d8dce47dc34b920487eb3fec1fa86410d191c5e38b86398b9618e23e0cbb115de2f2429582af0bd21e363698c5688f71b741cc87cd24bd0b3e19c90a92a424e941c6900f137d08eea448131135100ee1679281059e08ec4f786d910b600ec4e2866f07f219f44c9947f23ee24644dc89fd25be1a0c3c990b50f0242cc41591d90e26269c66b8955098e11ec8768ff508de23fc9118806859f) (ReplayFast.packedGroup 6 0x6bc6a0426b9d2e068c0dc8d3084bf09bc44742558cde1a44a8d81c9a0fe1a7a086c66b0556072206ec53d07964452066c66b0bd60aac34381c8802b00ec03680150e661a441a5847b019a03742e3810c843b1a4497c911b0fcd04362f185df0442162c48f82af11fe1a9c77d86f911d6144c98580291e05037626989ab12e220dc29b87570761033e2c58952819b4a0c71d862b0ce623a47cd86a6802b01b412a841b04be00ec00a8bb9019a208c83687cb17a103365dc894d0b22328410e80cd16660ffc445401584aa01b412f869306964f0c0bd841b0b22328415d852f002a12ec344859d0fc21f7c38d8289216e20a436c821d0ab2229459f40158db214bc1a593c302f63ac41ee841b236a1644650801512562a7c06e8623019e12d4593859d07fe1f7c38d90b7105219a42ac8bca81bb1644650810d17161e5c06e8fc484ab097c036826b0b662f442d98af70b22328436c852f0b6643e441290b7221a19c436c92830a96106412a426ba8661644650826b17722bfc201830b080612ec9fd867302f60c442cc86b1060d09aea198591194214bc36c826b05a6552ca5187df0e360fc420190b71052229412a8aca85a71b645778a9f103243e412988271c761e045e582d30fea2c9a135d1b527f60fc40bd826a86172acc1858665062214b45e84311a9464a0c897430b855612ec18586b10d6a3f3ca8a430b897643a4a5187e10d5e04ca183c71b105243e2169c3fb0d0e476212fc06d0076097c5e08be512b6328434482d3002a0aec20d830b0d26033c3118b37096a0c1a185cbc10d1232844ad8be5174212dc349821d166e0c1e4528827051203345fc42d384be2f9436c8ca117822c0c1698307166e01544218bf8860f10648da8abb1032094c1cc42d38db22c0c5e08ba102da2aec15a91b507ce4fec33992dd0832499c59b80551c762fe212fc18d27f6134c20c841b07e251c4a1982d304be2bfc5cd8bd116662acc25b85b728f6029433586db0ede1ddc0b6877b0f5a42c428284de84bf1b642eb9513104e20943d590b7060e0c2c5718af714ea12dc2db80a50cd61e24270825f160d0c2e2eb86d900aa0c2c2958559158a05b45d4430b955205b45ca430794fa2b2c0b68b1e85a7134c20d9433031a4fec20c83f128e21c144958b8b15de2c9c54f8c4301d20b4c5e5867b0c56466437190bf1c1d0b1e33884f8851311d430990b30a1a4ddc906427189fa425a067c69306964f0c758841b0e420aec00a86230746130c11e836304e101b601d80cf00da19bca8d880d054a1ccc14442af9196236a144c80d21da4a0c46588db129201cc7fa424f8b6e46a2036c06d019e00ec8cd824f05122d3c5ac8b450cde174429687cb0b66132438d8b0f10521b9c941842901462d9c36b848721f21a4c5694289a3361b642e6852f05121a2415787cb0b661f843ef94a3216642dc3378559014611d440e920d119232f42af862106fe0c1c2bb86f70d3e1b9c3498ac6855f14bc2e686d9168616d439e94a30fbe0fc458690b704a90a2629785cd0db22d0439e87df0e3642dc414855921f2028c5678669043a0ffc585424f8512093ca9d8b62849f093c2eb852b2a7642941578b6f0c621814184919d0cf6028c23a86b706c62c448ad88a4855f466c5a384b7214a175c36c83ed14fe1e240b687a715aa207c10e88a516210a26a9d8b5a849f54ec5a841c9933251ea036c0cf007654ec03682af058e072412781810b6614b4a2c87e5216a0f841fc83bf0d66528a127c67d23362aac5cb83e1055a19ac25b8541043a2f8c59694310f264b7a0e4c6890392093a12ad1f724be15dca40424f8a56175c36c86890cfa466c1f083f92a26209c41288230c2642cc85b8fd90c82093c25b94f3113222742a0821d157229dc23a88d7103a0954286850b208e0a2407584a30af21892127c8231fb22a34a7f824e858f19f48cd83f9058e2f345508b8d03023f9415685b520a10b1e2eb95130e2e0e045c783e107f20ab4335854109ba17ac5ea42af8cfa466c93990a50a8208742d783dd055e0fe41858bb317062c840c082c686170fe48f08a97170a2efc59182ad25be09543c9830b17790abe5d583f5175907260c085b307f209aa036d53b00da0abc188866f232a16cc0e487cb0fca42d433e818107f23f946768a6c87eb0fe48f041c987c20fe40e4431195f22ba41f083f90d12544c41388231fb219048cd867d15be53cc53742af95ca2bcc1888af080db466c2a4953b07c21034157848100da200428e8b970cfa2aaca3d866b07ea1dba28ec40d055e14aca8991e110463f648248641081a544c413868b049e2deca79867d14ee026431886b6849f209485b85d70db22c6c2ac83ad10aa2e7a036c481081a0abc28e824f0a56478433e8a97066601b459191f70d6e15dc310863115222ef2240c40d055e12042fb8b8d179a12dc0c085d10fda43022fbc40d0db2175c8f08b8f02da0e0228ecbb328422e0a240c40d175a17dc5d543818cfa2a8a0e4cae723c22ba2067c1c900761474067803b039211ec56c840316d62d843458b4d04da2dcc24080a315b20e0458b88cb05a62fdc543448196d62b643458b6108062d34136848116e509b636c85cd22dd033e0e4803b04da033a163c52d058d13169688c4e84db4fa406b8519288e171c84484c50e66178c3138699196e)) (q (ReplayFast.packedGroup 6 0x30f2002c49b00090646000845d255903a65eb8bb117be2f443da8a5080bb000c0008cc7187e4b14633400380ba000c0d792852aa5031e008858e80bb523c00181af0dea12c406381730b1e000c0d786bf0d961b34324862f00221dec900860d00b9031e00186f5008b1944366864906de1d9435240038d7e1bec02286bf0df6000c9fe86bf0df6031c00186cb035e098430640c7800606bc324907106ca354438785711a0901762b88d051aa1000e35f86fb00060116022807900ca326c8a24045835e17fa001c1af00021afc32c86cb008a000c2d2805d04fe031c35a856f0cfa15c46228cef18b2150c2a98bce8007000c02281af0002117432c85ed0c9213dc2e080db032203a48fb840f0842141a001c045035e1afc36585ef0be2031c2b7803b00064cac8a240038d961afc063856f0002117432886590bda322428980ed248e2f9c4a28bcf176a117c0548003020a30b46198c2b183a1e646174045835e000422e86bf0d961b344b392010506170c33e92f90dee0114126903d000615ac644803b080d0a0e0d792730505093660f8c23033e306a0d7c00108ba1afc32c86cb0d9a19241a2824d093e160c2c6931125a204b49008021035e177427d87090eb6443400a94cf182633bc6728c5918e21dfc618849b09ae079c2cd41af8d9a1b2c35f824d093e4c4490092d10b1616342c183450002117432c8649035e11ec23b836509ee1d6c2e3927f00da31e43bf899b06ae0f7c2e68a40893f093435f85e50df6145424f82618c92098228ac6bf0df61bdc36582630f2615aa24fc76f0bc911de6498c750342305a1abc5f10bde01142478797093e28fc5d985d5192509361a2800108ba196436586490bde17c412685a509f601741ab85830eae1c243ad910d0e9e3b846098c4519de339467080e7186203c423b43578bbe093632886490d3e1cac126867d0d9a17b42f986f50f0509361a2872b0bba0d5c2c1875b0002117432c864909ee259c28a85c7002a1d7c0c8858b0b1a09320c8c6590be617c40c8895c8e571b2c35f86490bca1bdc37d82a702ea1e9c395822124fe1dac2b5806c8f4f000422e83450cb2192427b86bf0df61bdc2e3876f04c6014c3c9d0e119351dbe35f86fb002a1cae0ba86510c921dba24fc219147d0d1635f872b068a1cf42c5858d0ca219243d34345868a178c32c86cb068a16942f785f10e56160c3ab858b0b1a000422e86bf0c9203fc3848ea51a7e0054645838d221a008470f8c3119ca31146778ce127ba127c23bc49b08ee31621a2c72b0b06162c2c686bf0ca21b2c32483450f26466c87d8015221e1e9e70f86a48f270d143288243848620f49df43458ca2192434f872b0bba0d1437a87928f2f000c3bf8c328f2731e4173879284ff09fc64647938d9a17b42f98783a3d20dba395c6bf0d961bdc37d82a70bca03fc0ba872b0ed615ac00a901e868b0d149668c5f035230e2395d19b0cfa02e223dcc6308f6301c0d68c5e835f1cac6038c8f035e317a3bdc6bf26221dde9fe86fa8edf4f6c352474f8cb21b2c2d6910d18e2304c0d38c4485e30bc4489474d822a071a3a5c2e513491cf600d806702590ec608083b1273906c66328c9118c206c46404429855210a2399cdab037e33da395cfb718e206ec60247258d2645f235cc34920661ae402c471da4ce37dc13b4717804e04b2375c3f914511b6e1f7884f25260a5402c46bb8d3623d235cc6eb289e0dba188cda106223b4a08dc6c9023653aa35ac00108ba3a949df4283a0e20a0a135c26b1abd14569648c0718fe06fc61c405da31a01720dbc515036e3d2a359c0230032008415b8c528d631a6c34e93728c2f185c78e46af8bde1c0c263921a8d47043c0e3419da91212f4098819c8d0f1bb41cf42838ae20a0a003cca3184e32bc64c800718a1199e372856d0ade013c468882e8ccb390c0d98f0c8817102c3c145f78dca17da1fdc4a121ae0fea320c5810ad918f66bb8eb9034e38da31cc6930ba61a92317c6e50e16004437d416182c230a22d9c5b31f0118b62c18ff68c4f193c88346258d2223a43524617834236822fbcde90add16de2db81b9034634622dbcd1b035a39522dac6192aad16ce6fa8f6b1d26001c7a342b5856a534a2cece53037e369a0dbc1bb036e33ca2a4c5491d6d157e2f7868f0abd10a67b684291ea11666027844f150915e6382880e8abf1bb447294148ab3196473142f385c20bcc33145518ada013c49943a39afa0e8c75e44f589ea130c6a545499cba372475980071d5914869f08521035e06ac68545219a660704703451d9eaa378c7b98e89000e3cea285cd931a6a38bc64b45099d3a06ac70e44f989f214220d2c50b036e0694706450b9c8e067c76644f98a0214146f6416182c2344c0d08e1082c306cc0cf8d3882b7056c6128ef702ba058471044e18942148486a83fa89bf16242c38080842b107c10a44bb9dfa3aec0cf8e3889474b9494e4481a596549223dcc6318fd10a66ee8e7d000e3cda11bc233046d0aa61fc82a8881b128439243fb894215f21fac0792a910f0e2b6912b0ade12ac93043bf9f26155474243b18202185c78743a3834e38f21ccc3c3085e223a0bcc1790b1d0c460d38e4e8617504481f43078dba1efa169caab014a2e5a157c5510aae3a02144c19f1b5d09be9f7826f03760694699426f9d32) (ReplayFast.packedGroup 6 0x2e342d785bb172e43d43f290b50cfa2a2c4e78a33077e3fa45a2425597362e6412a851724121da493f83e90cea1c3475885bb0ca1145e4e78b45173601b451988b10a2e1f9485a8fe90cfa2a2a458d2731735145e5cd8b990b5e16ec5cb9507171909565cd8b990cde546c34888b111ea49cc12a89cf299216ec08180fd00da28cc0cb851691634a045cd4117829e045c45848f783fa4fea47ac67d173523a61a491f70d6e442478d432582de47ea02cc059064a0aa2445c2a91d3510a61f2842890c701b41a490de887b218c03642fd839a222c4ab41bd838a06f49ff42b7856e10f20e8c2fd11d236c40e88e1491d3077c0ea8da891cf189c19448e189623bec9fc48d18d4e1bd417b48cd91d60d0a464d29b0a321a543ab44079df616b2124c705075a0d4437386b7080e44043f386d50491231e3488cdc9187108c0cb83ef07ca3e240e98ebf1c7e3c040cf89788feb066437387090d4e048c31a86f50fce2bec211840786a21b9c1d686610fce0e7a115cb01080e08aa141c2831585149629585248eff482c3fa45ef8bde1dfc2e685d5147d22de18686a49163477c93d836c915b2444641802c914f23cc1b6489d9f4e3e742a18e4284b30fe412c48998dca24c43a740a38a82028a3edc21907c252121dfc3e9274e40249de9212855f1f6c15783be9123505c2fc45ef8efe17ba445d3b707bd220637286fb06b61e4a359c17f030228b2000c0010d650ec600083b08d77000435d46b180021ac208dc00102350676000819c8af300042bc42f380020bca167c001059d13c600084f090ff0004707468d80021a3242fc0011a8521560008de6872300041c841dd8002077241fc0011b950cae000832a906b00045dd482d8002268a1d7c001075d0bae00082ea878b00041e2481f800221fa397c0010e5d2046000926a901f00045e242f180020bc2400c00129c10c36000830c8fef000447c47f580023f023f6c0011eb11f9e000931685d3000417447df800251e23e7c0011a911f360009414871700041c547cb80022c523e0c00116610a7e000829e8f3f00043cf4609800218223dfc001107d1ed6000885e89cf000427347ab8002230a311c0010c451ea600088c68ecf00043b3469780021a5a3d3c00127391e6600091968f2f00049b447938002417206fc00101bd049600081248ef70004629476f800242323b5c00126e51d9600093a48ebf00049cc475b80024dba3a7c001236d1cce00093048e570004925470f80024bca1aec00106b90e1600083848e13000498746d18002494a366c00124a11b2e00092568933000424c46c5800242ea35fc00124b11ad600092308223000408846af80023f4a331c0010cc5199600086d08cb719a45e546598dca0df2328c34b07aa4e9c9de464993f227d44f089bb0a5e1322317c64f0cae1a7a2fcc0250056132c1144417882e212205bd3bf016d13ee27d89830b9a26122f9c88b0cd2277a05bc38d016e02e41ef802100ea05222f8ca5b0b9a297a2f7cbb30bb229022f6c349073d161e20286688a2f108c202897b276e223a28aca010a86338a283c65728fa51aa27dc5d50bb227b224fd04f08f7000407e901688ef1754a914417882e18da22fc3932a1e108a22ec5db227910ee6ab81d503b6395a115cb0104563a3466d8e58886b0004378939885370a6c11c441783c207d43998dcc84c3131c921851711d214dc32b8260880f078474641d3880e074c0f681e103ea370a0e9c40703a63aa40f48dd4880f101c20b89291d39105e0ea81df1b89101e0e98f0c871f0fe44be435791d209821a2c0010722108217dc5db0bb2276216bc6651b110a0e00085a11eb109fe5248a5b143e289c02a8a6a84c7109478842618d5e17e202ec49b00b902be36080ae849b18b4317422b83aa35ea0a1c145028501fe03e807e8153055c05441af8b0e23420c8c2d719d503b60ac87ce815f14e420b407f80fe26ba054c28719a1017626b80f1071e4c82022c10b0f5d000e0ff82228003011402e80a90006000442d40458152011432886492ae21a92054c05d04c6013c025800301da2142000c58300010176a47805d008a194432488a10d49000632487090002117475280030eb6064202ec6bf0df60114aa981030d7e05d43e84045808a02a4366836d0e7a02bc35f80a90df2017425880450d9a0db41b5817321a1064632c86cb0b4a443442e8cee815f01741159496808b0174008804506ca4c4402e86590d961d6c2d680ae8023160c008404581520112057c00310ba32d2054c05d0dea523a02ed4ed00ba4ff400185e5015202bc32d86cd07b21924385805d06ce0bec000845d0cb2192427b89d1292a3022057c36500b902a602e85e50d7e09340b8800310b61f4202ec05d0bca02bc05480030d9a09844da889b06e102a62f28003000211744f3885b04c2064461d89b5087602a408281ae815f01742f28003000211744f38261032226d4aa8844718750176aa985e50006000422e86590d9a17b432485f300ba0dc491484f704c1017635f86f72aa61794001805d0096447c0578261800217b4a6389e6815f000422e86590c924a4446d405daaa60a8c2f280030002117432886590d8a17b432489e713f6216c0c88461086a274402e89b5252202bc913834318963fbc4c3424d8ca2192408086a4835f000c0008cbf00c6))) (q (q (ReplayFast.packedGroup 6 0x34fa1a8c72b28490bae3398000855f22246e042638cde1dba11dce65088a39da0fbc8950796377a00ec01d0ffd03a65d48a3b17162b8c36b81f6817f176c038408d880a399a00ec01d017d014e3348bde803b18cc00e862b00a648ec40b808d022a03a42448025005622640c940e9a4760074132897102d203ec46d40bf811a004c319801d0c6a18ac37285830332177c132891d0b8e546c8fb8350811b007431986350b06023202ac5af24e600fe009910c803b160c3c94013817e18d4319803f0026160c132879310c1004e01f8013003a02fc31986351086466c0cc80150476163437780c500aa387caa3869301d108ee0628055011b21842f24055803201944208865108e214480880552a7a1aa201fc0bf007e1bbc2f28199002602fc01f86c10dca1bbc06286f10d8600743188843233603fc11d88db04c60232062c671097a1a44861873305d64a52046d21f01fe1b342f785df09d202349ad80c4811b17bca9e808d084a3c12131c67109823fe42dc85ad265a4d6c9ae953d084a46d211dc01301fe23b201fc03f0bca004c07f80bf0c66404c033837c818b1abca0891b304c653c421283d51cde10a2046c69b05d500fe00980bf0c6219c40cc858d0dea00fc2608ff90b72227c4af928f0b561afc080808d158500fe00980bf0c6a18cc2c68583007e4cc470f90c30bde234201fd19b017e160c3108843285218a2009c01d017e18cc31a86311086466c0cc85610b5e16e411d80c50bca0abc430885906a2004c01f88fa802705bc78193db00524cb40094351a25618240b481470ff6205201fc4250332216431986350c6217bc01f932d113e00ac83387f905521d3c1a593fb0de21e0a01fc19910b217bc212803f0026040c3fe834311e60d448da819686a30f6c15487f8855f02fc3188561233616e411d85e5003e019ca148793265a004c157801527b50abe3c9873d009e012442e884d00e2211a062c6932a8e0cf411d80bf0bca0314333879302d2236a062c0bf0c6215845b893c5047617943499547067a0bfc2dc85af003a18cc31a884300a219c48cd84d10332123432480150bde11ec9ed901f243e05440b78351055e0fbc15d876f04720cbc27283cb085a444c70480c51ab635dc6cc8d3d1b4634b4143837b01d9031604283fb0942149c3dd87b70faa1cc42bf807101890fee72881a71da90abe7c982af1afe3e3c6f080e507f50d461ee87e2847702fc31885610b7216bc00e8843233606642c186ef0bba1a5c11d8649002a21fc2f7877f07d503a68cd801d1086033e354804d937627d44f080551409007605f86330c6a18c442186712336007402680cf10c218748d5826500ea00542b085af0c7208ec47d40cf809a007437380bf0c6618d43188621108619c48cd8199019e18742f280750aee160c37a8697033a15843f385b90c7217bc0748805058e27d44f0852514090b1e1f591c30c6d033e06785dd23ed033e00e80bf0c6618c433884be809b01340338065009e012c8cd8223270a0054436404d809a012c37385ed18fa02fa00ec01d0bca033c026804b0dce02fc37a85ec84ff19c49f18c4f0f32551a067c0bf003a18d430e81012a8e1b9c3188199019e4f8c44f8810819f02fc8cd801d0c6a18742f2858300ea0404aa386932186210c2d785b90fea005447d401d8dce02fc319863501fe007448f837c80e300bc72485431f750076038801d2a8e02fc318801f23ee177499693e280e303fc0cc8b710d5d007637380bf0c6618d4421919b123a012c00e804d019e1bd448a807106a2108c431886c819f1b9c05f869b03321bec8c482eb0f3e177a05fc6a71df602fc16386710d3e1a4c067823182021d2a067c6a70ce21a7c77d80bf058e040411880cf0d8613cc13f80b305ce00949c69340819f1bdc06786f884ff08c43538efb017e0b1c080836b0546247c2ef42318d4e3bec05f82c70ce213cc035801f0462181c234423180ce01a40358f32817f02fc37f823102ea1792118c7ff0d4e02fc48583410b7216bc338869f0d26545c8cd88fb002a464205fc5dd0b1616342c185770b7216bc338869f0d261a9ca8b8843233609fc965810111f600542f780bf079a254c9be82312022230c01180210a0e4f74373835100e102fe4a68885117e24ac05f897684ff17742c185b90b5e19c434f86930d4e545c421919b11f6005480584fd26224b4435b83df04fd13f6a8b85830b72466c338869f0d2616bc47d80150bde17742c5858d0d4e21fc1f591c325f6443c16b83cd09fa1b6c20048fb93ea1aa44f089f9246e100c652487f802a17bc31b44fd8b1616342c186a70ce21a7c34988fb0b7216bca8b919b03321bcc15187092abe13f448680250052114c35b887f0e9e19240cd8448921b1c249a086b706c60d74324853b023a1122485c6a70ce21a7c34985e511f746248af48f98bba15b4258c06d24260052153c4b101020a9c9a248f58da2433a05fc4ff017e11d48278df31a6e37ba458d11f0fcd113624a84d7234611323c9c04b226d00f601e8b5d25022f7201ec93517ba19bc2a0870b0cfa2f6c1ee8aa50d061e4c3728011049a1bdc8fb83a5076a2ca401e88db15ea0cf484a479393ce2f3c01d8a9b149d1c3637287928ca308441068145083d10f621e801484ab2e6c4e782550a2f4a04036425584aa2e0c5cc8b9b1162) (ReplayFast.packedGroup 6 0xf22f6c67915b914ee84285370bda14ea24ccbd904fd0e065eb849916b600f42a0801d17aa27945e6806d0d06293454d8380893312648528bd689330fa45eb438f871e262a1dbd46f24090e3e066919b12fe1504939801d250226242dd8983071e2604341826d130902060408498803300641db400180320002153c019054d0ade00c82b68dd7006445646e18032226231cc0190c711b6e00c88908bf300642fc4659803219621bec01906f9137e00c84de89eb006427a46d58032218233ac0191319192600c87d08c8b006447f418f8032063a2e9c0190ba50f3600c83cc866b006419a462980324f3a30ec0191c650b2600c82c889c70064271460f803220ba304c0191141181e00c88da878300641e045ed8032410a2f3c01918d5173e00c8c5a894b006425245bf80321dea241c019090516e600c8c428b630064542459780322892057c019015d15a600c89628ac300643b6453b80322572292c01912a5146e00c92f68a2b006499a44f98032253a261c019213911f600c893e88d3006449d431b803224da13fc019126108a600c8920833b00642f341618032247a06dc019122d031600c87fc816b006448840818032130a035c019045101a600c902e805b0064016406780320202032c0c50339013e69681e319fd012e34b836c80931a44263851a803f076c6e7401b8076033200cc01b003225a200dc0190036019418d8067003e088a00dc0190092006c0258885221e25c449585db06360864441404b80320c6c00fc01d0029006e00c8049009611f4106888480330c6c03380650036006400f8049009601ac940804f0446064c03480db04fe16fc39e80b508ca11a443988d911be14540b04469863601942d78067044611f443e887910ea060429693ed286a1f843f288710eea1d4485a84f9287a21ba13fc01b25020064027819300ca019c11180490096149206dc01b25020064027819300ca019c11187010636007c035918f0e7a11a429e827f191501a6939801900ca16f400d9281009e064c0338223003e01ac23285bb0092012c30280cd01b6338a027c04f24e616ec446803a809f49cc032806700d24a0403588a90092012c106831b00ce0194027804b11f208b2292c3df0199141e76085a48a073a440f18df289f30ac419c8693228113ce7cf8e8b0aaa3e9a264c56d0a7512be34988e6890b15546f943e39bae140c7a2431b909a019c0328485045a21b418d822303fa2a0c42b84af009e012428c884707c616c48cd8844895f12140328067045a21b4027801f0092012c03585dd0b7e1464426873d0ada119442388510b9601c2242c485214a21b2242c485095e21b400d80190092012c939885b041a16ec0cd44af87d221b2242c31b0036006480a883308fb012402583de863721b4033806508fa08b400d831b0032088c946953b033511f618d801b0032012402593d90f8e20ca18dc31b11821d843b7431b88fa20cc269885700ca21b4027804900d21aa420185192412211c41c83430ba20c6a23ec86d0092012c0e6847d12f64d8c0e6910f10da16ec42d447d80ca23b2204c6771fd90f8e27c8fbc87c337642818f6687ab24bc10743b78eda1992159c67f0566198a134d4b720ea121423e826919aa050488c43998d1649d2000c6730e06000442f43879a6e17d437b4383898e25c434887970f650cc6627889b1a190c6e1998f5684770d2c1f483d482fb07341db8197044e0fdc0be82190fb63a7411d8011120108ee1fb8219039a0edc0cb867d044e08ec0be8aad17c23f9c3ca871b066245a401e85af11de47b2127c3870add08ee1fb817d076e08ec2a781cd032e0fdc11383e28477153c0e683b707ee089c1f0824f06ea102409a83470dc21e448068383074a108411d90830731093e1fb82190a9e00f40e69153044e0fdc0be87010cfa093c05b83490dce47dc41f83ad1162389c34b85390a6e40cc1cf9101205a08cc33a918f0daa410c9e884af0b420c6c18f809c849f2c741278a7887ef1324380867d07ee0eb41a4803b0dce47dc35b88b10d2e0e7c880863120590fde940867d1326132427989c507ee27bc4dc878f216a20ac2ec86690a8227f2264c4c90a4e4292264c4c9007a27dc7fe890f0a4a1584496948d0a0d15861f4890e8a0f033449689c507ee141a264c03d0dca42949398541002216bc4fe913b0dae149c4fb85c10a5a13244ee867d2789149e008888089931324a5189b907f223944e245258b5e3eb2283cfe507da264a27ec579100112d674281cf1e010e660668399080a13f425a801689fb0e64066840511c6005a25ac5db0bb253944ee4399819a074c77f822b25a20e6217ec4db05f90f8e06688ef0b2d07461ef92d103a10cc675480cd016e34bc04185cf173a029455a42d1843203320eec8f50ad24732066c0cd0cfa2992066ca65019a4a0451440cd94ca49cc2d783b70dd61c044c38a0b07c60ab401e80cd22a624b452e860f10b2290a066c03d0a82298c34183b70dd6089c33787011416261c51b80a5019a12d425b8a430d221f7c2438a61295e11846c08d4703ba111c6b140cd8cd617ac4c383e3055a0334322872714361de43d6869305a21e24198931914c113ce01d8986897f04548e044898022400223dc0110ea911560aa9234885b154c65344298022224a1fdc06d29de00521edc02508aa)) (q (ReplayFast.packedGroup 6 0xc440728e5d020e0de41bf85211d5a05d4482849111a62492072c121013e010429e808581f607fca6e40038a7a03ec0bb808500063972042c0c108c602141bc8520818314f410182d4810b14f407d8177203e17fc1018463087a0dfc2c089051d5901060ee8121013e14f40d38821052e02141c58e5d081a054c0d38121013e021441080e50082077439a87431012153c060877306210306090809f0a7a06fc1d181a700663bac060810309de1bd43ba94651db1030621e901e810b048404f853d052e07740d3812b257a397404280c10e6a1d0c404854f08790306090809f124a20840ee8f79263502160d3809f0242148429e829702564af472e8821010a03940ee8375044605dc18881470e6a030417f8424828f069c1bd8ead01ca01040ee8375013e048401987432706202441d83bc8257027c090852102ba14f40df83a3052e208404280e5008207741ba81a70066040c1bb84ef1dd608843ba83fd1d5a1524181921f0256153c39a81470e460c4424a85671ef90ff6090809f034e06fc1d183750eea3bac0ae882101ca01040ee8033097e1cd4398872313620ff438f84951db239741888f7d0ace408225fc09f1042103698d8f791dad0ff60ae80e5008207741ba81a7013e048401987430e4626c44048495077b1de476c4377813e048429e8eeb020601dc290815d052e208404280e5008207741ba81a70066089c49282011ef239742a480c3077a08e439a8f7d1362186476c42978242027c29e81a708c60ff4290829706f239740b483770242027c116853c87fb027c09084630a7a05d41fe82230bfe007421e43fd813e14f4081843309dd0a5e04f812108c6208429e8521052e0dde081842b09dd0a5e090809f0a7a069c29083791cba05a41bb8ead02ba07741ba822308563acc66c829709221c7417f945f025601b439a854f0b021f542be831083bb027c09083fd104203940ee43fd839a048404f81a705ab14f407d8375267a088c80f81690a4239741bd83791d5a118c18f88ba83bb07341ba81a718e6048404f882105aa0c4449281f103ba397216ac121013e069c1ba8821010a010429e877b039a0ff40a3876f1cb9051e090809f0a7a4f9c0af81a7006605a41c5814727b614840148eeb09de0a44a3984bf081a3b6487385431c8a119430184d105aa3aaa1fec3fd08c51dee2a78375039a04d490f8e5c8ef33df42a790208eeb0a44145852106c63aaa3b9c5531dad1dbe0f88ed68edb069c8f54769920e170a3b0c1e708591386371875682c7058c07a84e08eab4edc1dd91de8ea3042c02181cf01ea32ea261c34f06d512fe0af80330942231211ac23505ba47a21c8c20b0722477a24bc29d01b50a9615284c286bf0a5c06d428183f212fa0ddc81b20a900c6112863b019a477c1138031014302840dd81db03be34843668db88377075c3668d8881433c347328d4503e21b346e74031844e477c112810f0c7603341fb8031092e010c050931104323c3404a8f0903e205642a98dcf012606540c985a103764d240788f0683770a040dd8ef506ca0d7c1b388550cca0f4c4ac8eda83771d54148828707a6339c4c78ee28143477c1138497019a0fdc05081bb03b63ea2050c22507ee089c3a8836523be125c0218031021e18ec0668f0d012a3bd498881f102ae1d547848dcf0aa6024c9a4819501c603bc050918522ca339c34c84c71fc20ba44b64755851a0da476e4751813e54ac45744979cca0b4616883f68563054c0198043092e55b2112c0cd07ee0ac41138225111d1d2e6fe81a71a410ac611380cd05621b340e942b18e0a1c0c158473d83ce37f462881a70d9a3482112d1df0456089407d8e5f0e671ccc0f581e71b711cce6e281f11cb11aae35581a3036a382a209c413082a2b2219acb551f050ac64938c6884970cd4158867f1d2a0bd4058824b00cd0fde1fb89fe8e4f14e401644dd938227d426e866f13de1504939919b21da10443d9880d0b76095446389e313e2188415289ed127221a446584fa89bb0fe4337867d0a8249cc4c8919513e617ac26e8255233627ba26ec2ad13b219ac26e8a7b10b9072634886710392430a324c3390562535a2fdd28f04591676345877302d905fe0bf90ff0a5e292a26dc59d1f2905fe0bf91ac86fb0df403e864881472b5c051801d00da1aa2051c5fb01462dfc56c8ad715a2466c566801d24e62b4c2dd826d15a9028e56c8a1309b62b4c2ec84230bf6333c56b8ad101462b54337838281472b648cd8acd04da1a0c05144db803a2b5a0e8c4db12ae04840e8450992e6428c28446ab9d3a06a470e45fb880a17ea33cc72b038d17b60ba901f27b603ec95f950e89bf1a544e444698752092c1cd43bb8dda2042131c4df08d108ee29883c1077500e65ca870104762b7433c8b93214a0f741f483ed16862a244e685ed066600e458c83ad0dce47dc34b910110a60a54431842284772e5411d86ab04c628c403689cc84c708ec5a186ab171a19e45c98683214a27341f68a9b151108ee393834b29522e5433791bd0ed2098c2d1823a8e4f1c9c9408b948e4f0e043558b8d16860fe45ca90a524e627341ee85af23c11aae00e803c8cf315045ca45ed972a17b433c83808bdb15045c983f90d56208c7ec85ec8d571b5ca8a8411170117b64e683f90e0219e41c086ab100617b233cd2730b76) (ReplayFast.packedGroup 6 0xc97c803705c20e34664875a81030e842168fa480d3113c1ed403780064be401a83d7006e1b3477f8cc9198610143234037806e000c97c803507ae03b403480f301020aa466440f3800603b40348691259502061c692cb097a4be41eb867f011603e415982f10102087c84f915d087a274c37584a30985020611685ff02de385a034c69300060e349d992f9006a0f5c07c808500d219746398cc9198633c407983b9043e26dc9514069810a4be41c6867f00d2025c04080f502221b9421e40f5869e047c29a801481e719fc116824b2052190421e40ed806a313c968820e80d346c41898bd8806f00dc04284c4806f00d400192f9006e1b3496c9395036217b41ce403780064be401a808b01f2083c01b822d0bfe0c9201bc46906921b5421e86ed0b0215bc2a886c7075d00d600192f9071a03e407a81050406082c9fd812101e64b2c20f81391e3e39a401a8c4f006e11a41a484bd0cfe2ddc83e87f1205201a41cf403582160dd41c684bd25f219fc07c956905c20b9c3fb8edf0e1e3bbc9f18f19006a0a2c78a80f70aae03b424a8f1d188212b40a88157181a0ea477c4139800603d4082838d01f24be404b820b27f603cc20f8349259612f409093b30cfe067c09c82e10fee1c3c9f1815302aa051c1ca866502221a5c22984c882ab396c1c48e2a82a7000c07992cb25f20e3433f812102720b8438782e72ad203d40cf81050406082c9fd841f06ea094c0a381cb21a606944b58dff050a12540aa8750828f0d94431413981ea068c001810504064be410593fb01e6107c1ba8121039a0b14627813908aa1d1c3b180371e7248ac795836705ca051a01bd2f908d24b2c1c6867f01f20e541c48037046e1f5c13c811105be11f2079c003071a03d4082820325f219fc18a831d01e60bd462783671c0a068c0a3cf5308823dba09cce83034639a2079c00301ea0414101838d0416048464a8315063e4be4162956901e604e47348e73033e37fc22083651cf104e609c8eef1e263c6476f849b01ee119c0ab81531df20d9471141399efe055409c8f251eca228c7ae4139833e04e49158e2906ca110479341398eba1cfc09c40f39e423cc47368ee51e7e3d0c14580f30086055499d8745027310f42a781388243000c07a810504064be40d88e1b19220b9c1b28cab088232ca082c6cd1dfe015e38287031e6a015a07ac0f5000631cc36682031d4e082c72e815500864be49fd81cd071a107c7f7831f192a3acc7bf8ead17b23b2427a8ecf050a041499d843d0e8a4cca07ac00318e61b341018ea725f2022c07a8eb7070a0e245ec827f087903d61d284411d660b94173839a806f0e34366841d259612f4348880e8007000c01b80f50242000c01b843d18e61b943654137920a16043334121800655d401b800301eb142c1b28eb7088a3a9a01bc00303ba142c1b281dd006e185c00192d110ee04dc19b8ec3085900de00187a9024207743408697072207fc01b81a10aca3b0c00d403783ba000c3d481210d020e4409b81ff04de00dc2ab8336806f21dc285847b02ba126c01b8157008603d46a6881301e20cdc0a3852281eb055c021850b01ea04e43a281472675068678a81a11b2d07fe2f181dd8242000c07d816f0406088a0a3c28d06d2051a0dfc6bd0d8e15ba090c1210006361c0d08f0b25a23a240d68f8706ca3dcc0df837506f63cec001816f03ba1c5c4c741bf8242000c6c392d11d1206b47c383651ee60da4796828d021606fc0e6931c83bb110c7aa41bf8006361c0d095751e15057678981a11b1d051e76f81a11aa504de69581a11cd104ae37280110df5048600187111b4e06b47ca8365085e3e02072c6c10e1103067b5842b1f01015e3598a5e8007000c29e80fb010a015c072810b01820734101846306f20dfc29081750bfe10f42a78121120a12442c087af062104866ac81a71c550306492853d01f6000c04280e501823baa072cdff034e34aa060c53d044605dc3b0831080af000c29e80fb00ae118c10192bd044605dc18880e5034e34ac0608d97272e43c465440c18a7a03ec02b8463000603940d38c151dd2080c80f8521267a0302072c53d01f6015c23182030446054495e80031bfe042c072813703ce394a072c0031a2a06b41d1853d01f6015c23192bd1bfe311c101901f0a42088c0bb8311267a1d243ec8ca91efa030606092270f8237aa02bc53d01f60394090822d044610f421784331c6a015c2774121824214f2072c53d01ca04860ba842f0a41039600181a70a7a03ec1168223087a10bc21985211ad2015e06285810bbd000e29e80fb0006088c10184630e222492020c54309ae00e2001ce131a7614f40b481771cba0c440018041044d000e29e81750a42384c69d81bf0746000c75580570183110c27740038a7a087c0b48e5d02ee0c440ba8e131a76000c07d823f06de1b0c36783491dae154c78b856f14461754596405785c60d84a089273101501060af8121013e14f407d8003037e0e8c0d381cd040633a423189250e8e154c3c5804102ea148421583a701523acc1468ead1d560b8c7cd40418242027c0018ce90e821ce482a8e450e8e1e2c3a2804302be06fc1d181a700660104290836305923aac76c857b01e23b3a020c42b1d660a9476c829300ae51ca001c121013e14f40d381dd008203ec06084630006)))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc55490f90cd604cc413405580aa0eb40ce422f8b5e05842ef419d801616bc939822517622f7c341801d17a211d40098039096e175c2f58b2b0a960ffc452953d11ae209c55482530c2653cc2868b6101761dc4257833d0546407c0ce4225803a1a4441b85df275e238424540e9aa26196a005c00b0b5e03a42f1858b0b1a16bc93980130442181c88686a70c5e173c24b835f018a020411e4219aa1a141a105d04f26f65122074c00b01d216349ed85af0bc503a600985af24e6443400581990d4e086c37a86ef0b4a1b3c02580130b5e49cc105801d2a72176407442178be6209c3f789d52126280a105ce61071d044e353869f0ce64622074c0e9002e16342f1811327b6005c93980130d4e048c93889db13a903a600b858d046e03a410580170b1a007435385e30436181c2d480fb14aa17ba105c0e9003a1a9c377877f002e36f4353862b003a4cac9398837227d03a600b8219044a082c2f1858d09c608140bd858b079a19cc3cd801724e6004c10b94e7275e4eb4074420b8b1a162c11283cd0432005c117820b00d908be0cc86970f521bbca8685aa844b089400b858d045e08de9ed85e2845f163430381990dde0074318801324e218ac1178219002e49cc2c5821b0b4a178c2d486cf042e539c07d817b18aa03a64ed80e8845f086400b858b0b1a174c35386070c72086c93985e30b5203ec74792a08433162c2c68219045e174c353858b0b1a174c34993190026005c939910d0332007437a86ef0c5618d43bf8709000612bc81683ef1f9a0dba117c219002e49cc2c68199003a089437a86ef0c621dfc38483ef069609241b78425046a3c42112c58d0d4e4f6c0364219802e162c2c68199003a0f3435386ef0efe1c244ab820b82262492102c693255220f430341ff879a4e02036c5e3002f162c2c68013003a16bc2ee80b70cde42942dd85410c7208140ff8017041601b446883cd27ca09541128a5305a608646a74225844a208c836817fa08a05fa112c225080616743348ab0844b28642c38afc841727b44f189f30d52276429688fc840b02dc102951a83ff17bc42e806d87d201b200bc5dd11a202dc2c6858b0cde18e42dd90a50bba004c00e820503fe4a0400b41ff879a4f9436c857703321bbc34d8dc70e1207fc354868b041608941f88713104a08bc21190b7083e083441f812f0a52156a117c3c707921afc8a386ba844b074c108838e84171dac3e685790fda11642674205816e1504337858b0b1a00744638dc7101907fe1f5877f0f9e0fea00bc6b70552107c00b40b78b5e162c2c685770026007405b820b13d627d44ea82050a560f340ff420b816e16bc2c5858d0aee004c00e85c713d627d44ea852b0bae07fc4f085d3079a10444b886a9132e280c05d868b08061b4c23090b10a8a1f0c3be40b78b161634009801d002a171c10583cd016e44fc2e98971098e371c07e937b0a4a3b042d6420b8026171c00e80150bba162c35386f50dde18ac17b801d227e20dc24585f905061b6a05bc58d002616bc2c58577003a02dc102c9eb13ea265c4ea86d90a5607fc2e986a910321a2c87c840304a6209c4128e3b0f0242dc50290b1060e02ec46389e083ff048c3538ab7140502de2c680130b8e07fc2ee858b0aee007400a820527ca02dc09186a714b629a451d8a510c422af2102c1990c6e0fac2d08e8f05ae081435385d3107e1002102c6ef0fda0fba0ffc1990d2e182c3d486ef080d072e21184210d3209d41cf81cb19b907760ee85d50bb22aaa0eeca090b9a281a0e5c31f25d10196338806482cb1b9c0b241a98d2e47da0d2c40f0449068e0d78644834307ec113419fa4e21a9a0b2d1f70d2e214a0afc69723f5057679e8f57060637920abc53708b5055606684130061054e367853a828f1c0c1c1414381e211320a0cfdd04c104e635584ba826f05942be40dd81ba3432090c63b1001047e00188208223159427041058056137a07cc7a90e9d03de10288f080ff01e403f40f58dca162403e8141293103ce0af81a923d503b62e5845081cb0bcc70b40c181261efa04bc7e30c623bb2045c3351f09020647986c30c121be2034c6090bbd015e2b684fb09e6137201bcc73006b1c0402b400380064be401a803705ce01a43668cc9086632aa034c00325f200dc1738069010a02040458c91086232aa045c43d00064be401b82e700d2021404092d121a6025c170956901160e340a280110dca0304367827f06de2f641d980e50642139c2f08bdd0862250a072c0f9259609a413e40c1800600dc034803525f20214173866506b6099a040c00300d24be401b8085006a0b9c284836504cd01a60018037006a083c0608ec5087a55a47968fa91d124be40e6808b01f201a40408fa080d30b9c7aa8e8919920734162821f00d20394372866481cb153c66480e504fe39041178809249a1fca060c0ed01ae00d41078003071a4ecc97c8037236a025c17382e1011603e4060843d00d203cc37280f5043e04da07acbd9064e09fc329866481e7000c01a92f9012e46d4076843d028632b2034c6c30d9e1584034857481830e8411685ff02de396c1aa86c30aa231ec06040ed806a083c00192f9236a0e3433f80f9259603b4079822d0bfe4d0c0b786b9055103ce107821f213e10f41548349134215cc1d4890513a612b42b640ed806a) (ReplayFast.packedGroup 6 0x63a057c3a90756019a054c6070d4d02262bb804280bf02bc36240458e9e1b6c00c4043801e1bfa019c13302d205d40b7817702a201ec03e8109024e087c0b680331a0234a468f8d271a5a12840218cf5011203ac28280c30b361cd4268879d0faa044c2bf404381be0562019c17702ea05a4084812702da087c03d813302de05440228c111a26368c019805f0a9e155c6ca810b00861ed4287849e8087366c6b9804319f6334c05485050e6a0cb44d88375137a40846d2410b82ea05dc326864f0d761bfa02fc8090e8a1cdc02f80a99b3633ec669850525fd017e06f87111b0901160ba80451ae21d846bb4045821605a4099816f02a2017c6cf8d17094201142a785551b3202a42bf81290fa502a62a18d910262267494e405f821605dc0ba8169021205340b6813302de054403d85530a8e1d1c3a4878b0fb205c4607810d026e017c425842f253a4c941d380a91b0619dc27283751aaa0c3438e41718266042c2a985470e921f64250813682db34746b38d650ec235aa0acc42f1a41049e099817700ea01f432c801a82130564099816902ea05bc0bb807d0886342c6b98d1f021212846bb8553138e151c3a287a30f421f24268812682b305d42218d70829b053410f83f702da05a4695815902e2154c6d3417182de05b40b48d2b02b204cc0bd8ca71dd505b60a6821f02f600ec81c92730ae105660a6821f02de05dc6d08d1303560fda0a6c1770bbe0334099c169029a07340b4817500f6056468f8cf51a5a07b469080df026505660f381e502b1037e87e80df244d05660e6817500f635dc67f8d8902da489c0ac416d9832037c0acc4431ad5037e18a867301bd05360f181eb1a5904ce2218d1c8227150c691932508ca044c69241279a16150c6b6932508ca35bc089c44b272101160228d2c821b35c46c5849d026d03b639981f303ea07b46d940e983ea07cc6df40e39b9207c472e40cf9e9e110c31e40c589b638fc0e08d7e817f1b3c12740bd9f5207c46f140a5a7f60ad48da814d011b4e848e240738b92063a037cfc3037a1d6202bc107024d014e10881d30199011e33884f6807f52741f5403988ee17c2017c01d001e1bfc31986350daa487c318801324e218ac31088f30332040c9ed869b0d3a05440b787a705360dbc1b6823f046a0f7417186bb282250b4039803f00a6108435a83e9118e011c01c80571762176c0178fbb1c920abc0dd90ea80af02fc5e48719153d00e612a80390bb201c45c5404794a228ec02b8a45008e01c202bc461005e2922029c023065e42ac19593a327aa014c02ac4051441014e3fc8ccd03ba014c4a88719014a1d2c39e8a570aa63612029c2550bb2173451a403f80460e3c01f90ab06564f542028056807f0e3c1f884210d6a0fa446382fb0be6209c859821713d20a3c403400f8bca0074007803f020603ec52a403f8d2205d430382231df64224089400f875a17942ef800f02ea181c9a886a7018a0154037822300a20074009803f0b8e3bec2d6818d09ba175c77080e703fa0a8c0e6862f12320234247802b04f6014c10280ce811b0abc7338e4907fe4872037c175044601444f040558c0e1a9c2fe867d2719014600e80158a2e0052007c5e50bbe040c11080fb00aa01bc007838f003a004c35381230c5617d425780510c4200fc36b808d0d0649c40388a4b142e294401c80ed0b760e02046c013142a28bc52290f9104e1fbc8498a3c80a317bc2dd913e808f175c52d400f80de179408180fb00aa1a9c110801d03321bc4458862b00a217d4071803f001e176c02386211f760abc7248159011a02f41f082b1050a0f8a05ecf611f723d0414284a1269102363428475103a37bc82981ef104a49d2007c5e50bbe088400e800f0bde17642dd8bb8801f01bc36b85e5020603ec2ef8055095e1a9c110801d03321bc4458862b00a2188431380ff01c6004c007825513b22b9c0b68a950ce63f22007c6830dae002c009801d001e1aa456d84050e262bbc41185bb20da05fc574400f8dae10541cc88272166184481a825704b611c4239808d060602f40078e74811b12146e0406f8bca040c07d8055095e1a9c110801d0c5617d4091801300de02345768b8913be2edc20a83990bb21b64411816d1fb22a7424986ad1795023604683ad084902362ed808c80df0e3c50e8a59148e299c51c85d70d1217a425b84031cce04342118a6b2412283a02ac5e50bbe040c3538221003a18ac310812301f601dc03c8175007e004c12983ad11aa270c6dd863907e21c1c89f8055104e19a40748bee80ab1fbc859861118022f7c8498ba880a703148c4938d065d00fe2f281710332004c00e8f2f086a04b41b2926d06ce2464014803f08d61a9c77d80c523124f6c2599089091d00fe102806f0225002e01f862b0d4e00fc71d800b0532014c2f28103045d014e01f8e3b00160a642d7858b01b6178a005c5af24e6002c01f8053070200745e886d91c76094c347862b1d821bfc7ef858d0b1608645d881ff0ba6175c554881915ed014e2d7927300261644886403f8b5e49cc0298225007d014e2d7927300162f7c02a801d17a21b740098039176212dc23a85d70266188431892710bea20743d8905309aa20947bb842f00a504ce2d79273003a002c5e885d7002600e425b805517be1b742f586a70dfe16342c585d3079a)) (q (ReplayFast.packedGroup 6 0xa2201bc63b006d03566db81b6817300042ec8bea81331b8c9a984570e9d020e36893dc80cb000430640539daa39440d38da2807f1b94008837c805f01d403c83f105521a4c2e994f8800300bc85283e900a600fc0008083084212248fb4001807e01d403c8001214a0fa40cb802f0cde19f438086910f66174c243842302ca069201fc541214a49cc3378001005e1c0401f90ed0c8a04ac03285c0807f000405c90a507d2065c01782270cfa1c04041842108461b9c8fb86af0d2e00fa041d0a507d2035402a808280a749cc000802f00a605f42e04053a14a0fa40ed8099025e041485283e90a8249cc33780b90cfa000401787010dca093400880f502520d9437b837d2276170429a889f040a04841f592f909d2014c0d78650825f42941ee85410cde02e4000802f0ba231ec19f8b530dca09340088181074a1bdc2058633025e526204cc1db214a0fa41ee8541013219bc000802f0e02072463d86e5049a0044094913b070214a45b68bf317e22cd415681bc839307240ed90a507d249cc2a0866f017200040178701020a1b94126801101ea04a41b286f706fa44ec1c085c10a6a227c1028121113a0fac20f84e9035d076e01781db0075072685283e900020fc406a825882fb1a4433e93e9117a072204cd2810132153c33e8001005e006c540840502f9026633e802f0132150455f409983ba19f40178aad0cde1c2c94080b90cfa00bc38086e5049a00440ed913b02520264294803d150229e436983f3068e530a102c001284a1cba0eec67d000200bc55a41dba14a070600891f6837b17ac3c64121a07e086c8e5410d92064f4206ac67d0e0202fe35b863102c902e601783f6807f0004017803e810700040178227293a0b447864001821a0002024c35b11e500063378049000200bc38090a524e64a04293822705a22594786842308421a4c37380570b3e0f0202bc0570cc6048415e82b900d50126202802f019900062639273214a1c1c00080490d2215e2024d273021a00042d0802f0e020124041883f081d0126086800124e6505c8528707098e1c0400880b90dc61bbc3ab869100921e5c4a540b9a14a043493980010e0e131c38080570379020e2639273021a429438380010b42076c2de80830dca1c349f8812b02d602fc85e4083805e033411387010106028484186e71161020e01783f70106027c01783f7019a089c380883f0062176416b4083805e0fb40414001805e043411387011fba490c36088b1000208ac0664001800204349408900800304343809273214a1c1c01784c70912000405c842309f2070205cd273214a1c1c2de867d01720352000d27324861ea401790a5091204343808fdd0d8222c411385bd0456179c1c781dd111e000405c41dda4be28820edc1db084a1eac21041db8e0220fa0e0c6910cc5035626380d4837b1a4427e41918d861bcc1b6410d821a42920c7c6e5031d0436939802f0b7a0644082c02f007501ce3718104805f49cc017806280cf0434033402f805e49cc2ee80728377088436a810d91560432051c3f90806028a0d7c693116d00be33e953b24e60efc0cf85dd23ee1084337801d001e00bc3d985ef1e09067e03685e480d3178c10d80691df5067626c8d751ef501ce93985e50b7601cc028802f0339041e31880170085018e00b85e480af009c010872b00d5001610d86a7002e17940078123003a18d4319801326ce067c36a838f033a16ec2d694e72742039c0d780570b2600147ad855313e900160028f6309ae359a02bc5d904a9001624e80051c5a39c42a18056800b00146848dfb09ae154c12a4005800a018c0838d1c835f3da47b38f5f1ad60014718419d802e179435386350c661b54009801d001e171c27d80730cde1a94a3e8f04832b03ec7708d06831f480c23f818e8323149c2e0418f8a623f740aec18b0031049e093815c82ff0d8c8e4823c82e301d485e416d83ce07ac6df41599bb6078c73d414d80063ec475341378ac60eea099c7a90c1904a61ad86648217076c68c40d58656035403540eb84fe15aa05bc4cd005901ce93986e7002e003c37d404b816e0d2c353870500e61bbc37a804a80e702dc313903706960f6408580eb265e01cc1a587050dca1c34395812880e702dc07592810bca1a94338807282171a9c31586330412081c312810a81d702dc353862b0c660d2c31383d9206e1a4407591f728fa081c085d12b021103ae1a586a70e0a1bd407540b7816e0d2c382810b07b2195c3178487032210d41b5410b816e04cc1a5810b25021c1408793110bca182c03a88b3116a1a6c358818f206e1294084819482670d2c38286e50cca0c6c3d48776816f0d2c1b880b702660f6205bc34b06e202dc81b81338cae121c0c840b7826602dc1a5836d0a9a04dc1da81af23ee174c21241378266179405b834b06da15341b892811d620fdc11885f71a1904ce05b834b06da0dc438281370a6209943b4833107ed02de940814d026602dc2f141378de61992099c34b00b60dc409b803b11de0d2c0998370829b0d2c1b692810bca00ec2f2854d00b603343ac91f7084a54f4a59413792e206344b2813387ee226c31b4129aa020d2c3828195274e0a7c484876a824f0c146eb83011bb1044e38285bf058200b2086c0af0d0d042e15186de8213179401d40eb8d4e1bbc02540c382e6) (ReplayFast.packedGroup 6 0x1ecc8ba418f803e07840fa8db48307002c06a415782821bda0a1c2290d9a14f40148448826f04dc00a86a8826f00740e741359cea3ad40f18dd8825f1c0c0c741178ba21f7200fc1f3003d023eaa8808e81df03bc08b41118b4201aa085d3d3030503f6265815681e7117c210405987e20162078c6e504c5033637283c2817f007411d40b9842e04d410c40aba53a40ac27b40a38146005c20280cc802f028c2028016814f1b9c92f91f7026e22c2051c01b01460ffc2018051009a1aa490882188147006c051945f07f20752051d4b50146016e47288e88037006c02d83ff080608643548693014d016e026801b80b61c148da801b00a202fca5a401b80b606240288693039a029c00d86931d6204ac370803f06c60afc139833d29f1029e8da8705090e059202dc0a32a7a01440cc82310d1a531202bc0a70e5a03ca014c065039a09bc014822b0d821b1c4584029839a072403286c703b6130436080570052108a02bc1c90cfe08c2004c6cd050a002422440298646015a004d57507ba1b34004850b1b7a024c087802d032604bc02d82b50bc60982004d5750012024c087819307ba012a004d5750d9a042c11781b91d460f743669575037226cc05c80090bca0194360875f26cd002607881b907ba1b3497586970052044475085570a02050c74f93ad09ca1344275930d0f761ee43ce90e7263e002405582c505960b34135829d01fa0d0c18c8796845f10fc697410baaea4b4436681ad021608a600b80cc817355d41ee92d10d9a16dc1148093021e064c05c8d1b2622179406681e11a42016c11740b9a5a21b342db81b9038a39a411493110bca033413a80b8845f0ad413042299a5a06e473540458cea4d7c022422590861232075d00f04661ba44eb80ea816b1c8405a9088841723bc4b284c71c49076636a85810029074e14b85ff0dea040c35341c78ca6197caaa4147839a051c336867312e220dc0cf81cd27424cf49f380d923de05dc0e3802b04a2093c1b941c7891618ac02141bd85c60dba0dac16f2389005e009801d048e071c11786d9036a010c2c680170b1609e41e685d3037a089433584030d160aac13681d9041625c41148283096e544c40c882704a650c471d81d2848f1a9c0dac62b0c621884009801d04f206d40e3822f03a6424c3f590870f7a265440e880703b208a423788368423412c77c84471e9902f605e8e8883a303ec333416d8dce0a420a6c8e5002903e63a7823081c70e141c4849880ff01fc37b40d5867605b4071408381063a9c6e981eb1e3d020e7da891a800707341138083049a076c0e683f7000603540e881eb0299020e1fb8249039a089c2f3826701720bf40e4859f047a0d2c38291f70d6e1b9c1d680f9010618c4330839e809b01341fb419d80fa01d42c48658809b004c0fb8211003a13741238205033a1b9c371804d040e1aa42f58292848f07dc00e82470442082426e821107f20674208869112e21b0437381af0a3e48f49218fdf08c203dc00b8f9d1d0e154c7cc424789ba08441fc84b90a5e17340ce800b0dc61654123820682bf066405b91f7075a04ac0af419d8026067c0fb819d0533003c14bc6f50766162c06d86a6833b0a440098fe30df61be42ee86350a2a18240ce42938d120fe4a89882729e654f410f42918026066430283090c6244ec25686f9234a0d72146c3cb00950a2e47b91b4833b0f44221819c80034c44000401f83e2007a144c2d725a2075a11ec4210c461092068c41f063a0c7c068823d02650a1621d84b51d7d04ce38187270031000600081328073000401c4283800244fa11dc00104750136000804c84fb0004863427b8002117213cc00114a109d600085f684df0004801426980020d52133c0010b4d09960008ba484c30004a59425b8002396a12cc0011e21095e00083e484ab0004747424f8002213a126c0010ae1092e0008b5e84930004a7a423f8002436211bc00110cd08c600083ee845f000452d422980022922112c001143d088600089f8843f00044cb4219800226ea10bc00113e9084600089ca841300044f5420780022812102c00113c107de00089d483bb000443541db8002170a0ecc00114bd07560008b7883a7000453541cf80022c120e4c0010b91071e0008a3a837b000450841b780022b020dac00114d106be0008a02830300042e2410b9e9206040ea810a830334b40e78d3c82a3313c33c8d0c827f0f342e982c2816700042e3408f800202cc173808f1e2103be91793b723f502de16283ad035e09140d291fb07ce0bb417181b502a203bc41f81b7027e02dc373911f24bd02de00084230eca08a405b86430b8615c447782c71d860e3a09fc1af036a0d2409f8180836f06d40d78349044e05a40c0d109083a0602077c001075a0d241ba87030b8615c46238cb31956305414880ef074e1e1c2208739249232443b680370c3e31ca0dac1b523ed02de22c8539016d06d60d783ad034a47ec17193370b1d069637381a523ed030e0b780c2835f47dc1d6834906de1b9c0d2c1990d2d06061a486e7075a0e7c0be82951c961a3c33d86fd030247ec1719380830312a492e417d86a65142097c3d3204d04a63f49175045504860e981c7082d0416313808f1f8d03566e98105032e03540ec81f7036a06e46d78f2319f9035696880d4820b374c44a8dc925a2))) (q (q (ReplayFast.packedGroup 6 0x1940c6818b0b62006437982688007000c2d0801d09821c0c41f80370e9e1b948418041009b08a400f862310b204a2020c4c1047900de00185a10e0620fc114801d09821b6c01b875526224ff4305810f1fee1bec03e80750e761b8c245801f0ce2082c213830d05ed00de381883f000608a4014852721061084118801f0cfe0304a9e81928053002c02a8421022a1b34424401d803a00ec113401d8982007429882271fa207e49f8401d803a1224892401d83a614c426082271fa2062c0fc80010c3a0e8401586e50aea16640234013a22e07840f981b88017010411484050016004c01483f68027004c10b800b009a0104114804f043e0814a898827104a1e0485990b723aa1aa402f80b9003a081c31586e300fe026200ec0410452176436c8475103a1574310808907ed004e00e83f6801708841fb801d0016085c36c852f006e528c0098205082206ba009c22107ee004c0fb804104521754005801d042e14bc87f871b10521b6411b81dd0e2618fc46e8208806f00dc020c04d07ee007400b82210696013c10f82170db2173402083ff00a61aa440c825304ba38ec1034053802e088410b852f0b9a1b6402793c3083605ec08b820527d202d43d280d7043a14647d181f704e63624098806080831c1410c84190082013e052804c8087005c0c68248808305b40b24039802e065a016c693067203cc8544017833e00a4381802d0bba041c00e800f008623cc31986350daa08a400293a10b4604ec1b7836d046a1aec00b827b1ee900de2028228806b23ac41886a6805b00d401680690b5100d6014819f000a3b84114801d01ce002c09d80bc806703bc0be836a805b01440194029805a00a4036402d8bca00a6014804d00a20014a0b9027098e00b407d80931c4a04cc9f3930a805b00a400e804d00a2001401694172536146432b869506ae122c03c9192805300a40c684d31356512410186c10bba055a016c5830bba4ebc0164033831a0132016c17723de2322014c229003a051c0024009832e002200fc01f02410016004933d27ce08a400280030052018c07d802d02c2183a014c01d007100160028003008215dc009824a800b000c0048029000a05a411180330b72007490f927d072e009c010811900d603e432a883c80670134004800525a200a49f38169267a146c1c593db019d00a60048005010a00a4004800502d24b4401b8229006607a480987f8806700a400292d1001205a4809911280530134002800902d24f6c3139453036900161148005000600a40058e4c80530014114803501d90016020803700520024001933d009e014c36680fb2aea036406f8223006606b402e8057000a002c7b5405d9c6e10dc7184053809e01042bb8037000608a4007843902b1013e00493e7008215dc01b80030452014c027805d001e056431686ff0026041c31588c70bea081415781e3088637bc6ec810324e20a3c7f5807080bb000c0c18228809f014c004933d27ce00dc01482290106013c07f813d0a36407c02e8159035603543cf809d1d0a13c40438443026902763cf80ff03c6378427884431bb2021e18b82e72821020e0298009008215dc01b80030452069c02e816f27b604d4221800f02b101766d881e31c01014e02085770006177c01ac0410aee000c00480d926ce00b401a404180124cf49f38029000608a402085dd02c2160c06d80fb0d4e1bbc3e58182808300dc01480090082017404192d100a501767df8037001200a40208da3010e000c2ef800f0dfe004c083805d24e23eca041c0370052002411480411d22014c0f195751be5010699e93e70452146c36681690a0500de01b80090052000c768800b00263b5c2ee81070086003c76a8eb901064f6c34d816f0762385469e927100823b2a041c4431d6900de01b80030452007401c8063803a25c413d4037801203ec111817701b202149b381d1005a00e201ac013016500b69218194805300a463b802d0e061b2435e870500124f9c99e803500ea26dc0b48175039617ba01ac70508421b1c11493db044603ec0e38c2103e23132014c035005100b60048229005a333c63b81e903ca30d40428c5c805b0024114802d03da07ac0f38c51010a309a016c009045231a40f981f5189a021461040298e0a0132004c0090bc6000a004c0630007002401492d1005a02ec001824d0d9a076c08f83f6805b000c0ed82270452000c12680828053197432987050012000c1fb892d18ee31b4477949d0a9e13fc77885130ace31bc0c78c6102c613440c0823f006d00260018229044e076c1268ec2800708a4001800901d216b429c8531029205ac467870325a2089c36785f9009a47ec30d8143046209a412d82dd013a00b2004c229000603a4113822907be16a4381804d00520022074c227098e053c11480e907be37ac10d414f83aa4b44260814f03ae1d9c0a4804d24fa01d42ac81ce83af000c114414f8492053a0eac11904cd073e0e4853c838f0d141c981c6831f05a4120401f831e007c6dc81df1cc903b60768e6e815719fc05541218242075a0dac2812a9e4702052c3e7039e0a2c0528785036a4f6a0e7c3e700950486443889681d308ac1078228817b02f40748df503de3a4a08ac63b0452048420b8115013e02820a8c1970c761b042d081508367077c6d681b319f106e66fc853e8327) (ReplayFast.packedGroup 6 0x18ec114819f0006007c04986cd0ac204cc00985a30036103c38686f105ae21244b28231003a19cc4a5401d800218ec8b3937b061e207c118401b800200140cb8229003218ec00f86cd0026168c39d811d282e024c2b0804506de08c43b282dd078a038200cc001000a409c114800325da03dc85e918121061d340ad807b0a9e006400d823100aa00b4144827703663b8c7848ef5012a35146e782870e2a4d1a00dc003000a108200cc001000a000c31d8028800b000414680048027004c88a4005800a46d411480010c76067c00180a30032037404f935902e2028200cc00300610016025819f000a149c0ed40058452000431d819f0006420c00f81c90ce2030410d804c80030014028801903b60064000802e803300bc9d98033005e006c00e8037003221ec1b1802a803300dc00d8021044e0a2c00c803d07420122015c037003a0664017875b0042089c00d828b00560064001812b083e0aa463d87f8806f00cc00d80210ce6007400c82f901fe0e842ff88a68067008400c9563250a229c01092852ac6006c00c82e300920dba017c1c9005e006c0108227051600ac00c8003083e0aa41328462805f006c010822705164d0c1fa802b0006146c1c68169042900aea9e801a8043066400d802f0ce6007401586630042086a015c01b27f61a4c0e4802a805f006c00293fb003a000c3ad802f0d261204019402faa8e008600d93fb06720082015c01900060aa420f85088043006c00c80032a6a00cc154808f0271006e00c8021000a014400d853d004b076c011c0010391006e002801b04620d2c9e1801d04b201441fa82010616008c008803f123241bc8954023802a0012010c00525f2006c00e801900060734028802b006e00bc91080ff264e22e4338802500460084048823104b24d0c11692bd06964f0c089934f0e3a38ec07a8c7b049a16ca017c02f006f006c00c810104fa0d2c9e188cc805f00bc015801921a6014419981b6805f006c118945f026d00ae00d80510462076c021803a8037006400d8449189e4be400e91dd000a000c01583b3076a066401b86a7015218ac4e1951f005e107c09c403787624e34aaf402b80320dcc77686310541006e00d8019268600ac07f83a10bfe0db43f1863128b900ae00e91dd00821a4c00d9343003a0064001809703a6558c2ff891901f6270c194401d803200740158105089100ae082801d003200ac11883c904bd00ae32b864f00560b6435240338032000c20f82a9111d00ae00e801908920b6c16f87c4803b00640028051003a00ac0198626805700ac00ec00500a2007400c800500a200dc31340418032000c20f8257111500deab1830b250a0db41b98f2928b900ceab191d280570b64313401d84620aec1858626803701440024019800a0144002803b0dca06640ce87088013000c01d81548007002400192048013007400c82310e0a00dc00240038032000c11887050035000e00e8041044e1b9c00486970e0618ec001400986924b4401586e7003a010411380190c76011c3af83b7107e0d643b3803302a60022023c10f0c761b9c0cb93a30ea61d7c9de926328da0e7c300810c808300ac0cf93a10056006400e863b240a00de12a80a6804f136c06281c3038a345a00cc01d00320074015863b107e029400e82270056009c0cb81510ece1684061860a8033029400c402b803a0012013c027038202da013c01d07ce006200ec037002a051400b8349004e0eec29a801d0ada17940dd84ab094e177c0598271006e00540a2856d06920eec29a85e5037612ac015814d04620b9c353401d805600dc0a68231002a009c1dd85350a660adc00e8145002e0d242c085850376019c1ea80410c36038c056834129ad010601b8015004e0eec29a8145029a005c1a4858103760f5420e858500ce00ac1188363048a0bbc86f827f052a03242af8650804f00ac01b8015029a08c400e81450dda0d2432586530d8e15d4013836f20b2437c17186a104d216d2013c037002a05140df85810ca600ac0a68231107a02ba00ec1450dda0d241b2801d20b2437c0208653037e05cc2c0812d004e16d40ff40418d2e1b2c2f2403d9172096a01bc0370832016a01bc02b04621b9c0af402b834a481200ec56d0f5215d200dc6e70351006601c8004801308a400280090c761a8c087873b25a220fc2d0806e8007076c0d84001803a1304001800123ee042401e85310492010c37293f12406120c293812f0b2e1bec02792d108f24104322867109ee02c401782570115000600e800309821c0c000801b095200dc0c685a10316061c41f929f0056113c00c8191024a00ec0ce80411d8e068c33892910d4d010637a82a700ee19c427b80b1012d00ae985804e803312a42938179085212242d0818d00021304381801900560104763840906de40640558250808320fc25486ef008208948448073118d0106118867f09ee13c430a8511070d00de254800104de15a42fc8267200205e498a8ec1008e0db40a080d3006d006e0008003001601040c8801b09da03f4027826f0961013e38185a102b9006e0058003000200740208191240a11242d080150aea4e2c00d8848808f1b3c36085371de60dba020c0030a4e00ea01bc5a10d821b3c2608111006e4fec8088046806f149c1348703075a0b3c1b1820f01a2083200cc0010e06)) (q (ReplayFast.packedGroup 5 0x6841139343051622d41a1834b06de1a4c197900f133a40b200bc0130206003c00480070002000c052834b238a23341b78035079e1a4c00b8189030a07ec00a81d901d60cba00bc0070002002400780a5238a0f3c1a5803506de004c08188cd27b605dc00b8693000e0294382800327aa0944336899d20e6198c19790070495004e0078009000e000435380130032048c1a591b506de47a400b93a280330144009c21b001e00240038001000606841139343275236ec0c681370e3a4714093812b18f5003e004800300020a04003817503a600341a591ef031a00d414c891907ea40fc3928625026e23548958c7b024d00360e9800f044d00269d08000800f0004004810f000e04b2004c19900260024000801b0d2600341218018801b1a4c00380010ce200343b5882d106a1a9464f813e8033004c0e480190026002400d801f000200743958693000e343405f813b207e08b4065819a8033004c004801b003e006400380010042009c686813b034240fc11687290216173c63d40218026072200fc23106c6192200dc0130032007400d801f0e1a0d3401185ce803f004c01d8018803b004c0048019000e1b9437986f1021240fc353401b80021cac1a8819b0136024c9d4801d0ce2006a00ec01300120ecc001800108da09dc71d841f055208fc0c08fa9222a31ec14083f503a6526200dc01300021cac1a8846d03b618a2006c00118161f32004c00900323fdc01d400980320024008800d003200240088001000e000c0a582310ce609a400d825b249e0b8436486c30d9e0d3c2df83c10eca107c9658212803700640048001000e09a400d801d0b62168c2d09123018d00760ed801b8032002400882310ce609a400091170b9e31ec3489413023608fc00d82108033089c002400986da0d3400380010006073401280091a1a0a0409d81a1250a4d0c2e7821b1b7617ec154871d047e1472004c36d069a0d3c00085cf2849001e03d83b5000e08c404b800102de05cc0b3819f000a002413a803a8013001c118816f033e06740614007876a001c004819f02de020400d4009800619cc0038339055254d41da800100321a6c0cc800902ee05cc377801b0f9a1b3c1e080e505d22122004c007033a000c19c9535076a23cc004801a80330ed400c86fe80370dbc171836c8033001c1da81731d8e06f477640078026001c3159438802700040288038800f001c002819d0075001e1da807500f600040018281027605dc0b781a1044e08e40e68059000e2f6401d80cd05d603c2002c003000a108400280010026043c39d800323be007c1144013800a000c2108019000a0004a0b9027032e) (q (ReplayFast.packedGroup 1 0x34370803f0256004403b891902fe1a4c19e94f6801b0054002c0050013001c000800903fa0f2c006808c8013001c00080030012003c0098103002e) (ReplayFast.packedGroup 0 0x58007000200140c4834b0012000c02583cf0796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29386 : (runProg 6 (evenMask 217) (s29386,get4 s29386 0) p29386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h90 h96 h104 h106 h111 h120 h124 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have good : Claims4 f s29386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z737,(R Z4889 u78 78),Z737,Z737⟩,⟨(R u32 Z1561 32),(R Z5855 u62 62),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2599,(R Z7050 u111 111),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z174 68),(R Z4113 u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z970,(R Z5108 u48 48),Z970,Z970⟩,⟨Z1803,Z6312,Z1803,Z1803⟩,⟨Z2806,Z7252,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z4470,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1134,(R Z5285 u48 48),Z1134,Z1134⟩,⟨Z1982,Z6731,Z1982,Z1982⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7450 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z609,(R (R Z4741 u78 78) u106 106),Z609,Z609⟩,⟨Z1363,(R Z5653 u106 106),Z1363,Z1363⟩,⟨Z2273,Z6848,Z2273,Z2273⟩,⟨Z3540,(R Z7727 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z793,Z4952,Z793,Z793⟩,⟨(R (R Z1602 u96 96) u127 127),Z6040,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2666,Z7077,Z2666,Z2666⟩⟩,⟨⟨Z242,Z4166,Z242,Z242⟩,⟨(R u68 Z1012 68),(R Z5148 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z6456,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7300,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z440,(R Z4526 u48 48),Z440,Z440⟩,⟨Z1174,Z5455,Z1174,Z1174⟩,⟨(R Z2052 u48 48),Z6755,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩,⟨⟨Z654,(R (R Z4774 u78 78) u106 106),Z654,Z654⟩,⟨Z1392,(R Z5685 u62 62),Z1392,Z1392⟩,⟨Z2328,Z6874,Z2328,Z2328⟩,⟨Z3645,(R Z7783 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3992 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z885 u26 26),Z5004,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u32 Z1623 32),Z6138,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2732 53),Z7141,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z4321,Z302,Z302⟩,⟨(R u117 Z1069 117),(R (R Z5176 u48 48) u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z6554,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2937 121),Z7362,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z526,Z4590,Z526,Z526⟩,⟨(R u120 Z1224 120),Z5521,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2148,Z6782,Z2148,Z2148⟩,⟨Z3424,(R Z7615 u111 111),Z3424,Z3424⟩⟩,⟨⟨Z670,(R Z4817 u78 78),Z670,Z670⟩,⟨(R Z1471 u61 61),(R Z5730 u62 62),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6914 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3707,(R (R Z7837 u104 104) u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4029 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z940,(R Z5036 u48 48),Z940,Z940⟩,⟨Z1729,Z6236,Z1729,Z1729⟩,⟨(R u117 Z2751 117),Z7190,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z333,Z4388,Z333,Z333⟩,⟨Z1110,(R Z5251 u48 48),Z1110,Z1110⟩,⟨Z1949,Z6638,Z1949,Z1949⟩,⟨(R u57 Z3015 57),Z7409,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4653 u48 48),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1319 90),(R (R Z5549 u62 62) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2217,Z6820,Z2217,Z2217⟩,⟨Z3491,(R Z7670 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z715,(R (R Z4857 u62 62) u78 78),Z715,Z715⟩,⟨(R u32 Z1503 32),(R Z5789 u48 48),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6998 u111 111),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z745,Z4913,Z745,Z745⟩,⟨Z1565,Z5990,Z1565,Z1565⟩,⟨(R Z2611 u122 122),Z7058,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z4130,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z980 4),(R Z5128 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6322,Z1814,Z1814⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7261,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4482,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1151,(R Z5305 u62 62),Z1151,Z1151⟩,⟨Z1995,Z6736,Z1995,Z1995⟩,⟨(R (R Z3205 u122 122) u128 128),Z7456,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z639,(R Z4746 u78 78),Z639,Z639⟩,⟨Z1372,Z5658,Z1372,Z1372⟩,⟨(R u124 Z2278 124),(R Z6853 u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3585,(R Z7738 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4972 u48 48),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1608 32),Z6070,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u124 Z2694 124),Z7091,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z250,(R Z4181 u62 62),Z250,Z250⟩,⟨Z1023,(R (R Z5155 u62 62) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z6474,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7304 u111 111),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4546 u62 62),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1178,(R (R Z5466 u48 48) u106 106),Z1178,Z1178⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨Z3373,Z7522,Z3373,Z3373⟩⟩,⟨⟨Z658,(R Z4778 u78 78),Z658,Z658⟩,⟨(R u90 Z1422 90),(R Z5700 u62 62),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2345 u111 111),Z6885,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3674,(R Z7791 u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4009 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z899 90),(R Z5010 u62 62),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u32 Z1627 32),(R Z6158 u111 111),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2738 117),(R Z7155 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z309,Z4338,Z309,Z309⟩,⟨Z1088,(R Z5215 u48 48),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6588,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2941 121),Z7373,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z541,(R Z4613 u62 62),Z541,Z541⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5525 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2160,(R Z6787 u104 104),Z2160,Z2160⟩,⟨Z3430,Z7633,Z3430,Z3430⟩⟩,⟨⟨Z677,(R Z4821 u78 78),Z677,Z677⟩,⟨Z1475,(R Z5741 u62 62),Z1475,Z1475⟩,⟨(R (R Z2400 u78 78) u106 106),Z6928,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4042 u62 62) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z947,(R Z5045 u62 62),Z947,Z947⟩,⟨(R Z1762 u106 106),Z6260,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2760 53),Z7198,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4396 u48 48),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1117,Z5260,Z1117,Z1117⟩,⟨Z1959,(R Z6666 u104 104),Z1959,Z1959⟩,⟨(R u121 Z3039 121),Z7423,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4668 u48 48) u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u90 Z1331 90),Z5554,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2225,Z6825,Z2225,Z2225⟩,⟨Z3501,(R Z7679 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z719,(R (R Z4863 u78 78) u106 106),Z719,Z719⟩,⟨(R u90 Z1533 90),(R Z5797 u48 48),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7010 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z755 u111 111),(R Z4919 u62 62),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u63 Z1571 63),Z6012,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2635,Z7063,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z4146,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z987 4),Z5132,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7284 u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1160,Z5423,Z1160,Z1160⟩,⟨Z2022,Z6740,Z2022,Z2022⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z7462 u104 104),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z645,(R Z4759 u78 78),Z645,Z645⟩,⟨Z1379,(R (R Z5665 u48 48) u106 106),Z1379,Z1379⟩,⟨Z2295,(R Z6860 u111 111),Z2295,Z2295⟩,⟨Z3593,Z7759,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3966 u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R Z4992 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z6086,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7115 u111 111),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z270,(R Z4214 u106 106),Z270,Z270⟩,⟨(R u117 Z1053 117),Z5160,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6502,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),Z7333,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z500,(R Z4558 u106 106),Z500,Z500⟩,⟨Z1182,Z5476,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6767,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,Z7574,Z3382,Z3382⟩⟩,⟨⟨Z662,(R Z4801 u78 78),Z662,Z662⟩,⟨(R u124 Z1430 124),(R (R Z5715 u62 62) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2353,(R Z6898 u111 111),Z2353,Z2353⟩,⟨Z3683,(R (R Z7805 u104 104) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4016 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z913,(R (R Z5019 u62 62) u106 106),Z913,Z913⟩,⟨(R u65 Z1692 65),Z6200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2742 117),(R Z7164 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z321,(R Z4361 u62 62),Z321,Z321⟩,⟨Z1100,(R Z5225 u106 106),Z1100,Z1100⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7385 u104 104) u111 111),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z546,Z4625,Z546,Z546⟩,⟨(R u121 Z1274 121),Z5534,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6794,Z2194,Z2194⟩,⟨Z3458,Z7643,Z3458,Z3458⟩⟩,⟨⟨Z707,(R (R Z4842 u48 48) u78 78),Z707,Z707⟩,⟨Z1487,(R (R Z5759 u62 62) u106 106),Z1487,Z1487⟩,⟨(R u63 Z2415 63),Z6938,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4056,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z954,(R Z5066 u48 48),Z954,Z954⟩,⟨Z1773,Z6278,Z1773,Z1773⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7232 u104 104),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4402,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1121,(R Z5268 u106 106),Z1121,Z1121⟩,⟨Z1970,(R Z6692 u111 111),Z1970,Z1970⟩,⟨(R u124 Z3087 124),(R Z7431 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4688 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5561,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2239,(R Z6833 u104 104),Z2239,Z2239⟩,⟨Z3528,(R Z7694 u111 111),Z3528,Z3528⟩⟩,⟨⟨Z723,(R Z4870 u78 78),Z723,Z723⟩,⟨Z1553,(R Z5817 u48 48),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7023 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z761 32),Z4928,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1591,(R Z6020 u111 111),Z1591,Z1591⟩,⟨Z2649,Z7071,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z4157,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1004 68),(R Z5141 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6416,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2848 117),Z7296,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4514 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1165,(R Z5444 u106 106),Z1165,Z1165⟩,⟨(R (R Z2028 u104 104) u111 111),Z6748,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3333,(R Z7475 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z649 u78 78),(R Z4769 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1388,(R Z5673 u48 48),Z1388,Z1388⟩,⟨(R Z2319 u61 61),(R Z6866 u111 111),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3613,Z7771,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3980 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z851 65),Z4997,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6110,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u53 Z2724 53),Z7128,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1062 117),Z5167,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z6536,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),(R Z7350 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,(R Z4569 u106 106),Z515,Z515⟩,⟨(R u120 Z1212 120),(R Z5489 u48 48),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z6774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩,⟨⟨Z666,(R (R Z4806 u48 48) u78 78),Z666,Z666⟩,⟨Z1450,(R Z5723 u62 62),Z1450,Z1450⟩,⟨Z2376,Z6908,Z2376,Z2376⟩,⟨Z3690,(R (R Z7820 u104 104) u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4022 u48 48) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z926,Z5024,Z926,Z926⟩,⟨(R u65 Z1703 65),Z6218,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2747 117),Z7179,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z328,Z4376,Z328,Z328⟩,⟨Z1104,(R Z5233 u62 62),Z1104,Z1104⟩,⟨Z1939,(R Z6618 u111 111),Z1939,Z1939⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7393,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4642 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),(R Z5542 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6814,Z2210,Z2210⟩,⟨Z3471,(R Z7661 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z711,(R Z4850 u78 78),Z711,Z711⟩,⟨Z1498,(R (R Z5768 u48 48) u106 106),Z1498,Z1498⟩,⟨(R u63 Z2420 63),(R Z6979 u111 111),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4084 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z966,(R Z5095 u48 48),Z966,Z966⟩,⟨Z1793,Z6302,Z1793,Z1793⟩,⟨(R u117 Z2786 117),Z7244,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4414 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1126,Z5277,Z1126,Z1126⟩,⟨(R Z1974 u104 104),Z6722,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7440,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4734 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,(R (R Z5570 u48 48) u62 62),Z1347,Z1347⟩,⟨Z2246,Z6839,Z2246,Z2246⟩,⟨Z3534,(R Z7706 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z732,(R (R Z4881 u62 62) u78 78),Z732,Z732⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5830 u62 62),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2581,Z7038,Z2581,Z2581⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z739,(R (R Z4892 u62 62) u78 78),Z739,Z739⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5958,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2602,Z7053,Z2602,Z2602⟩⟩,⟨⟨Z175,(R Z4114 u62 62),Z175,Z175⟩,⟨(R u4 Z973 4),Z5109,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z6314,Z1805,Z1805⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7253,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4473 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1135,(R Z5290 u62 62),Z1135,Z1135⟩,⟨Z1984,Z6732,Z1984,Z1984⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7453,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z615,(R Z4742 u78 78),Z615,Z615⟩,⟨Z1364,Z5654,Z1364,Z1364⟩,⟨(R u124 Z2274 124),(R Z6850 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3575,Z7733,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4957,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6042,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7078,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z243,Z4168,Z243,Z243⟩,⟨(R u68 Z1013 68),(R Z5149 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z6460,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7301 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z453,(R Z4528 u48 48),Z453,Z453⟩,⟨Z1175,Z5456,Z1175,Z1175⟩,⟨(R Z2053 u56 56),Z6756,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3353,Z7504,Z3353,Z3353⟩⟩,⟨⟨Z655,(R Z4775 u78 78),Z655,Z655⟩,⟨Z1393,(R Z5688 u48 48),Z1393,Z1393⟩,⟨Z2330,(R Z6875 u111 111),Z2330,Z2330⟩,⟨Z3647,(R (R Z7784 u104 104) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z888 u26 26),(R Z5005 u48 48),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6150,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u53 Z2735 53),(R Z7142 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,Z4322,Z303,Z303⟩,⟨Z1070,(R Z5181 u62 62),Z1070,Z1070⟩,⟨(R u117 Z1907 117),Z6556,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2938 121),(R Z7364 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z532,Z4592,Z532,Z532⟩,⟨(R Z1229 u96 96),(R Z5522 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,Z6783,Z2151,Z2151⟩,⟨Z3425,(R Z7619 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z671,(R Z4818 u78 78),Z671,Z671⟩,⟨(R Z1472 u61 61),(R Z5732 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6917,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4030 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z941,(R Z5037 u48 48),Z941,Z941⟩,⟨Z1734,Z6254,Z1734,Z1734⟩,⟨(R u117 Z2752 117),Z7192,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z4390,Z334,Z334⟩,⟨Z1113,(R Z5256 u62 62),Z1113,Z1113⟩,⟨Z1950,(R Z6642 u111 111),Z1950,Z1950⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7414,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4654 u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u90 Z1325 90),Z5551,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2219,Z6821,Z2219,Z2219⟩,⟨Z3495,(R Z7673 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z716,(R (R Z4859 u78 78) u106 106),Z716,Z716⟩,⟨Z1508,Z5791,Z1508,Z1508⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7005,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z748,(R Z4914 u48 48),Z748,Z748⟩,⟨(R u63 Z1566 63),Z5994,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2613,Z7059,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z4133,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z982 4),Z5129,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z6326 u104 104),Z1815,Z1815⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7262 u111 111),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4486 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1153,Z5420,Z1153,Z1153⟩,⟨Z1998,Z6737,Z1998,Z1998⟩,⟨(R (R Z3206 u122 122) u128 128),Z7457,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z640,(R (R Z4749 u62 62) u78 78),Z640,Z640⟩,⟨Z1373,(R Z5661 u62 62),Z1373,Z1373⟩,⟨(R u124 Z2285 124),(R Z6857 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3586,Z7749,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z809 u96 96),Z4974,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1611 32),Z6074,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7103,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z251,(R Z4182 u62 62),Z251,Z251⟩,⟨(R u53 Z1027 53),Z5157,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z6480,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),Z7316,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4548 u62 62),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1179,(R (R Z5471 u62 62) u106 106),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z7527,Z3375,Z3375⟩⟩,⟨⟨Z659,(R Z4779 u78 78),Z659,Z659⟩,⟨(R u90 Z1423 90),(R Z5708 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2346,Z6886,Z2346,Z2346⟩,⟨Z3675,(R Z7794 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z901 90),(R Z5012 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1659,Z6170,Z1659,Z1659⟩,⟨(R u117 Z2739 117),(R Z7159 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z310,(R Z4342 u48 48),Z310,Z310⟩,⟨Z1090,(R Z5220 u62 62),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z6589 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2942 121),(R Z7374 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z543,(R Z4614 u62 62),Z543,Z543⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5527,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2161,Z6788,Z2161,Z2161⟩,⟨Z3451,Z7634,Z3451,Z3451⟩⟩,⟨⟨Z678,(R (R Z4824 u62 62) u78 78),Z678,Z678⟩,⟨Z1476,(R Z5745 u62 62),Z1476,Z1476⟩,⟨Z2412,(R Z6929 u111 111),Z2412,Z2412⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4043 u62 62) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z948,(R Z5049 u62 62),Z948,Z948⟩,⟨(R Z1763 u106 106),Z6262,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2763 53),(R Z7199 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1118,(R Z5261 u48 48),Z1118,Z1118⟩,⟨Z1967,Z6674,Z1967,Z1967⟩,⟨(R u121 Z3040 121),Z7424,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4673,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5557 u62 62),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2236 u111 111),(R Z6826 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3503,(R Z7682 u111 111),Z3503,Z3503⟩⟩,⟨⟨Z720,(R (R (R Z4866 u62 62) u78 78) u106 106),Z720,Z720⟩,⟨Z1535,(R (R Z5800 u48 48) u62 62),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7013 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z756 u111 111),Z4923,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u63 Z1572 63),Z6014,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2639,Z7064,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),(R Z4149 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z990 4),(R Z5136 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z6338 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7287 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1161,(R Z5424 u48 48),Z1161,Z1161⟩,⟨(R (R Z2024 u104 104) u111 111),Z6743,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7464,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4761 u48 48) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1384,(R Z5667 u106 106),Z1384,Z1384⟩,⟨Z2299,(R Z6863 u104 104),Z2299,Z2299⟩,⟨Z3594,(R Z7760 u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),Z4993,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6090 u111 111),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7123,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R Z275 u78 78),Z4222,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1056 117),(R Z5163 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1865 u104 104),Z6520,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2922 57),Z7339,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z506,(R (R Z4562 u48 48) u106 106),Z506,Z506⟩,⟨(R u32 Z1184 32),(R Z5479 u62 62),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z6768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z7575 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z4802 u78 78),Z663,Z663⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5717,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2355,Z6901,Z2355,Z2355⟩,⟨Z3684,(R Z7809 u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4017 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z917,Z5021,Z917,Z917⟩,⟨(R u65 Z1694 65),Z6202,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2743 117),(R Z7167 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z322,(R Z4362 u62 62),Z322,Z322⟩,⟨Z1101,Z5226,Z1101,Z1101⟩,⟨Z1925,(R Z6606 u104 104),Z1925,Z1925⟩,⟨(R u57 Z2954 57),Z7388,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4626,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1276 121),(R Z5535 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6802,Z2196,Z2196⟩,⟨Z3465,Z7648,Z3465,Z3465⟩⟩,⟨⟨Z708,(R Z4844 u78 78),Z708,Z708⟩,⟨Z1495,(R (R Z5761 u48 48) u106 106),Z1495,Z1495⟩,⟨Z2416,Z6942,Z2416,Z2416⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4068,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z956,Z5067,Z956,Z956⟩,⟨Z1779,Z6280,Z1779,Z1779⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7234,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4403,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1122,(R Z5269 u106 106),Z1122,Z1122⟩,⟨(R Z1971 u104 104),Z6713,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3088 124),Z7434,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4701 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5564 u62 62),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2240 u111 111),Z6834,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3530,Z7701,Z3530,Z3530⟩⟩,⟨⟨Z724,(R Z4871 u78 78),Z724,Z724⟩,⟨(R u32 Z1554 32),(R Z5818 u48 48),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7028 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z772 32),(R Z4930 u48 48),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1593,Z6030,Z1593,Z1593⟩,⟨Z2660,Z7072,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z4158,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1006 68),Z5142,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z6418,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2892 120),Z7297,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4517,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1166,Z5446,Z1166,Z1166⟩,⟨(R Z2029 u111 111),Z6749,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3337,(R (R Z7476 u104 104) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u78 78),(R Z4770 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1389,(R Z5678 u62 62),Z1389,Z1389⟩,⟨(R Z2320 u61 61),(R Z6869 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3614,Z7772,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z854 65),(R Z5000 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1620 32),Z6122,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2725 53),Z7132,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,(R Z4245 u62 62),Z281,Z281⟩,⟨(R u117 Z1064 117),(R Z5170 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z6538,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7353,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z517,(R Z4570 u106 106),Z517,Z517⟩,⟨(R u120 Z1215 120),(R (R Z5492 u48 48) u62 62),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2131 u106 106),Z6775,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3415,Z7601,Z3415,Z3415⟩⟩,⟨⟨Z667,(R (R Z4811 u62 62) u78 78),Z667,Z667⟩,⟨Z1464,(R Z5725 u48 48),Z1464,Z1464⟩,⟨Z2377,Z6909,Z2377,Z2377⟩,⟨Z3691,(R Z7824 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4024 u48 48) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z930,(R Z5027 u62 62),Z930,Z930⟩,⟨Z1706,(R Z6222 u111 111),Z1706,Z1706⟩,⟨(R u117 Z2748 117),Z7180,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,Z4380,Z329,Z329⟩,⟨Z1105,Z5247,Z1105,Z1105⟩,⟨Z1942,Z6622,Z1942,Z1942⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7398,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4644 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1315 90),(R Z5543 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2212,(R Z6815 u111 111),Z2212,Z2212⟩,⟨Z3472,Z7662,Z3472,Z3472⟩⟩,⟨⟨Z712,(R Z4851 u78 78),Z712,Z712⟩,⟨Z1499,(R (R Z5769 u48 48) u106 106),Z1499,Z1499⟩,⟨(R u63 Z2421 63),(R Z6989 u111 111),(R u63 Z2421 63),(R u63 Z2421 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4088,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z967,Z5096,Z967,Z967⟩,⟨Z1796,Z6306,Z1796,Z1796⟩,⟨(R u117 Z2787 117),(R Z7245 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4415 u62 62),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1127,(R Z5278 u48 48),Z1127,Z1127⟩,⟨Z1975,Z6726,Z1975,Z1975⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),(R Z7441 u111 111),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨Z599,(R Z4736 u78 78),Z599,Z599⟩,⟨Z1349,Z5572,Z1349,Z1349⟩,⟨(R Z2264 u48 48),Z6840,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3536,Z7708,Z3536,Z3536⟩⟩,⟨⟨Z733,(R (R Z4883 u48 48) u78 78),Z733,Z733⟩,⟨(R u32 Z1558 32),(R Z5838 u48 48),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2584,Z7041,Z2584,Z2584⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z742,(R (R Z4896 u62 62) u78 78),Z742,Z742⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5966,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2607 u122 122),Z7056,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4116 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z976 4),Z5110,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z6316,Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z7254 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4474 u106 106),Z387,Z387⟩,⟨Z1137,(R (R Z5296 u48 48) u62 62),Z1137,Z1137⟩,⟨Z1986,Z6733,Z1986,Z1986⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7454,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z637,(R Z4743 u78 78),Z637,Z637⟩,⟨Z1368,Z5655,Z1368,Z1368⟩,⟨Z2275,Z6851,Z2275,Z2275⟩,⟨Z3581,Z7736,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z806 u78 78),(R Z4959 u48 48),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6054,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7079 u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z248,Z4169,Z248,Z248⟩,⟨(R u68 Z1015 68),(R (R Z5150 u48 48) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7302,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),Z4529,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1176,(R Z5457 u48 48),Z1176,Z1176⟩,⟨(R (R Z2055 u48 48) u56 56),Z6757,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3355,Z7508,Z3355,Z3355⟩⟩,⟨⟨Z656,(R Z4776 u78 78),Z656,Z656⟩,⟨Z1394,(R (R Z5691 u48 48) u62 62),Z1394,Z1394⟩,⟨(R Z2342 u111 111),Z6876,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3651,Z7787,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u90 Z895 90),Z5006,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6154,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7148,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z304,Z4328,Z304,Z304⟩,⟨Z1076,(R Z5185 u62 62),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z6570,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2939 121),Z7366,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z538,(R Z4596 u48 48),Z538,Z538⟩,⟨Z1235,Z5523,Z1235,Z1235⟩,⟨Z2157,Z6784,Z2157,Z2157⟩,⟨Z3427,(R (R Z7620 u104 104) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z672,(R (R Z4819 u48 48) u78 78),Z672,Z672⟩,⟨(R Z1473 u61 61),(R Z5733 u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2398 u78 78),Z6923,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4032 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z942,(R (R Z5040 u48 48) u62 62),Z942,Z942⟩,⟨(R Z1760 u106 106),Z6256,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2753,Z7193,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z4392,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1114,(R Z5258 u106 106),Z1114,Z1114⟩,⟨Z1955,(R Z6658 u104 104),Z1955,Z1955⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7419,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4656 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1326 90),(R Z5552 u48 48),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2223,(R Z6823 u104 104),Z2223,Z2223⟩,⟨Z3498,(R Z7674 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z717,(R (R Z4860 u78 78) u106 106),Z717,Z717⟩,⟨(R u32 Z1514 32),(R Z5794 u62 62),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7006 u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z753 u111 111),Z4915,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u63 Z1568 63),Z5998,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2623,Z7061,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z984 4),Z5130,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6330,Z1816,Z1816⟩,⟨(R u53 Z2822 53),(R Z7275 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4488 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1157,(R Z5421 u106 106),Z1157,Z1157⟩,⟨Z2003,Z6738,Z2003,Z2003⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7458 u111 111),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z641,(R Z4751 u78 78),Z641,Z641⟩,⟨Z1374,(R Z5663 u106 106),Z1374,Z1374⟩,⟨(R u124 Z2287 124),Z6858,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3589,(R Z7751 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3903,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4977 u62 62),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1612 32),(R Z6078 u104 104),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2700 124),(R Z7112 u104 104),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z257,Z4198,Z257,Z257⟩,⟨(R u53 Z1032 53),(R Z5158 u48 48),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z6496,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2918 57),Z7328,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4553 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1180,Z5473,Z1180,Z1180⟩,⟨(R u57 Z2089 57),(R Z6761 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z7535,Z3376,Z3376⟩⟩,⟨⟨Z660,(R (R Z4782 u62 62) u78 78),Z660,Z660⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z5709 u106 106),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2347 u111 111),Z6892,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3677,(R Z7797 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4012 u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z905 90),(R Z5013 u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u1 Z1663 1),Z6172,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R (R Z7160 u104 104) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,(R Z4344 u48 48),Z315,Z315⟩,⟨Z1093,Z5223,Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R Z6590 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2943 121),Z7379,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z544,(R Z4616 u62 62),Z544,Z544⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5530 u62 62),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z6789,Z2162,Z2162⟩,⟨Z3454,Z7639,Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R Z4839 u78 78) u106 106),Z705,Z705⟩,⟨Z1479,(R Z5753 u106 106),Z1479,Z1479⟩,⟨(R u63 Z2413 63),Z6936,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4044 u62 62) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z950,Z5064,Z950,Z950⟩,⟨(R Z1764 u106 106),(R Z6272 u104 104),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7223,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4400,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1119,Z5263,Z1119,Z1119⟩,⟨Z1968,(R Z6678 u111 111),Z1968,Z1968⟩,⟨(R u121 Z3041 121),Z7425,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4685 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5559 u48 48),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2237 u111 111),Z6831,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3505,Z7688,Z3505,Z3505⟩⟩,⟨⟨Z721,(R Z4868 u78 78),Z721,Z721⟩,⟨(R u90 Z1544 90),(R Z5805 u62 62),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7018,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z757 u111 111),Z4926,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u63 Z1573 63),Z6016,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2645,(R Z7065 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),(R Z4150 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z999 68),Z5139,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R Z6340 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2844 117),Z7293,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1163,Z5426,Z1163,Z1163⟩,⟨(R Z2026 u104 104),Z6744,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3317,Z7470,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),(R Z4762 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1385,(R (R Z5670 u62 62) u106 106),Z1385,Z1385⟩,⟨(R Z2316 u61 61),Z6864,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3595,(R Z7763 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3977 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z843 65),Z4994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6092 u111 111),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7124,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4226 u48 48),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1058 117),(R Z5165 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z6522 u111 111),Z1871,Z1871⟩,⟨(R u57 Z2926 57),(R Z7340 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z512,(R (R Z4564 u48 48) u106 106),Z512,Z512⟩,⟨Z1209,(R Z5481 u48 48),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z6769,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨Z664,(R (R Z4803 u78 78) u106 106),Z664,Z664⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z5718 u48 48),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2357,Z6902,Z2357,Z2357⟩,⟨Z3686,(R Z7812 u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4018 u78 78),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z922,(R Z5022 u48 48),Z922,Z922⟩,⟨(R u65 Z1698 65),Z6206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,(R Z4364 u62 62),Z323,Z323⟩,⟨Z1102,Z5227,Z1102,Z1102⟩,⟨Z1935,Z6610,Z1935,Z1935⟩,⟨Z2999,(R Z7389 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4629,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1277 121),Z5537,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6812 u104 104),Z2198,Z2198⟩,⟨Z3469,Z7656,Z3469,Z3469⟩⟩,⟨⟨Z709,(R (R Z4847 u62 62) u78 78),Z709,Z709⟩,⟨Z1496,(R Z5763 u106 106),Z1496,Z1496⟩,⟨(R u63 Z2417 63),(R Z6943 u111 111),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4076,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z961,(R Z5071 u62 62),Z961,Z961⟩,⟨Z1782,(R Z6282 u111 111),Z1782,Z1782⟩,⟨(R u117 Z2784 117),(R Z7235 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4404,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1124,(R (R Z5270 u48 48) u106 106),Z1124,Z1124⟩,⟨(R Z1972 u104 104),Z6714,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z3098 124),Z7435,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4702 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1341,(R Z5566 u48 48),Z1341,Z1341⟩,⟨(R Z2241 u111 111),Z6835,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3531,(R Z7702 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z725,(R (R Z4874 u62 62) u78 78),Z725,Z725⟩,⟨(R u32 Z1555 32),(R (R Z5821 u48 48) u62 62),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2560,(R Z7031 u111 111),Z2560,Z2560⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z780 u48 48),Z4932,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1596,Z6034,Z1596,Z1596⟩,⟨Z2661,Z7073,Z2661,Z2661⟩⟩,⟨⟨Z225,Z4159,Z225,Z225⟩,⟨(R u68 Z1008 68),Z5143,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z6450,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2898 120),Z7298,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1169,(R Z5447 u48 48),Z1169,Z1169⟩,⟨Z2031,Z6752,Z2031,Z2031⟩,⟨Z3341,Z7479,Z3341,Z3341⟩⟩,⟨⟨Z651,(R Z4772 u78 78),Z651,Z651⟩,⟨Z1390,(R Z5680 u48 48),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R Z6870 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3620,(R Z7773 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z859,(R Z5002 u106 106),Z859,Z859⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6130,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u53 Z2728 53),Z7133,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z295,(R Z4246 u62 62),Z295,Z295⟩,⟨(R u117 Z1065 117),(R Z5172 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z6546 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2935 121),Z7358,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z518,(R (R Z4581 u62 62) u106 106),Z518,Z518⟩,⟨(R u120 Z1218 120),(R Z5497 u62 62),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2138,(R Z6776 u111 111),Z2138,Z2138⟩,⟨Z3417,(R Z7602 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z668,(R Z4814 u78 78),Z668,Z668⟩,⟨(R Z1469 u61 61),Z5726,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2382,Z6910,Z2382,Z2382⟩,⟨Z3692,(R Z7827 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4025 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z935,(R Z5029 u48 48),Z935,Z935⟩,⟨Z1712,(R Z6224 u111 111),Z1712,Z1712⟩,⟨(R u117 Z2749 117),Z7184,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,(R Z4382 u106 106),Z330,Z330⟩,⟨Z1107,(R Z5248 u106 106),Z1107,Z1107⟩,⟨Z1945,(R Z6630 u104 104),Z1945,Z1945⟩,⟨(R u57 Z3013 57),Z7402,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4650 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1316 90),(R (R Z5544 u48 48) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2214,Z6818,Z2214,Z2214⟩,⟨Z3488,Z7663,Z3488,Z3488⟩⟩,⟨⟨Z713,(R (R Z4852 u48 48) u78 78),Z713,Z713⟩,⟨Z1500,(R (R (R Z5772 u48 48) u62 62) u106 106),Z1500,Z1500⟩,⟨Z2493,Z6992,Z2493,Z2493⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4092,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z968,(R Z5100 u62 62),Z968,Z968⟩,⟨Z1797,Z6308,Z1797,Z1797⟩,⟨(R u117 Z2788 117),Z7248,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4416 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨(R Z1976 u104 104),Z6727,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7444,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z602,(R Z4737 u78 78),Z602,Z602⟩,⟨Z1355,(R Z5575 u62 62),Z1355,Z1355⟩,⟨(R (R Z2267 u48 48) u60 60),Z6844,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3538,(R Z7715 u111 111),Z3538,Z3538⟩⟩,⟨⟨Z734,(R (R Z4884 u48 48) u78 78),Z734,Z734⟩,⟨(R u32 Z1559 32),(R (R Z5841 u48 48) u62 62),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2585,Z7044,Z2585,Z2585⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z743,Z4912,Z743,Z743⟩,⟨Z1564,Z5970,Z1564,Z1564⟩,⟨(R Z2608 u122 122),Z7057,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z4122,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z978 4),(R Z5113 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6318,Z1813,Z1813⟩,⟨(R u53 Z2819 53),Z7257,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4481,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1146,(R Z5301 u62 62),Z1146,Z1146⟩,⟨Z1988,Z6734,Z1988,Z1988⟩,⟨Z3204,(R Z7455 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z638,(R (R Z4744 u48 48) u78 78),Z638,Z638⟩,⟨Z1370,(R Z5656 u48 48),Z1370,Z1370⟩,⟨(R u124 Z2276 124),Z6852,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3582,Z7737,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4964 u62 62),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1605 u127 127),Z6068,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 Z2693 120),Z7087,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z249,Z4170,Z249,Z249⟩,⟨(R u68 Z1016 68),(R Z5151 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z6470 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z7303,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z462,(R Z4545 u62 62),Z462,Z462⟩,⟨Z1177,(R Z5462 u62 62),Z1177,Z1177⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6758 u104 104),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3357,Z7518,Z3357,Z3357⟩⟩,⟨⟨Z657,(R (R Z4777 u48 48) u78 78),Z657,Z657⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5696 u62 62),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2344 u111 111),(R Z6878 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3671,(R Z7788 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z897,Z5007,Z897,Z897⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6156,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u117 Z2737 117),Z7154,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z306,Z4334,Z306,Z306⟩,⟨Z1077,Z5208,Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z6582,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2940 121),(R Z7367 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z540,Z4598,Z540,Z540⟩,⟨(R u57 Z1248 57),Z5524,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2158,Z6785,Z2158,Z2158⟩,⟨Z3428,(R Z7627 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z676,(R Z4820 u78 78),Z676,Z676⟩,⟨Z1474,(R (R Z5736 u48 48) u62 62),Z1474,Z1474⟩,⟨(R (R Z2399 u78 78) u106 106),Z6924,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4041 u62 62) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z944,Z5042,Z944,Z944⟩,⟨Z1761,Z6258,Z1761,Z1761⟩,⟨(R u53 Z2759 53),Z7194,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4394 u48 48),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1116,Z5259,Z1116,Z1116⟩,⟨Z1957,(R (R Z6662 u104 104) u111 111),Z1957,Z1957⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7421,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4666 u48 48) u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1328 90),Z5553,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2224,Z6824,Z2224,Z2224⟩,⟨Z3500,(R (R Z7675 u104 104) u111 111),Z3500,Z3500⟩⟩,⟨⟨Z718,(R (R (R Z4861 u48 48) u78 78) u106 106),Z718,Z718⟩,⟨(R u90 Z1531 90),(R Z5796 u48 48),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7009,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),Z4916,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u63 Z1569 63),(R Z6008 u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2634,(R Z7062 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z4142,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z986 4),(R Z5131 u48 48),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6334,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7280 u104 104) u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4489,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1158,Z5422,Z1158,Z1158⟩,⟨Z2016,Z6739,Z2016,Z2016⟩,⟨(R Z3208 u128 128),Z7459,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z644,(R Z4753 u78 78),Z644,Z644⟩,⟨Z1375,(R Z5664 u106 106),Z1375,Z1375⟩,⟨(R Z2290 u106 106),Z6859,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3591,(R (R Z7756 u104 104) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3907,Z35,Z35⟩,⟨Z811,Z4991,Z811,Z811⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6082,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u124 Z2701 124),Z7114,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z264,Z4210,Z264,Z264⟩,⟨(R u53 Z1038 53),Z5159,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z6500,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),Z7332,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4557 u106 106),Z493,Z493⟩,⟨Z1181,(R Z5474 u48 48),Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7536 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z661,(R Z4799 u78 78),Z661,Z661⟩,⟨(R u124 Z1429 124),(R (R Z5710 u48 48) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,⟨Z3679,(R Z7800 u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u90 Z908 90),(R (R Z5014 u48 48) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),Z7163,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z316,Z4346,Z316,Z316⟩,⟨Z1097,Z5224,Z1097,Z1097⟩,⟨Z1919,(R Z6592 u111 111),Z1919,Z1919⟩,⟨(R u121 Z2944 121),(R Z7384 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z545,(R Z4622 u48 48),Z545,Z545⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5533,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2189,(R Z6790 u111 111),Z2189,Z2189⟩,⟨Z3456,(R Z7640 u111 111),Z3456,Z3456⟩⟩,⟨⟨Z706,(R Z4840 u78 78),Z706,Z706⟩,⟨Z1481,(R (R Z5754 u48 48) u106 106),Z1481,Z1481⟩,⟨Z2414,Z6937,Z2414,Z2414⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4052,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z952,Z5065,Z952,Z952⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7230,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4401,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1120,(R Z5266 u62 62),Z1120,Z1120⟩,⟨Z1969,(R Z6690 u111 111),Z1969,Z1969⟩,⟨(R u124 Z3086 124),Z7430,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4686 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5560,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2238 u111 111),Z6832,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3527,Z7693,Z3527,Z3527⟩⟩,⟨⟨Z722,(R (R Z4869 u48 48) u78 78),Z722,Z722⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5809 u62 62),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7019 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z4927 u106 106),Z758,Z758⟩,⟨Z1590,(R Z6018 u111 111),Z1590,Z1590⟩,⟨Z2647,Z7070,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z214 65),Z4154,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1002 68),Z5140,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z6370,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),Z7295,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4506 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1164,(R Z5429 u62 62),Z1164,Z1164⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6745 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3331,(R Z7471 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4766 u62 62) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1386,Z5672,Z1386,Z1386⟩,⟨(R Z2318 u61 61),Z6865,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),(R Z4995 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1617 32),Z6106,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),(R Z7125 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4228 u48 48),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1059 117),Z5166,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z6524 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),Z7349,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z514,(R Z4566 u106 106),Z514,Z514⟩,⟨Z1211,(R Z5486 u62 62),Z1211,Z1211⟩,⟨(R u121 Z2126 121),Z6770,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z7588,Z3386,Z3386⟩⟩,⟨⟨Z665,(R Z4805 u78 78),Z665,Z665⟩,⟨Z1447,Z5720,Z1447,Z1447⟩,⟨Z2366,Z6907,Z2366,Z2366⟩,⟨Z3689,(R Z7819 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4020 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z924,Z5023,Z924,Z924⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),Z7178,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,Z4374,Z327,Z327⟩,⟨Z1103,(R Z5228 u48 48),Z1103,Z1103⟩,⟨Z1937,Z6614,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7392 u111 111),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4641 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),(R Z5540 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6813,Z2207,Z2207⟩,⟨Z3470,(R Z7657 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z710,(R (R Z4849 u78 78) u106 106),Z710,Z710⟩,⟨Z1497,(R (R Z5766 u62 62) u106 106),Z1497,Z1497⟩,⟨(R u63 Z2418 63),(R Z6968 u111 111),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4080,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z964,Z5094,Z964,Z964⟩,⟨Z1787,(R Z6284 u111 111),Z1787,Z1787⟩,⟨(R u117 Z2785 117),Z7239,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4413 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1125,(R (R Z5275 u62 62) u106 106),Z1125,Z1125⟩,⟨(R Z1973 u104 104),Z6716,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),Z7439,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4704 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,(R Z5567 u48 48),Z1346,Z1346⟩,⟨Z2242,(R Z6836 u111 111),Z2242,Z2242⟩,⟨Z3533,Z7705,Z3533,Z3533⟩⟩,⟨⟨Z729,(R (R Z4876 u48 48) u78 78),Z729,Z729⟩,⟨(R u32 Z1556 32),(R Z5826 u62 62),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2576,Z7037,Z2576,Z2576⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,(R Z4935 u62 62),Z791,Z791⟩,⟨(R (R Z1601 u96 96) u127 127),Z6038,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2665,(R Z7076 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z228,(R Z4162 u48 48),Z228,Z228⟩,⟨(R u68 Z1010 68),(R Z5146 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z6452,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7299,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1172,(R Z5452 u62 62),Z1172,Z1172⟩,⟨Z2034,Z6753,Z2034,Z2034⟩,⟨Z3351,(R Z7483 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z653,(R Z4773 u78 78),Z653,Z653⟩,⟨Z1391,Z5682,Z1391,Z1391⟩,⟨Z2326,(R (R Z6871 u104 104) u111 111),Z2326,Z2326⟩,⟨Z3641,(R Z7779 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3990 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,Z5003,Z864,Z864⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6134,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u53 Z2729 53),(R Z7134 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z301,(R Z4248 u62 62),Z301,Z301⟩,⟨(R u117 Z1067 117),(R Z5173 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6550,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2936 121),(R Z7359 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z525,(R (R Z4582 u62 62) u106 106),Z525,Z525⟩,⟨(R u120 Z1221 120),(R Z5501 u62 62),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2145,Z6781,Z2145,Z2145⟩,⟨Z3422,Z7608,Z3422,Z3422⟩⟩,⟨⟨Z669,(R (R Z4816 u78 78) u106 106),Z669,Z669⟩,⟨(R Z1470 u61 61),Z5727,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2388,Z6913,Z2388,Z2388⟩,⟨Z3696,(R (R Z7834 u104 104) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4026 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z938,(R Z5034 u62 62),Z938,Z938⟩,⟨Z1720,Z6234,Z1720,Z1720⟩,⟨(R u117 Z2750 117),(R Z7185 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z332,(R Z4384 u106 106),Z332,Z332⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z1948,Z6634,Z1948,Z1948⟩,⟨(R u57 Z3014 57),Z7407,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4652 u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1317 90),(R Z5546 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2215,Z6819,Z2215,Z2215⟩,⟨Z3489,(R Z7664 u111 111),Z3489,Z3489⟩⟩,⟨⟨Z714,(R Z4854 u78 78),Z714,Z714⟩,⟨(R u32 Z1502 32),(R (R Z5781 u62 62) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6997,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4096 u48 48),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z969,Z5107,Z969,Z969⟩,⟨Z1802,Z6310,Z1802,Z1802⟩,⟨(R u117 Z2789 117),Z7250,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4469,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1129,(R Z5283 u62 62),Z1129,Z1129⟩,⟨Z1977,(R Z6728 u111 111),Z1977,Z1977⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7449,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z603,(R Z4739 u78 78),Z603,Z603⟩,⟨Z1358,(R Z5579 u62 62),Z1358,Z1358⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6845 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3539,(R Z7719 u104 104),Z3539,Z3539⟩⟩,⟨⟨Z736,(R (R (R Z4887 u48 48) u62 62) u78 78),Z736,Z736⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5845 u48 48) u62 62),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2598,Z7049,Z2598,Z2598⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29386 ok29386)
