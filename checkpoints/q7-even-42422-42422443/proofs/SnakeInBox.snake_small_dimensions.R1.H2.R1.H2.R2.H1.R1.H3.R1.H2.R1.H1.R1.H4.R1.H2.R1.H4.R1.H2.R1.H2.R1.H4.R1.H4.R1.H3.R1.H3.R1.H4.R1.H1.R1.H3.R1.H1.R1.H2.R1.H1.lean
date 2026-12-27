import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31097 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705567) (lf 1022431477776384068) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144036915530088654) (lf 7674584209669826576410) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13892837519) (lf 3244369) (lf 13892837519) (lf 13892837519)) (node (lf 3959775243) (lf 139654889193596) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 8191075021639542636556) (lf 7047094345) (lf 7047094345)) (node (lf 1117024664621449384) (lf 8191147092427720228900) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914660876304) (lf 1022431474555158548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 6936714440123032567822) (lf 62127843418185) (lf 62127843418185)) (lf 7584194609)) (node (node (lf 12684894349) (lf 1474612) (lf 12684894349) (lf 12684894349)) (node (lf 100617327796375) (lf 1022420480512458788) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962176198) (lf 5903651740395191353366) (lf 999917878962176198) (lf 999917878962176198)) (lf 16711876792))) (node (node (node (lf 335897) (lf 3162407) (lf 335897) (lf 335897)) (node (lf 125905424130211) (lf 113263388508236) (lf 125905424130211) (lf 125905424130211)) (node (lf 13356277955) (lf 1130531063107223622) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 8191210137324945391642) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14026940559) (lf 3359067) (lf 14026940559) (lf 14026940559)) (node (lf 33538124849165) (lf 1022421578413490188) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 7674692288364302270476) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 7674701309857208188966) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 8043708244528061857822) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 936831192509579286) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8560181040999756775438) (lf 6107603027) (lf 6107603027)) (lf 1085497268139327664)) (node (node (lf 52229017165839) (lf 113261912113206) (lf 52229017165839) (lf 52229017165839)) (node (lf 136901614297269) (lf 1022439172344627238) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221012) (lf 7231844335302459260950) (lf 136354006221012) (lf 136354006221012)) (lf 2089087))) (node (node (node (lf 10403045515) (lf 3178809) (lf 10403045515) (lf 10403045515)) (node (lf 1324114369164148775) (lf 139651802185806) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 125907840311491) (lf 6936615359831718608908) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 8560036935707285307424) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3506535) (lf 12013707411) (lf 12013707411)) (node (lf 130303739076749) (lf 1022405085873045518) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 5682272792713718054926) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 8560172052492199690288) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 9150611968144450551838) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 1022424877887946778) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 6493974571253223391252) (lf 1744981) (lf 1744981)) (lf 1859763)) (node (node (lf 105014166282391) (lf 9150620988537844842550) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 1022420481854636088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 7305703369191469744150) (lf 122610245066955) (lf 122610245066955)) (lf 3162371))) (node (node (node (lf 11611021453) (lf 3260741) (lf 11611021453) (lf 11611021453)) (node (lf 3825606697) (lf 9150611998930776129622) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 7674521151578461880332) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738601) (lf 8191201133424225517600) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12147925139) (lf 3252619) (lf 12147925139) (lf 12147925139)) (node (lf 12819193999) (lf 1130522263255973902) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945487) (lf 6936669404126758780942) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 8560226102284798001212) (lf 8523735143) (lf 8523735143))) (node (node (lf 120407194820755) (lf 125355869110316) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 1022421579755667488) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 8560081965106489327636) (lf 52232775721031) (lf 52232775721031)) (lf 8523800679)) (node (node (lf 8191075032088930599054) (lf 138550948364346) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860085) (lf 1044938474623098940) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 7674728322658879438870) (lf 52232909873183) (lf 52232909873183)) (lf 3260685)))) (node (node (node (node (lf 548899) (lf 3326231) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1785946) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866551) (lf 1130522266879852612) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915261587614) (lf 6936768489915630878746) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 2214731791) (lf 3424597) (lf 2214731791) (lf 2214731791)) (node (lf 11611234443) (lf 1022395190134030348) (lf 11611234443) (lf 11611234443)) (node (lf 5167996995) (lf 8191093036038052151308) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 8191201135623248773156) (lf 909387) (lf 909387))) (node (node (lf 118209782210711) (lf 6862963501421172195358) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686377) (lf 1044959918052671508) (lf 16174686377) (lf 16174686377)) (node (lf 12396716465226405969936) (lf 7305703364793423233038) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7583965233)) (node (node (lf 1548437) (lf 139650057355316) (lf 1548437) (lf 1548437)) (node (lf 855785096552431766) (lf 1130512369127571492) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 6789095455934860443670) (lf 1777753) (lf 1777753)) (lf 1024123))) (node (node (node (lf 1253521) (lf 3440941) (lf 1253521) (lf 1253521)) (node (lf 99517413531813) (lf 138552156323916) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1130525566220091472) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 7674737332057157451802) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879587985) (lf 3490139) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 1130512367516958732) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 7674728317161321299980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 8191183127821809025072) (lf 1859755) (lf 1859755))) (node (node (lf 5973155865) (lf 116558836432926) (lf 5973155865) (lf 5973155865)) (node (lf 12550824099) (lf 1022435872735952918) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 6789077440436839301140) (lf 5839151171) (lf 5839151171)) (lf 1007735)) (node (node (lf 52228882915351) (lf 1490998) (lf 52228882915351) (lf 52228882915351)) (node (lf 136901614280857) (lf 846773495223779376) (lf 136901614280857) (lf 136901614280857)) (node (lf 136354006204568) (lf 8191075027137100775446) (lf 136354006204568) (lf 136354006204568)) (lf 115457101795695841518534718))) (node (node (node (lf 13624369291) (lf 3359035) (lf 13624369291) (lf 13624369291)) (node (lf 12282290339) (lf 119860995244116) (lf 12282290339) (lf 12282290339)) (node (lf 125358017388738) (lf 5903624713299868942348) (lf 125358017388738) (lf 125358017388738)) (node (lf 1071984270166999238) (lf 7231916398394055458848) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14161207443) (lf 3391851) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486540) (lf 1022408384407977998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 6493929531958414721038) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 8560226095687728234544) (lf 16980517101) (lf 16980517101))) (node (node (lf 10404368998033136959498) (lf 8486313016404165951532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103915996995749) (lf 1022439171539320858) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 8560009907512451268628) (lf 64327135043605) (lf 64327135043605)) (lf 8121131109)) (node (node (lf 122608365609119) (lf 119859250413626) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559979) (lf 1022435875017654328) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794253) (lf 8560081966206000955414) (lf 1794253) (lf 1794253)) (lf 3416479))) (node (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 11879653543) (lf 139652607492186) (lf 11879653543) (lf 11879653543)) (node (lf 126457663250626) (lf 6125012663782550487052) (lf 126457663250626) (lf 126457663250626)) (node (lf 132506789404901) (lf 7305793446681575456800) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 855780697633505422) (lf 1022401787740766228) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609439662223) (lf 8191048001141289992206) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734831) (lf 8191246189211708604484) (lf 17114734831) (lf 17114734831))) (node (node (lf 8043618172539877081226) (lf 112161729380396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307581975) (lf 1022425977802244128) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 8560136008302017871892) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647)) (node (node (lf 8191210140077751713934) (lf 1671244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107381) (lf 1022431477373730878) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418591) (lf 8560289131788860375062) (lf 69825364418591) (lf 69825364418591)) (lf 3211535)))) (node (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 29140078338083) (lf 1966192) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292319) (lf 1130531062973005892) (lf 12819292319) (lf 12819292319)) (node (lf 843875) (lf 7674638252865355120666) (lf 843875) (lf 843875))) (node (node (lf 3288473613) (lf 3424599) (lf 3288473613) (lf 3288473613)) (node (lf 12550758563) (lf 1022401787203895308) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 7231916387398939181068) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 8560226089090658467876) (lf 614443) (lf 614443))) (node (node (lf 963870386419859607) (lf 98966650126366) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1080961228892078224) (lf 1130491477466808342) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 7674674275065304383502) (lf 132505178579089) (lf 132505178579089)) (lf 132507057856689)) (node (node (lf 18144022454295) (lf 8412670159695316156468) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279136309) (lf 1022418281623388198) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457816) (lf 8191048005539336503318) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2072827))) (node (node (node (lf 1138699) (lf 3260721) (lf 1138699) (lf 1138699)) (node (lf 1026919682362613922) (lf 117661569302606) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 46734412161093) (lf 1130525566756962392) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040484) (lf 8560289133987883630618) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 1130522263121756172) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 8560289126291302236172) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 7305757426680649449520) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877015) (lf 9371909846634584522782) (lf 14563877015) (lf 14563877015)) (node (lf 31339638579221) (lf 1044959918186889238) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916739) (lf 8559964871516177481748) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 34636696838159) (lf 138550679928886) (lf 34636696838159) (lf 34636696838159)) (node (lf 9150418326558640242840) (lf 1022431476434206768) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844703002650) (lf 7674584207470803320854) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 140204511576254))) (node (node (node (lf 1206988890464952330) (lf 3506491) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 7674512144379207122956) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 8191147090228696973344) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 11879669903) (lf 1130506870092955662) (lf 11879669903) (lf 11879669903)) (node (lf 52232104501263) (lf 7674521152677973508110) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 7674701319752812838968) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550660251) (lf 100067101294636) (lf 12550660251) (lf 12550660251)) (node (lf 846777897163571364) (lf 1022408385615937568) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311307530437) (lf 8560036929110215540756) (lf 119311307530437) (lf 119311307530437)) (lf 8389566517)) (node (node (lf 105014032031887) (lf 136351925076026) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 1130531062167699512) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072789) (lf 7010609507207108591638) (lf 2072789) (lf 2072789)) (lf 3211529))) (node (node (node (lf 1216014781417381898) (lf 3342663) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12416524453) (lf 138553766936676) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 7674539165976971395084) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 8560226086891635212320) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 1071961176731336846) (lf 1022408384810631188) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 6936696425724523053070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 8560289158177139441734) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319067) (lf 125355869110316) (lf 1319067) (lf 1319067)) (node (lf 105015777091763) (lf 1022435873407041568) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110882003) (lf 7674728321559367811092) (lf 122610110882003) (lf 122610110882003)) (lf 8121032793)) (node (node (lf 158331889238040) (lf 116562057658446) (lf 158331889238040) (lf 158331889238040)) (node (lf 12685058221) (lf 1130522266477199422) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099679) (lf 6789122479731647971354) (lf 122610245099679) (lf 122610245099679)) (lf 3326223)))) (node (node (node (node (lf 106663500726410) (lf 3195173) (lf 106663500726410) (lf 106663500726410)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298398) (lf 1130522267014070342) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859747) (lf 8560117997202043240474) (lf 1859747) (lf 1859747))) (node (node (lf 5436219409) (lf 3211609) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 1022408384273760268) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 8191147079233580695564) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 8560081975002093977638) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 9297996769550045495326) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 1022420479572934678) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773392) (lf 8560136005003482988558) (lf 131955422773392) (lf 131955422773392)) (lf 1085498367919587504)) (node (node (lf 18144022421519) (lf 7600896327959819272246) (lf 18144022421519) (lf 18144022421519)) (node (lf 94300641405253634983526424) (lf 1022425978204897318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043093) (lf 6493974572352735019030) (lf 136903762043093) (lf 136903762043093)) (lf 2072701))) (node (node (node (lf 9597722763) (lf 3473717) (lf 9597722763) (lf 9597722763)) (node (lf 56628540153895) (lf 9371927887421373104206) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940561512800755778) (lf 5903597691702104670220) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 57731273252903) (lf 7674584212968361459744) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 3359079) (lf 5570207763) (lf 5570207763)) (node (lf 130304812916909) (lf 1022398488803180558) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 6493920524759159963662) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 8560136023695180660784) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416458905) (lf 131951999451166) (lf 12416458905) (lf 12416458905)) (node (lf 31339638464533) (lf 1022408385213284378) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 7305604288900155785236) (lf 14430134419) (lf 14430134419)) (lf 2056419)) (node (node (lf 88521357615247) (lf 131953610063926) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399003) (lf 1022439173015715888) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070931) (lf 6789194535126662774806) (lf 14967070931) (lf 14967070931)) (lf 8523817073))) (node (node (node (lf 9731940491) (lf 3424579) (lf 9731940491) (lf 9731940491)) (node (lf 7046766631) (lf 131955757547606) (lf 7046766631) (lf 7046766631)) (node (lf 12027736546106405347394) (lf 6493929530858903093260) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66528037642343) (lf 8560118000500578123808) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1243039678253408274) (lf 3424627) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 16040583345) (lf 1022425976594284558) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300559) (lf 6051225688587089690638) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007367613317292) (lf 8191237175415384080440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550627467) (lf 116559775957036) (lf 12550627467) (lf 12550627467)) (node (lf 846777897163456660) (lf 1022418281220735008) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368533) (lf 7305703368091958116372) (lf 14564368533) (lf 14564368533)) (lf 8523817079)) (node (node (lf 122606218043535) (lf 9150548933142830039098) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224218816401005428890) (lf 972880880249536572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 7674701301061115166742) (lf 52232909938767) (lf 52232909938767)) (lf 3326217))) (node (node (node (lf 10671497359) (lf 3490125) (lf 10671497359) (lf 10671497359)) (node (lf 15637881001) (lf 136355548954736) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 6493974566855176880140) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621465828) (lf 6936768495413189017636) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10256777044239291973655) (lf 3359103) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 62125695672337) (lf 1022420479438716948) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 7969714093854136991758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958095)) (node (node (lf 1548443) (lf 8486322028001467220020) (lf 1548443) (lf 1548443)) (node (lf 105015777091735) (lf 1044959918857977888) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 8560181044298291658772) (lf 122610110881943) (lf 122610110881943)) (lf 113643491687329514818043960)) (node (node (lf 10805829785) (lf 117661971955796) (lf 10805829785) (lf 10805829785)) (node (lf 1135011022429913260) (lf 1044959920871243838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699579599) (lf 7674566195271317061658) (lf 140202699579599) (lf 140202699579599)) (lf 3277077))))) (node (node (node (node (node (lf 286731) (lf 3227927) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1753174) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672799) (lf 936856482887630916) (lf 69823216672799) (lf 69823216672799)) (node (lf 1004422578034032798) (lf 7674593216869081333786) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 927828394321764490) (lf 3260753) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1417387) (lf 9150621013826612281444) (lf 1417387) (lf 1417387)) (node (lf 7047159881) (lf 8560009903114404757516) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 7674674287159932289060) (lf 893027) (lf 893027))) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686313) (lf 1130517865612050452) (lf 11879686313) (lf 11879686313)) (node (lf 12396576851988690042896) (lf 6789194530728616263694) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7584161873)) (node (node (lf 1319053) (lf 125356405981236) (lf 1319053) (lf 1319053)) (node (lf 855785096552530086) (lf 1022421580024102948) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917878962176150) (lf 6051225692985136201750) (lf 999917878962176150) (lf 999917878962176150)) (lf 136904768684216))) (node (node (node (lf 598041) (lf 3211559) (lf 598041) (lf 598041)) (node (lf 99517413499043) (lf 117661435084876) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1022435876628267088) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 8560145018799807512602) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 59926403915789) (lf 1022424876948422668) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 7969840193544191967244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 6936804530807277813808) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 113260301500446) (lf 5972893717) (lf 5972893717)) (node (lf 12550856883) (lf 1022431474689376278) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 5682272796012252938260) (lf 5704933443) (lf 5704933443)) (lf 958563)) (node (node (lf 52231030448159) (lf 116560447045686) (lf 52231030448159) (lf 52231030448159)) (node (lf 136901614297257) (lf 1044959919260631078) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311374647448) (lf 7305631311597431685142) (lf 119311374647448) (lf 119311374647448)) (lf 8523800639))) (node (node (node (lf 11476787339) (lf 3227961) (lf 11476787339) (lf 11476787339)) (node (lf 11342766243) (lf 8486529207877977800782) (lf 11342766243) (lf 11342766243)) (node (lf 125908377182403) (lf 8559928838321111941132) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 6789194540624220913696) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 1130491476929937422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480325) (lf 5903633721598635327502) (lf 15906480325) (lf 15906480325)) (node (lf 8389500973) (lf 7674737344151785357360) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738740763) (lf 7527082324569524437036) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447603) (lf 1022425977399590938) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 6789122476433113088020) (lf 48933972369429) (lf 48933972369429)) (lf 1728691)) (node (node (lf 122606352326807) (lf 112162668904506) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178115550791936065562) (lf 1022421581366280248) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 7674638250666331865110) (lf 122610245066907) (lf 122610245066907)) (lf 3195139))) (node (node (node (lf 112711552868493) (lf 3293509) (lf 112711552868493) (lf 112711552868493)) (node (lf 7046832169) (lf 125358956118106) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 8559964867118130970636) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 8560136014899087638560) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14295408787) (lf 3424633) (lf 14295408787) (lf 14295408787)) (node (lf 12819161231) (lf 1022439170734014478) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 7010456380421731205134) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 8560172060188781084734) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776331) (lf 126455380754476) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 1130507970812559392) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 7674674278363839266836) (lf 52232775720983) (lf 52232775720983)) (lf 8523800663)) (node (node (lf 8191210140627843104918) (lf 8486529196882861523002) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 1044959920737026108) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 7674737329858134196246) (lf 69825364451359) (lf 69825364451359)) (lf 3293453)))) (node (node (node (node (lf 1161964990027153418) (lf 3162395) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12013887651) (lf 138553095848026) (lf 12013887651) (lf 12013887651)) (node (lf 12819325087) (lf 1022439174357893188) (lf 12819325087) (lf 12819325087)) (node (lf 9371950412022486253726) (lf 7010555466210603302938) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3288473615) (lf 3473749) (lf 3288473615) (lf 3288473615)) (node (lf 1400995) (lf 1130481581190922252) (lf 1400995) (lf 1400995)) (node (lf 6107537483) (lf 8560036924712169029644) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 7674701308757696561188) (lf 909355) (lf 909355))) (node (node (lf 819742003801809042) (lf 94568603549726) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16174686353) (lf 1130531059751780372) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595533) (lf 7674638246268285353998) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449)) (node (node (lf 1548429) (lf 112162266251316) (lf 1548429) (lf 1548429)) (node (lf 855784546461073558) (lf 1022431475628900388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 6936669408524805292054) (lf 66526426882133) (lf 66526426882133)) (lf 1040507))) (node (node (node (lf 1384593) (lf 3457325) (lf 1384593) (lf 1384593)) (node (lf 125906229502117) (lf 139651667968076) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1044949469739376720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 8560181047596826542106) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027071633) (lf 3539291) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511147) (lf 1022431474018287628) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 8560172032700990390284) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 8560118009296671146032) (lf 2056395) (lf 2056395))) (node (node (lf 10268893333) (lf 8043744273325080887326) (lf 10268893333) (lf 10268893333)) (node (lf 12550824083) (lf 1130522263792844822) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 7305586274501646270484) (lf 6107586627) (lf 6107586627)) (lf 974947)) (node (node (lf 34636696870927) (lf 125356540198966) (lf 34636696870927) (lf 34636696870927)) (node (lf 833265998702641304) (lf 1130506872374657072) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 8560009908611962896406) (lf 1794139) (lf 1794139)) (lf 140203773386943))) (node (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15503515811) (lf 125358553464916) (lf 15503515811) (lf 15503515811)) (node (lf 125358554259650) (lf 6124985642184786214924) (lf 125358554259650) (lf 125358554259650)) (node (lf 1071984270166999206) (lf 7305703374689027883040) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 12013756563) (lf 3457387) (lf 12013756563) (lf 12013756563)) (node (lf 8707709974640019669132) (lf 1022413881966198798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 6936651389728249266190) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 8560289146082511536176) (lf 16175177933) (lf 16175177933))) (node (node (lf 10404369013426299748362) (lf 8855247897879028072492) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916265447589) (lf 1130525562596212762) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623812) (lf 6789140490831622602772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121131093)) (node (node (lf 87421577519247) (lf 1523770) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 1022439173552586808) (lf 105016045559963) (lf 105016045559963)) (node (lf 2072795) (lf 7674674279463350894614) (lf 2072795) (lf 2072795)) (lf 3514795))) (node (node (node (lf 43432789811215) (lf 3227975) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524455) (lf 8486529214475047567450) (lf 12416524455) (lf 12416524455)) (node (lf 126458200121538) (lf 6493947545257412608012) (lf 126458200121538) (lf 126458200121538)) (node (lf 136904835916005) (lf 8560172043696106668064) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14295670933) (lf 3375485) (lf 14295670933) (lf 14295670933)) (node (lf 1071961176731369638) (lf 1022405086275698708) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532684431) (lf 8559982882616152113166) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 8560226106682844512324) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805797013) (lf 7896161321232462676012) (lf 10805797013) (lf 10805797013)) (node (lf 93696104730989123407855654) (lf 1130512368859136032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 7674701299961603538964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986667575)) (node (node (lf 1318945) (lf 125358016593996) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 936853184352747582) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364353055) (lf 6051252716781923729434) (lf 69825364353055) (lf 69825364353055)) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 2031736) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 1022431477910601798) (lf 17114325175) (lf 17114325175)) (node (lf 1876195) (lf 8191147086930162090010) (lf 1876195) (lf 1876195))) (node (node (lf 5435957261) (lf 3473751) (lf 5435957261) (lf 5435957261)) (node (lf 12550758539) (lf 1022405085738827788) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 7305703363693911605260) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 6789194543922755797030) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963870386419851410) (lf 9297969747952281223198) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466419) (lf 1022408384944848918) (lf 1466419) (lf 1466419)) (node (lf 131955422773452) (lf 8560117990604973473806) (lf 131955422773452) (lf 131955422773452)) (lf 132507057660081)) (node (node (lf 18144022454287) (lf 131953475846196) (lf 18144022454287) (lf 18144022454287)) (node (lf 66524279119913) (lf 1022420480646676518) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 8559982887014198624278) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089211))) (node (node (node (lf 1006739467) (lf 3309873) (lf 1006739467) (lf 1006739467)) (node (lf 1026919682631049378) (lf 8412679181188222074958) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042054213) (lf 1044959922616074328) (lf 55531042054213) (lf 55531042054213)) (node (lf 1044961022799544484) (lf 6125057710773940551712) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 1022439170599796748) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 5534689832924518449166) (lf 13758980293) (lf 13758980293)) (node (lf 7584194661) (lf 7674692308155511570480) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780629) (lf 119857371365406) (lf 10805780629) (lf 10805780629)) (node (lf 33538661834789) (lf 1022405086678351898) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295916691) (lf 5903651739295679725588) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 52228882882575) (lf 112162400469046) (lf 52228882882575) (lf 52228882882575)) (node (lf 1116994424628641944) (lf 1130517867491098672) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12765696389844702937114) (lf 6494001593950499291158) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1148555359906676926))) (node (node (node (lf 1207006482650996746) (lf 3522875) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 2751782949) (lf 119861129461846) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 8559955859918876213260) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8560081971703559094304) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243175) (lf 1022421578547707918) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465414) (lf 8191029986742780477454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 7969849224932702535736) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698143899) (lf 100067101294636) (lf 14698143899) (lf 14698143899)) (node (lf 846777897163571348) (lf 1130494776672829472) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311307530389) (lf 6789194534027151147028) (lf 119311307530389) (lf 119311307530389)) (lf 7852564565)) (node (node (lf 122606218076303) (lf 138550948364346) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029098) (lf 1022424880169648188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072781) (lf 7674692293861860409366) (lf 2072781) (lf 2072781)) (lf 3227913))) (node (node (node (lf 1216014782356914191) (lf 3375437) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 15637749925) (lf 139653278580836) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 8559982881516640485388) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 8191327234213792120864) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10256632915856673923090) (lf 3473789) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1071961176328683662) (lf 1022413882368851988) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781587041621250719886) (lf 7010483402019495477262) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958119) (lf 8560289163674697580624) (lf 1958119) (lf 1958119))) (node (node (lf 1269909) (lf 131952938975276) (lf 1269909) (lf 1269909)) (node (lf 101717107957927) (lf 1130522264463933472) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 8191237155624174780436) (lf 119311441748167) (lf 119311441748167)) (lf 8121032761)) (node (node (lf 158331889238032) (lf 1687630) (lf 158331889238032) (lf 158331889238032)) (node (lf 139100905971885) (lf 999903577525436478) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699612367) (lf 6936696432321592819738) (lf 140202699612367) (lf 140202699612367)) (lf 3178773)))) (node (node (node (node (lf 204817) (lf 3227941) (lf 204817) (lf 204817)) (node (lf 10773132750418941878306) (lf 138553766936676) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1597507) (lf 1022439174492110918) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7010609509406131847194) (lf 1876069) (lf 1876069))) (node (node (lf 9731956877) (lf 3227993) (lf 9731956877) (lf 9731956877)) (node (lf 33538393350181) (lf 1022413881831981068) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 8560081960708442816524) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 7674674288259443916838) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 1294366) (lf 3825410071) (lf 3825410071)) (node (lf 12282405043) (lf 855766399216762902) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757008) (lf 7674701296663068655630) (lf 131955422757008) (lf 131955422757008)) (lf 8892402629997261095088)) (node (node (lf 34636831121431) (lf 7896044233139708969014) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511308765289750265880) (lf 1022431475763118118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441764505) (lf 6789122477532624715798) (lf 119311441764505) (lf 119311441764505)) (lf 14020088513050675347516))) (node (node (node (lf 10403029131) (lf 3522869) (lf 10403029131) (lf 10403029131)) (node (lf 1324087979945549858) (lf 126457662455886) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 11953940565910847266882) (lf 6051171644292049518604) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108203214782563847118798918) (lf 8560027928508030550048) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 1130484879860072462) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 6789068429939049660430) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 8560145030894435418160) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 138549069316126) (lf 14563942553) (lf 14563942553)) (node (lf 33538661720085) (lf 1022413882771505178) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 7674539170375017906196) (lf 14698569923) (lf 14698569923)) (lf 2056403)) (node (node (lf 105014166282395) (lf 138550679928886) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064422427) (lf 1130525564072607792) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070923) (lf 6936768487716607623190) (lf 14967070923) (lf 14967070923)) (lf 8389599345))) (node (node (node (lf 11610988683) (lf 3178821) (lf 11610988683) (lf 11610988683)) (node (lf 3288670245) (lf 138552827412566) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858498) (lf 6789077436038792790028) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129454243881) (lf 7010609512704666730528) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182981059645284720658) (lf 3473779) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16040468623) (lf 1022431474152505358) (lf 16040468623) (lf 16040468623)) (node (lf 122609573945543) (lf 6125012664882062114830) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 7674737348549831868472) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111115) (lf 117659287601196) (lf 14698111115) (lf 14698111115)) (node (lf 1499191) (lf 1130504672277626912) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 7674638249566820237332) (lf 14295802005) (lf 14295802005)) (lf 8121147495)) (node (node (lf 122608365592727) (lf 9298140900131284402234) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224227823600260169882) (lf 1022435875286089788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 8191210135125922136086) (lf 69825364451415) (lf 69825364451415)) (lf 3178765))) (node (node (node (lf 13892722831) (lf 3408207) (lf 13892722831) (lf 13892722831)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 6789122472035066576908) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 7305703376888051138596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10256777044239291965458) (lf 3383707) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1369121227708629008) (lf 1022424877485293588) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1712209) (lf 8191075022739054264334) (lf 1712209) (lf 1712209)) (lf 1974385)) (node (node (lf 10805747853) (lf 102266661453876) (lf 10805747853) (lf 10805747853)) (node (lf 101717107859607) (lf 1022408385884373028) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 8560226080294565445652) (lf 119311441649815) (lf 119311441649815)) (lf 136904835801273)) (node (node (lf 10805829777) (lf 119860995244116) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 1022425980218163268) (lf 1564735) (lf 1564735)) (node (lf 122609976598687) (lf 8191075029336124031002) (lf 122609976598687) (lf 122609976598687)) (lf 3293461))))) (node (node (node (node (node (lf 548875) (lf 3277079) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 138552827412566) (lf 12013838499) (lf 12013838499)) (node (lf 12819325111) (lf 1130517868833275972) (lf 12819325111) (lf 12819325111)) (node (lf 1144036915530088606) (lf 8560036932408750424090) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 9298194966416557129828) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 7674584201973245181964) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 7674692301558441803812) (lf 893003) (lf 893003))) (node (node (lf 118208171532435) (lf 3309953) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686289) (lf 1130522263658627092) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540220432) (lf 6936768483318561112078) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7584161841)) (node (node (lf 1548449) (lf 131953475846196) (lf 1548449) (lf 1548449)) (node (lf 855785096552530070) (lf 1022424878559035428) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 972895731106496662) (lf 6125012669280108625942) (lf 972895731106496662) (lf 972895731106496662)) (lf 136904768684216))) (node (node (node (lf 598057) (lf 3260711) (lf 598057) (lf 598057)) (node (lf 125905692565667) (lf 125358016593996) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1130522267685158992) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 7674728324857902694426) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 1130511268005314572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 8191201122429109239820) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 7231952435987167510576) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 8486430102297896402974) (lf 3825475609) (lf 3825475609)) (node (lf 12282388643) (lf 936831194120192022) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 5903633724897170210836) (lf 5704933395) (lf 5704933395)) (lf 958547)) (node (node (lf 17044242358287) (lf 117659958689846) (lf 17044242358287) (lf 17044242358287)) (node (lf 136901614297241) (lf 846773493613166640) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117012018962530456) (lf 7674566193072293806102) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 8523604031))) (node (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 12282306727) (lf 9150611994532729618510) (lf 12282306727) (lf 12282306727)) (node (lf 125908377247941) (lf 5534689831825006821388) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 6936768493214165762080) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 1022407284896333838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758931085) (lf 6051207674188580175886) (lf 13758931085) (lf 13758931085)) (node (lf 7315497005) (lf 8560181059691454447664) (lf 7315497005) (lf 7315497005))) (node (node (lf 50031738707979) (lf 98967589650476) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716973740197) (lf 1022431474957811738) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 7674566191972782178324) (lf 48933972254741) (lf 48933972254741)) (lf 137454121795762)) (node (node (lf 105014166282383) (lf 113262180548666) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 1022424879901212728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 7969786155846221561878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260675))) (node (node (node (lf 13758734477) (lf 3342661) (lf 13758734477) (lf 13758734477)) (node (lf 7046897705) (lf 131956025983066) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 5903651734897633214476) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487591464) (lf 7674701306558673305632) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040386703) (lf 1130525561790906382) (lf 16040386703) (lf 16040386703)) (node (lf 122609439695047) (lf 7231817309306648477710) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735119) (lf 8560181067388035842110) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407194820747) (lf 138550008840236) (lf 120407194820747) (lf 120407194820747)) (node (lf 65424767508503) (lf 1022424878290599968) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 8560117993903508357140) (lf 48934106488855) (lf 48934106488855)) (lf 8523800631)) (node (node (lf 8191210140627843104910) (lf 113263388508236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 1022424880303865918) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418639) (lf 8191291199919214952470) (lf 69825364418639) (lf 69825364418639)) (lf 3326221)))) (node (node (node (node (lf 1204363) (lf 3277083) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1867876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 1130525565414785092) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 7231916395095520575514) (lf 1859683) (lf 1859683))) (node (node (lf 5435957263) (lf 3490133) (lf 5435957263) (lf 5435957263)) (node (lf 1532075) (lf 1022398488668962828) (lf 1532075) (lf 1532075)) (node (lf 5167996939) (lf 6789194529629104635916) (lf 5167996939) (lf 5167996939)) (node (lf 811083) (lf 7674728330355460833316) (lf 811083) (lf 811083))) (node (node (lf 963857191877664914) (lf 9297933719155262193694) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 132503030833321) (lf 1022401787874983958) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858316945) (lf 7969786151448175050766) (lf 114912858316945) (lf 114912858316945)) (lf 132507192074417)) (node (node (lf 846764701211852940) (lf 113261777895476) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1515577) (lf 1022439172210409508) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 7010456384819777716246) (lf 66526426865737) (lf 66526426865737)) (lf 1007707))) (node (node (node (lf 1384601) (lf 3211569) (lf 1384601) (lf 1384601)) (node (lf 810742502202319010) (lf 116562057658446) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1613893) (lf 1044959922079203408) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8191291202118238208026) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027202705) (lf 3318163) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059301) (lf 1130517865075179532) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 8560181039900245147660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 7010609521500759752752) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 117658348077086) (lf 10805780631) (lf 10805780631)) (node (lf 6863008549520194945170) (lf 1022439171270885398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150867) (lf 7674521155976508391444) (lf 14430150867) (lf 14430150867)) (lf 974931)) (node (node (lf 52228882915343) (lf 126456051843126) (lf 52228882915343) (lf 52228882915343)) (node (lf 1116994424628740264) (lf 1022424879364341808) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232909840411) (lf 6493992586751244533782) (lf 52232909840411) (lf 52232909840411)) (lf 140204511707358))) (node (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 126458065109076) (lf 15503646887) (lf 15503646887)) (node (lf 125358554316997) (lf 6493920523659648335884) (lf 125358554316997) (lf 125358554316997)) (node (lf 1044962122311188646) (lf 7674638256163890004000) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14161240211) (lf 3506539) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 1130500273023090702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 7010438366023221690382) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 7674692312553558081592) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671579283) (lf 9297969755648862617644) (lf 10671579283) (lf 10671579283)) (node (lf 101716973625493) (lf 1022407286104293408) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 7674584206371291693076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389566565)) (node (node (lf 105014032031895) (lf 126456320278586) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648939) (lf 1130525564609478712) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980287693) (lf 8191183113528157863958) (lf 16980287693) (lf 16980287693)) (lf 3383707))) (node (node (node (lf 1215988393138315274) (lf 3260743) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 15637749927) (lf 9372081016405773746266) (lf 15637749927) (lf 15637749927)) (node (lf 126458200178887) (lf 6789095450437302304780) (lf 126458200178887) (lf 126458200178887)) (node (lf 128108608659625) (lf 8560181050895361425440) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 954862087250813074) (lf 3391869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1071953479747289230) (lf 1130491477332590612) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131406606491791) (lf 6051252710184853962766) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974511) (lf 8560289157077627813956) (lf 1974511) (lf 1974511))) (node (node (lf 10805797005) (lf 116559775957036) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855638) (lf 1022431475360464928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 8560145015501272629268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 1297054836638023696) (lf 126457528238156) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685107373) (lf 1130517868430622782) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099727) (lf 6125039693076896153626) (lf 122610245099727) (lf 122610245099727)) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 2064508) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551833759) (lf 1130517868967493702) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892579) (lf 8560081968405024210970) (lf 1892579) (lf 1892579))) (node (node (lf 3288604689) (lf 3490135) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 1130491476795719692) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 7674638245168773726220) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 6936768496512700645414) (lf 1958125) (lf 1958125))) (node (node (lf 1253401) (lf 8412535039611866890270) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 1022413882503069718) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 7674692289463813898254) (lf 114912791199888) (lf 114912791199888)) (lf 132506789224625)) (node (node (lf 34636831121435) (lf 138550545711156) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524279119897) (lf 1022421580158320678) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900403601495359512) (lf 6051252714582900473878) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056411))) (node (node (node (lf 1812045835) (lf 3375413) (lf 1812045835) (lf 1812045835)) (node (lf 1026919682631073957) (lf 9371909873022863589454) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 55531042086981) (lf 1044959923018727518) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 6493992592248802672672) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 1130525561656688652) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 5682263785514463297550) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 7969840213335401267248) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393365) (lf 9371927861033094037534) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286629) (lf 1130491477735243802) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 6493947549655459119124) (lf 14698602707) (lf 14698602707)) (lf 679987)) (node (node (lf 52231030431767) (lf 8486466144289054965814) (lf 52231030431767) (lf 52231030431767)) (node (lf 1116994424494424216) (lf 1022435874480783408) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696388194831515674) (lf 6789149499130388987926) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8523849849))) (node (node (node (lf 9887797121270329483274) (lf 3350935) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288670247) (lf 9371927891819419615318) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 5682272791614206427148) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 7674674284960909033504) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879637135) (lf 1022424877082640398) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 8559964868217642598414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 8560145035292481929272) (lf 16980484269) (lf 16980484269))) (node (node (lf 12550627475) (lf 102266124582956) (lf 12550627475) (lf 12550627475)) (node (lf 828761849185206420) (lf 1022413883174158368) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916741) (lf 6936768486617095995412) (lf 14295916741) (lf 14295916741)) (lf 7852564533)) (node (node (lf 122608365592731) (lf 139650460008506) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 1022425979681292348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553096569036) (lf 8191201127926667378710) (lf 138553096569036) (lf 138553096569036)) (lf 3260681))) (node (node (node (lf 1216014782356905994) (lf 3440973) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12416589993) (lf 131956831289446) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 6051252709085342334988) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 8560262115688654241824) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777031044749778962) (lf 3506557) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1450033) (lf 1130500273425743892) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 7231844330904412749838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 12684845197) (lf 138550008840236) (lf 12684845197) (lf 12684845197)) (node (lf 101717107957911) (lf 1022439171941974048) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 8560172037099036901396) (lf 119311441748119) (lf 119311441748119)) (lf 8120901689)) (node (node (lf 1297054836638023696) (lf 131955220676686) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091061) (lf 1022439173955239998) (lf 16980091061) (lf 16980091061)) (node (lf 122610245034143) (lf 7010483408616565243930) (lf 122610245034143) (lf 122610245034143)) (lf 3195157)))) (node (node (node (node (lf 335889) (lf 3260709) (lf 335889) (lf 335889)) (node (lf 10773348927599102173218) (lf 139653278580836) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4765294659) (lf 1130525565549002822) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 7674692296060883664922) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10805715087) (lf 3277145) (lf 10805715087) (lf 10805715087)) (node (lf 26941055082509) (lf 1022418279878557708) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 7674674273965792755724) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 8560118003799113007142) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 112160789856286) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 1022424877619511318) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8191210130727875624974) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 52229017165847) (lf 9150422830154240180278) (lf 52229017165847) (lf 52229017165847)) (node (lf 11511308765289616048152) (lf 1130517866820010022) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 6936696430122569564182) (lf 136903762043033) (lf 136903762043033)) (lf 16980484285))) (node (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 1324114368224616482) (lf 131955220676686) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 11953940565911115702338) (lf 6493893502061884063756) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108203214782563847118798886) (lf 6494001599448057430048) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 1022399588314824718) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513101) (lf 7674512145478718750734) (lf 15906513101) (lf 15906513101)) (node (lf 7315693645) (lf 7305793455477668479024) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 139648580960286) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025198314593337380) (lf 1022418280818081818) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 8559982885914686996500) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 122606352326811) (lf 8486529194683838267446) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665770) (lf 1044959919931719728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070875) (lf 7010555464011580047382) (lf 14967070875) (lf 14967070875)) (lf 211114689265784))) (node (node (node (lf 13758472331) (lf 3195205) (lf 13758472331) (lf 13758472331)) (node (lf 3825541157) (lf 139652339056726) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504854519879) (lf 7231799293808627335180) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454227497) (lf 7674692299359418548256) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1243039680132456466) (lf 3506547) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 12819194023) (lf 1130517865209397262) (lf 12819194023) (lf 12819194023)) (node (lf 114912858267791) (lf 6493947546356924235790) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 8560226100085774745656) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698373275) (lf 119858310889516) (lf 14698373275) (lf 14698373275)) (node (lf 31339772796951) (lf 1022420480244023328) (lf 31339772796951) (lf 31339772796951)) (node (lf 972894631594852500) (lf 7969786154746709934100) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147479)) (node (node (lf 122608365592719) (lf 126456320278586) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 1130522266342981692) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 8560145016600784257046) (lf 52232909938719) (lf 52232909938719)) (lf 3195149))) (node (node (node (lf 10671480971) (lf 3490127) (lf 10671480971) (lf 10671480971)) (node (lf 3959791659) (lf 139654083887216) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 7674566187574735667212) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425576) (lf 7674638258362913259556) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (node (lf 1369155862660481040) (lf 1022425976996937748) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 62127843434573) (lf 8560009904213916385294) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489)) (node (node (lf 12684894357) (lf 112162266251316) (lf 12684894357) (lf 12684894357)) (node (lf 105015642841255) (lf 1022413883442593828) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 8560262109091584475156) (lf 122609976631447) (lf 122609976631447)) (lf 16712007896)) (node (node (lf 88521290481808) (lf 1736788) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638576148511) (lf 1130512371275055172) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699579551) (lf 8560009910810986151962) (lf 140202699579551) (lf 140202699579551)) (lf 3326229))))) (node (node (node (node (node (lf 286739) (lf 3293463) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309471) (lf 1022435875822960708) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144036915530023070) (lf 6789194537325686030362) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1140973581) (lf 3375445) (lf 1140973581) (lf 1140973581)) (node (lf 12550774955) (lf 124807724097604) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 7969732107153134878732) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 7969840206738331500580) (lf 892971) (lf 892971))) (node (node (lf 118209782145171) (lf 6641602572536254922782) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174686381) (lf 1022439171136667668) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540187664) (lf 7231916388498450808846) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 62129454063665)) (node (node (lf 1220749) (lf 138550545711156) (lf 1220749) (lf 1220749)) (node (lf 828762948696850582) (lf 1022425978070679588) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999917328870719638) (lf 6493947550754970746902) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056315))) (node (node (node (lf 1188989886728962064) (lf 3309863) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 125906229436579) (lf 131955086458956) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1022439175163199568) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 8560172040397571784730) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14026940557) (lf 3473755) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238057828838834188) (lf 1022425976460066828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 7674701295563557027852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 7674674293757002055728) (lf 1859787) (lf 1859787))) (node (node (lf 5972959257) (lf 9371873817837565493278) (lf 5972959257) (lf 5972959257)) (node (lf 12282388627) (lf 1130517865746268182) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 6493929535256949604372) (lf 6107619411) (lf 6107619411)) (lf 958515)) (node (node (lf 34636696870935) (lf 119858981978166) (lf 34636696870935) (lf 34636696870935)) (node (lf 136901614280873) (lf 1022420481317765168) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354006220952) (lf 7969714098252183502870) (lf 136354006220952) (lf 136354006220952)) (lf 69826975227999))) (node (node (node (lf 11476885643) (lf 3309881) (lf 11476885643) (lf 11476885643)) (node (lf 15503532199) (lf 117661971955796) (lf 15503532199) (lf 15503532199)) (node (lf 116561924366530) (lf 5682263784414951669772) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143297191) (lf 7010555469509138186272) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (node (lf 8707655931444491223180) (lf 1130493675953225742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 6124994650483552600078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 8191291214212866113584) (lf 16175177957) (lf 16175177957))) (node (node (lf 10404224882845061103626) (lf 8412526040109193527340) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740181) (lf 1130517866014703642) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 8191075026037589147668) (lf 64327403610133) (lf 64327403610133)) (lf 8389599349)) (node (node (lf 122606352326799) (lf 116560715481146) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559987) (lf 1022431476971077688) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794261) (lf 8191147084731138834454) (lf 1794261) (lf 1794261)) (lf 3293443))) (node (node (node (lf 918828891648401546) (lf 3162439) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11342766245) (lf 138553095848026) (lf 11342766245) (lf 11342766245)) (node (lf 117661570228418) (lf 6051225687487578062860) (lf 117661570228418) (lf 117661570228418)) (node (lf 108807751488355205353373736) (lf 8191210140623480274976) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12147957909) (lf 3187075) (lf 12147957909) (lf 12147957909)) (node (lf 16040583311) (lf 1044959917650018318) (lf 16040583311) (lf 16040583311)) (node (lf 122609439694991) (lf 7674539167076483022862) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194343) (lf 8191291221909447508030) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073901723) (lf 139649520484396) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 1130511269347491872) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 7674692292762348781588) (lf 47834326425623) (lf 47834326425623)) (lf 7986798679)) (node (node (lf 8191210140627843072142) (lf 116561923440716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 936853182742134846) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641437727) (lf 8560226081394077073430) (lf 52232641437727) (lf 52232641437727)) (lf 3162383)))) (node (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1884262) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 1044959921273897028) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 7305703371390492999706) (lf 827491) (lf 827491))) (node (node (lf 2214731789) (lf 3408215) (lf 2214731789) (lf 2214731789)) (node (lf 1400971) (lf 1022399588180606988) (lf 1400971) (lf 1400971)) (node (lf 6107553867) (lf 6936768482219049484300) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 7674737337554715590692) (lf 811051) (lf 811051))) (node (node (lf 963870386017198226) (lf 6862999530218191224862) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030833297) (lf 1022405086409916438) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 8560081961807954444302) (lf 132505178595473) (lf 132505178595473)) (lf 132507057856721)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 1044959919126413348) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 7674539171474529533974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1007675))) (node (node (node (lf 11275534480) (lf 3244337) (lf 11275534480) (lf 11275534480)) (node (lf 1026915284316102818) (lf 8043744299713359953998) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412128323) (lf 1022439175700070488) (lf 46734412128323) (lf 46734412128323)) (node (lf 1062977070778040516) (lf 8560226083593100328986) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 95119232770189) (lf 1022435872064864268) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432139) (lf 8560226075896518934540) (lf 14027432139) (lf 14027432139)) (node (lf 1663147) (lf 7231970450385677025328) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 8412679154799943008286) (lf 12416393367) (lf 12416393367)) (node (lf 1482805) (lf 1130525562327777302) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 7969669061156398088212) (lf 14698586323) (lf 14698586323)) (lf 974899)) (node (node (lf 52231030431771) (lf 136351656640566) (lf 52231030431771) (lf 52231030431771)) (node (lf 1116994424628740248) (lf 1022425978875985968) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12765696389844703002698) (lf 6789140491931134230550) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 140204511707326))) (node (node (node (lf 42334217707533) (lf 3473723) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035927981128999074) (lf 131955623329876) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 6789068428839538032652) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 7969786161343779700768) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7748434236364146507923) (lf 3539307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243179) (lf 1022418280012775438) (lf 12819243179) (lf 12819243179)) (node (lf 52232238784527) (lf 7231799294908138962958) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 8560136028093227171896) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671579275) (lf 9371756731943835041836) (lf 10671579275) (lf 10671579275)) (node (lf 103915996881045) (lf 1130493677161185312) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368595) (lf 8560027921910960783380) (lf 14564368595) (lf 14564368595)) (lf 8389566549)) (node (node (lf 122606218076311) (lf 131953878499386) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015911276699) (lf 1044959920468590648) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745101) (lf 8560117995003019984918) (lf 1745101) (lf 1745101)) (lf 3178761))) (node (node (node (lf 9961593097067841052682) (lf 3293511) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879653541) (lf 131956697071716) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575865442498) (lf 7231817308207136849932) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 8191291205416773091360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1071961176731369614) (lf 1022407285298987028) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 6493974567954688507918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 8560226107782356140102) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894363) (lf 119858310889516) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730988573316399126) (lf 1130517866417356832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 7305793440084505690132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66528305946681)) (node (node (lf 1297054836638023696) (lf 138552156323916) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091067) (lf 972881979761164350) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 6493974574551758274586) (lf 140202699612375) (lf 140202699612375)) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3293473) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 2080894) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 1022435875957178438) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 7674674281662374150170) (lf 1859779) (lf 1859779))) (node (node (lf 5436088337) (lf 3178841) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1022407284762116108) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 7969786150348663422988) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 8191147093527231856678) (lf 1941731) (lf 1941731))) (node (node (lf 1677910037) (lf 102265185058846) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 1022418280549646358) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360118928) (lf 8191201123528620867598) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1085498367919587536)) (node (node (lf 52229017165851) (lf 102266795671606) (lf 52229017165851) (lf 52229017165851)) (node (lf 11511025036863824265240) (lf 1022424878693253158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601361141784) (lf 6125039690877872898070) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 2056379))) (node (node (node (lf 1812062219) (lf 3424565) (lf 1812062219) (lf 1812062219)) (node (lf 1368103) (lf 119860592590926) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827842) (lf 5534662810227242549260) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1892455) (lf 6789140497428692369440) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (node (lf 103915728511117) (lf 1044959917515800588) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 5903624714399380570126) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 8191201142220318539824) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877013) (lf 125354929586206) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286613) (lf 1022407285701640218) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 7231817312605183361044) (lf 14430134467) (lf 14430134467)) (lf 111830139851395718072385586)) (node (node (lf 52231030431759) (lf 125356540198966) (lf 52231030431759) (lf 52231030431759)) (node (lf 1531963) (lf 1130522265537675312) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 7674593214670058078230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8523849841))) (node (node (node (lf 1207006484530069517) (lf 3547567) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825541159) (lf 125358687682646) (lf 3825541159) (lf 3825541159)) (node (lf 12027664488512367419458) (lf 5903633720499123699724) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 57731273498697) (lf 8191183119025716002848) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1243022086067363858) (lf 3391859) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12819243151) (lf 1130511268139532302) (lf 12819243151) (lf 12819243151)) (node (lf 122609573945547) (lf 5903651735997144842254) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906480301) (lf 7674728341350577111096) (lf 15906480301) (lf 15906480301))) (node (node (lf 14698111123) (lf 112161729380396) (lf 14698111123) (lf 14698111123)) (node (lf 846776247694688404) (lf 1130500274231050272) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368581) (lf 7231916391796985692180) (lf 14564368581) (lf 14564368581)) (lf 7852433461)) (node (node (lf 105014031999119) (lf 112162668904506) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150619963546) (lf 1022431477239513148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 8560136009401529499670) (lf 1826911) (lf 1826911)) (lf 3293449))) (node (node (node (lf 9731956875) (lf 3457357) (lf 9731956875) (lf 9731956875)) (node (lf 15637815465) (lf 138553901154406) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 6125039685380314759180) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 8560289137286418513952) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777044238889312274) (lf 3539325) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 62125695672361) (lf 1022418280415428628) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125265038) (lf 7674566188674247294990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089199)) (node (node (lf 1269901) (lf 7822239241346715402292) (lf 1269901) (lf 1269901)) (node (lf 105015777091751) (lf 1130525562998865952) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 7674737328758622568468) (lf 122610110881991) (lf 122610110881991)) (lf 66527500640313)) (node (node (lf 158331889188880) (lf 138552290541646) (lf 158331889188880) (lf 158331889188880)) (node (lf 16980091053) (lf 1130525565012131902) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612319) (lf 7231844337501482516506) (lf 140202699612319) (lf 140202699612319)) (lf 3227925)))) (node (node (node (node (lf 598033) (lf 3309861) (lf 598033) (lf 598033)) (node (lf 10773348927599370633253) (lf 138553901154406) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 97322144410151951708749891) (lf 1044959921408114758) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139018789) (lf 7674701303260138422298) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456911) (lf 3342681) (lf 11879456911) (lf 11879456911)) (node (lf 33538393350157) (lf 1022420478901846028) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 8560117989505461846028) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 8560136018197622521894) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 7896134291938117009438) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 1022425977131155478) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8560172033800502018062) (lf 5839167571) (lf 5839167571)) (lf 1085498367650955440)) (node (node (lf 34636831121423) (lf 112162400469046) (lf 34636831121423) (lf 34636831121423)) (node (lf 101717107974297) (lf 1022435873809694758) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762026649) (lf 7010483406417541988374) (lf 136903762026649) (lf 136903762026649)) (lf 139105000063164))) (node (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 10847144912192706764834) (lf 138552290541646) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 11953940565911115726917) (lf 6789041407241773760524) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 108203214782563297027211302) (lf 7674593220167616217120) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884133) (lf 1022401787338113038) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432077) (lf 8559955861018387841038) (lf 14027432077) (lf 14027432077)) (node (lf 7315693613) (lf 7674728336952530599984) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 8486529181489698734110) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025198314593337364) (lf 1022420479841370138) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 6125039689778361270292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795)) (node (node (lf 88521357582479) (lf 9150611981338590085174) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 1130531061630828592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 7231916392896497319958) (lf 14698569883) (lf 14698569883)) (lf 211114689233008))) (node (node (node (lf 112711552835723) (lf 3227973) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046766629) (lf 8486529212276024311894) (lf 7046766629) (lf 7046766629)) (node (lf 118211393151171) (lf 7305586270103599759372) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738633) (lf 7969840204539308245024) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243039680132481045) (lf 3539315) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 11476983951) (lf 1022435872199081998) (lf 11476983951) (lf 11476983951)) (node (lf 131406606508239) (lf 6789095451536813932558) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 8191237177614407335996) (lf 7584211023) (lf 7584211023))) (node (node (lf 102815008776339) (lf 1409068) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 1130506871300915232) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 8191147083631627206676) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 7010483411371519295630) (lf 131953878499386) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 1022439173821022268) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 7305793441184017317910) (lf 69825364451407) (lf 69825364451407)) (lf 3244301))) (node (node (node (lf 13892706443) (lf 3178833) (lf 13892706443) (lf 13892706443)) (node (lf 3959775267) (lf 139654620758136) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 7969714092754625363980) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621465768) (lf 7969786163542802956324) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 100615985504407) (lf 3441023) (lf 100615985504407) (lf 100615985504407)) (node (lf 1369155862660448272) (lf 1130512368053829652) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434569) (lf 6493992582353198022670) (lf 62127843434569) (lf 62127843434569)) (lf 7584210993)) (node (node (lf 1319061) (lf 116560312827956) (lf 1319061) (lf 1319061)) (node (lf 105015642841239) (lf 1022418281489170468) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 8560289130689348747284) (lf 122609976533143) (lf 122609976533143)) (lf 16712007864)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 936856481277018180) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699514015) (lf 6493992588950267789338) (lf 140202699514015) (lf 140202699514015)) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p31097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c11a829f169e014412d87dd1e660c025b3cb570e9a1aec30d860f0f0e1ab45b38621089222cc00b88e511e21e6c1ee829f0592014411787dd169e23a412d882d06012ede2a0874d0d76186c30787950f261e1c5ee862111662394478879b203a2edc0fb881311c2226c2c885970abe11d4300846d183b404c60e4bb7a03a0f743ca879715c22edc6048033053e11242ad8051002200540c687dd02d223a40c7901f902207d280ec127023e30242ad8b0497bb150439d86ad0f2e10b42ae818901d60b2480e8127176e2f7414f8955928a0f844aa501d83ee204440988e911c21f7444d901b15c22edc0198051053e2f7280dc47b0b2d30367fb87d0956b204c0fb47ef8e2a1e5437d876d0ef6303405380ab0142143c28887ef0b3217523f7c0850f2a1e4c3009013156a2f345dd8b7715ca00cc130812520362cbc0cc82ff00da20cc45687eea0370984042802905fe20bc41988e1115a210c3f7839b00da0d6c0c78110981b1dec38a866f0cee303480cc59f005d30363ca85d50df6142c6065017816603d2606c7950f2600bc08a859d027618042368c0d20271e4c8099015a02a29042ec8a5ca02b176c2ef8a30a0271e543c9901194d2403e51b85e514a540363ca8793142e28242ed8a02981b2f345dd8b77183a098404a84b7181a11c4805c0270fa6238441782fea01304c40854f519ea21f72803c46b09f120fe472883ea00b1d5446cc8e511b21cda801c8e1113540064078fff91ce1f9a7fec1ef11363fee4708812917b1d843708585117a160a7fcc7610dc213d427988bd8bae113c3d488bd0c75224e3b3856b112618ea7fbc8e90fb93fd604f84f49fe7027c0174ff196b62b0c5888b5316ce095c046836308f23d727f7c59d1fdb0c2c0174feb82763fa6054802e9fcf1a8438c87171fbb02b43bf82751fba00ba7efc6a11fbe283433987190e2e3ee43bf4fe58cee1c627f1c0ab005d3f8603082c89fbf3f743398a0c9fbb1df47edc13d0efd3f663ee88e9100128ce2ed85df14653f5e05082ee9fab212c41e47d5804e1f5444e4fd3861e00ba40dc8e110353f46050802e9f9f04f40174fcd84fa0f8c1e04fcb8dda0bba7e4c3c11f7e16da7e3c535084e119a7e2c0ab0a313f0e19583291ee13de63c986f71ef13f063c6831902863c142d88fbf90a6215c4554fbd8f261bbc3d74891815207f243dc8e51121134e36f84fd0d2621ec269487d915e21f27ddc13d1f7309d47dbc0ad005d3ed642b8852917f234c45f4f638f1e0ffc7b14fb38f1e0c641fe83bc9f6311943244faf9e2223aa7d6c6990d2a10543d94fab815a146a7d4c7970f3d3e9e04f80829f4b115431d4fa38d921e7a7d0c2750769202e473880a9f3f20547cec7d5004d3e6e40988c991c2210a43dc8c911de21ea423c8ad108d3e66293856c9f2f191433e4f9581fe00ba7c9c6cb0e2d232e46586929f231ba43d64f8f8dda0baa476c7970e860ca41958f730b891f263e488ec9f1b0a343584f8b810213d21eac15107a93e2636b80650591228647d88a09f0f119477b4f858d921bac38b4407818a044a1eac7970646101c1ea4f838a6214cc00c4f8182120e2a7bfc6eb0d613df624e8499003118fe308863e9ef7185437884650c9d3de620687ae9eef104c3d748c784da099c31847cd8f9a231c3494efb8d2623ac47d88c6915322a477d8f1c8f971f2c4544f7591de228a7b9c49f00313dc624b849300313c3e78788a2917b22f447f4f6f8c2e186400c4f6d8a6a17c42e2487791a621da7b5c6130d9e18c27b4c081051a102c1774f678e86161a45ec8e51179224e45f88d311253d9634988a711a6232a7b1c319077921ce29a85f10212161a255c5af0956228447d88729ec31c243818eca9ebf228447d88ea929f1bcc12740ed817a03b24a6c6f31e41252e4a5894f0f6e25327aec39b004e21143eac8d10fa93d6e193874501920e127acc42108d13d5e133820104613d5608f80b501ae07c47a9c7f51ea323a44084f4f811e07b2060c0c301821d127a6c01d1e9700d40284f49863a0f4a7a3c31b07093d162b887449e8704d40174f418c8a3cc2323c6150c8e1ac279fc201045d3cf6139867c9cd339a473684711cd539a623b847d1cd10b0616084c100cd3cee37b84189e7309841cb4f3785061b5c79ac4950d613cce474882c9e63093c00b846a9e5f136c28c4f2d876219ac1184e718e0a1c247384f2b8c2a3ca63c987449e4f0d5c1d54f2582f606041ab481991d22062790c2671e413c8e09c81fc9e430804127486784d600ba424c8e710cd1c9e3c487250b660efc45087270f9a23ac3cd47258f12212442887cd0f9623ac45485b10b661c94342879a9e3f1e44367879e9e3b1e2c3b284030f513c6e78d879b11d61f3442488d5077a1a3c39b4f1b8d061a1c39b83bd1e332364472884c9e2f00a42d14f1590f21a4c3e588cc9e271be427c43af8a6a1e541d785c5093e11a2788c8fb10913c3e3e488fc9e1b04240f44ef99df21712780c60f0eaa1afc7804f0b83c60b5c0f04f098c2618ba783c80311c21faa782c14307893c0e3ca85350bda126c2e2484b91de212a780c2190c490ebe24d85350b890eb61d7802d07593bfe3c685210b5d3bf63c68143078123e647d88f89df71f2c4804ef98a7614f629e80189def1854379824d0c9d3bd6014802d0621) (ReplayFast.packedGroup 6 0x2e02421c25317451fbe60680268fcf1ba43d747dd8dce192a3c3c5fd1f2118be30986730c5d18ee2cc85808a0f234c45a45058fde3f9c33b86a10e3a3f7c50a87f50c762dbc3c3861b0df61db43ee818f0a0a1e045ad8aa9005e021418780a5013e220c54a8ac3065e00cc03787eb0fce2384473884310fe141c012802307392aa65ad873d0eda045409881370b3e2c44183888306aa08bc79f801716a60e1c22583631fe202044d045058cee1bec3bd8505005e0ea418388838f2e25541fc8b5e8a0b0214052809f0a0a2a54561887f0066239c3f3806e8fbb18ec3c38fe70cee1fbc7ef861b0d421c743fa87930fba0b5c5b18a170f2e1ffe4e5840112351f76350871d0fea2dbc37d8ac3011a2b1c282887f11ce1f9c0388033006e2a540bb8b348c771e1c7ef8fe70fde1a8438e86770c1e1f74554863b1106063c3ca87930ffe027c017859d201a181461447ff831e2b743ff81a10332064c6148b27168e15e4449c0c50219220e48d812511062b7404481f5155a203a441c08113e518ee7ef860f1fce1fbc350871d0f0e1f7455481250b1219bc33b86510f2a1e4c35586fb012e18ec04f802f0b3a403450189f3142e282450785270dc2224c227847309de141c3028883031e23443dfc81503e918ee04b8fdf0c1e3f9c50a874d0fde1a8438e87870fba2aa409286bb0cde194437d876d15a207d44098815102e238446888ad1086220c48285070f7e00942398479073618843b288b111f622e450786e10c752b467f387ef0d421c743c387dd0cee063c563cfed0fff1e543c986ab0d42167430284f513e51f763c38fe70cee1a843f7871d1fbe2854337861b0f020c2c017812f022a3d0c37d876d158e30945818b2701661f740448add05ae2fb40cd81f10f2e203c40b88e7115a1ffc48280f501e61efc2b1856507fe30a460a84e913891f760978b27074a04543ee8bed033607d440788e70ffe03d4079855f0aca0da460a8f3117392b1e01781150df6025c282888311a220540fb45058a0e141423f847308f2129460c8c091577108422447dd875204543c987970fba0b5c0c7830703ea0fe44aa880f15a22ab647387e700e51f4e47087d3004d2aa633786770ca21dec7f685890b3a1e543c986ab0d42280c4f98a17201a28245078527179a1b8430288930102113c2794aa5916623944784a8b825e00ba3eecaa508311e1e7ef860f1fce1fbc350871d0fba19dc264866f08da113c3288a8b0aee15fc3c087930f0e1cec3cb8a17141e272c45e83ff13522a961d28fec951719dc337873b15161e042c1812f1fd92a2e32887950f262bfa44cc7a5142d1fd67f5897b0f011f762648fdf1fce28543f786a10e3a19bc33b87950f261db45528aa90f0225ec3fa87dd08e61334265889916e62b0c5bb809f0c1600bc7a1818f03b204545768b11016615942ca80f5139b225c44dc8e70ffd22663c087dd0996133423984c90e9a1e543c980971132027c3008ae491331e0426487950f261e5c37d876d005e3d0c08a812f074a226444d8b2b15c230c4582860b016607745f881f5101e205c47388ad0ffe241480b80f30f7e11541ff89cc91371e0401781150f2a1e4c3c387970eda3ff42cb8541169d22663ca87930f2e063c3058419165e066c5fb47dd92f613243ca87930f2e1db46128b6f08ea049c3ee802f1e8604bc1d28b03164e15942ca889711ce1ffc80b818f03360674305841917ed1f7609384750992186c3ca8793010a029404f8aad15ba00cc2688c290c16063c0f78811102623a447087dd1136014c2cb84a50a8210d42268c048feb3f9c33b86a10fde1c747ef8a15154a2aa43c0897b0ca21cec37d876d0abe1614097802f010a0c3c052809f0fea30945b78475024e165444d88e110261fbc7f386770d421c744bd81f716dd1fd63a686bb0c36183c3c38473099a2b845618a8b024e165444d889911c223a444087f50a121294253862115ae22cc226844911ca15042ad801711e22aec117879b01be0cec5634aa98cde19dc7f78a0308aa283a552c4c91fbe3f9c33786510c1e1e543c98aa9154a2bfe2cc8a0f142e28244fe86e30ec2177c2478eff0c7622fc4534aa98fde30547ef8fe7142a1a8438e874d0d7619dc328861b0c1e1e1c39d86fb0eda1e0460c847f12f62dac04b812716ce157c2c28595025e226c44c802f11c223a418780a511021fd45548509094e12943108bfd1166113422488e50a82156c00b88f115fe08bc3cd80df06762e225b3c4c9154b1e543c98b6692f704e47f448d791de235c39b47ef9fbe28547f3866f0cee1c543f78aa517ba1e0430d873b005e3d0c1d2855d096e112400b824f204525564aa83e307ca25ea811c7930d5a1a843cb82ed05d6106404085149ff707bc7fd880297bb1fbc3c0874d0cde19dc5ee5021812a07da80ec5452036404e06c8f339132307647487f497bb1e543c987870f2e2d3e01783a9074a27f450b8a0f139628244c089a90ec214845a74aa59fbe3f9c50a87ef0e2a19bc33b86510f2a1bec04280a7015602842878511154a17525dbc43513d12d3e18b83e107fe3c6a552c76d15492ac644d88e115692a962a087950f262d3c5588a95024e07dc40988e11136406c2c88597154a157c23a8f5916cf180460e4b4f8c361cec3568bb716ae2b0c0198b67085a15740c480eb0592)) (q (ReplayFast.packedGroup 6 0x428e18d8352a09f413c3cf48cb8dee232a850c75b11b1427e1d08780a13b1a1c3cd509b86360e841a8509985060b2284bc28305dd425614186b0a127023c02b509182860f0a847c52d0e8941de204832320ee1eba846c5210b61422e21a8624a11308ac1ab508787d20c7481b508587d233d2841c31d17fa33d2840c0eb06a5237618c83fd11b941fe7be86b0a0fb20bc464839ca0f72ff41ec502f8de240ba83cc68d0b5d41863a886c320c141de352907587b605e41e9507380720062838c6e114fa23fc78e506f8dca3c72836c22b06b141ae360879aa0d303c42c5856ca0cf1b047b650658256042a46ec8ab0f963ed448088d30d163c72454c14311ba16c434588a8a0c708ac318506187ca1e6a53ec6110ed2236253cca790f6a29f282fc0eb0ab9130e26186b0a0bb09f41f18fb2a0b71fdc06b4f9f9f3e07b282cc7d30fd5415e01685a89f3303c43b58f98a0ab0c641df505382620442828c4910c05413e34a87aea09b1bdc3d7504b827616a2824c1390765411e014851aa08b0c741a94fcd87da3f32821c2bf0d614106115903f8da618d281ec6f90d6140ee09d85a6a0730c743a25037851a0f6281ac28719e940ce11182c4a063028428d502f88ca13ba816c7452057109422350298dde1eb2813c75711b1409621a86bd114e141c31050238ca21df280ec66b0de61922806c2050459401e2108466912b225445147498e92149c2c58fe89ff309b43404ff1886e215401343338666188a7f7c6cf1e113fa621a8b889fcf04f42d44fdf84f219ea7e6c28707b1230613c867e90fb0fa41ec456f84ea0eaa26ac48f0a4e22ec4608f7510fa22542db84d5034a15ba7e4c7d11f83209c11d4fb190661f427d2c28d07a53e8e7b685b290a71004429872e906b086441a4f918caa2c1635e8b0497132e244744f7791fa3dd44744f6d9ebe1e6a7b4c6c30f353d2607b889b0f893d0e0208fa69e8301040414f3f8dee1eb2796c6210a96223445b44458da211147844f1b8a4e3c1624585ae9df309dc33d4c19891e16ba5c4c54b11122292180c7d110660c02582c4350c41241635d879a91f71bd43d644f18d4613c2477c42108d523a62458efe906b1d5441a48bd8f1622f2473c78b1ff123963c78fc889a7121c26944ab8f1a12aa471c2711e5923863c48f1a91bf09f460c48dd87fa3f0246dc7951df123563b38fa491a71e3c78248d18c222e22467c7951609232e3c98f768f0f1e4c3c348b984ea25ea457c78f1f990f063c783c08c43183c310463d8c2218f23ecc8fb0fb121b647d88b880172344005486191a22182412c8d110492076468881c8fc323443f0483191a220c23f6c8d10fd921ae468886c90bf238442f480391c2200a3fbc8e10fed215e470886a9077215c41d4895915e2252446c8af111921e64578878918b234c465441f91ca107a459c8e511c520de472883691132394444486591ca22ca42ac85510c9227e42a889e910b2154442487190aa21c2456c8ad118920ce4568832904f22b4413481f915a207a466c8ad12091f0e47487c290bb23a442e47c191ce1f02410c8e710411cde46f87369147237439b485991b61cda3ecc8d50e6d1a4e46786928faf2334349441f90b2107a013c7d9004d1f463eb80268f9f1f4401347c58f9e009a005c7c500151f1e3e3800a8f871f0c005485390a6215c48187a88e5f178c2008143077e1cd43c583c10d221cbc34587a911fa23bc45185b6877b1e3c1de43c58f1e0f121dfc78f077d0f0e3c783c28f371e243cd47a98f161ea22d9c78d0b6516de3c685b68b5f1e342d745b18f1a16c22dac78d0b69188e30786228c4b183c3124b4f8d9a2d3a3f3c7930fcd1f7630a87dc9623142c5884ae58d962b92282c7910a093cc63c88fa29e331e4c7c848c78c26231a77ec6f91ed137de3ca8f6c99eb1e5c7a44c3184ce3cfa612c26d1e810b0605382c08f631e4c3d847af8f261eba3d6c7930f591ece3c987b287b71e5c1ed45c58f2a1712106c619041910ae30b842a8c9f185432746318c2618c2319c6130c65193630a864c8c97185432546498c2a19221e9c79707a50f5e3cb83d687b31e5c1ec46358c2618d23cfc7910f3d276e3c489da94db1e24536462f8d8e18ba60cc3e302861c9477e47c18f82002a60ac0450d61303601380d7183a1f42604c46b0c2e109c3a24c058e8a033c5ee4bfd8d520a4c1488bf78e8a2fc629b853900312f763548bdc97db048c80e4bdd8d4e2f360258f6e97473a5475183631b752e7600a800d09452e26370863c96e7028426c8b6b808a020a563c615049a2b1a4edc78d0f1e276a5b3c6730ef92d8e35f821905492d7e53385e3127529b63c6878b14d92d6e37586150cde3ec2542c60f0c222a125a9c59f0f012d3e1878ae087470e941d14b478b321e0259ac011093a401a597c131025e1e02595c77d0efe04f41d54b278aaa1d12588c6eb092213d2582c52f0e890e8e1d1802e9607287c22a8a0495ff19dc1d1877e95db33d46d081a51bed2b96375850b0e392b86375850f0e3903fe1d280ff07092b762ba8780906b183c45888350c460cf4328838d0efd2b5e30a8ac69057234c4154ad1891e3bfa563c66f0fb92b0e33786e70e312ab62b98744916b0cb43a24839916a234c41c4aa9854a20a645988e510512a56352871c91073c6439b487f8432) (ReplayFast.packedGroup 6 0xd841cb524f89d2119a926c25303fe0872925c27904e218c2924c4e91e81491e29685990ab949160f78f5301b1490e2749006a48300dc036523f8daa0fdc3cf523d941a194c507523b80823dba91ac6a9246948e61d091eaa443272c1ff89a896ff48845bf8bc106762bda91bc08915b548d6165910705911c1e3838b6ca467129c0498056a463045c917c0b301e548b63a081c5037e0e2a915c35f072d487e0678f6e971f487460784791859210e90f8843171d48a619d90dca44f023c7a551078c2618648835225826e15642d452238132022c56d497786c625da910d22115f20cd45775221866e0ce45c050e7875a439c1d9521f84be09645bd521d890211f4600521b8992059290cc08f012e2aaa000cc1d00010d361a691eaa42f1c1c18052158e2a3f7a908c08f006a48425f6c0b517d9484e462884f0785260e4bf8983086a25f2908c0511ea33d440f7520f88e61f3a906c6130c2a482e13c867ca3d7184c30c91ea967b2cf459b833915d1482626e8468a40f187c5b25205823203d2901c8611009480639f86150c2e16142c184db08d12f2690087710ee62f22900cbcf0eea30ca8ffc6910b6947f6309861904e608c2796c6bd086a3cb28fdc4e1221947e6187871ca3ef184c30b8557089547d630a86170aee11aa8f9c4b7089147c618682790e3147be05391689f633ec417d51ed985a1c245de4165814e14520b0c16502c23dba8f5c2710461403e3d09015201d47a65ac8b4d06722baa617cc1b185e159459651e7860e1c628f2c2790755478e05f91e180763dba8efc6130c2a00b433d51dd91563ed41df51db815a14620abc15b02ae00628ecc6f50bfe1eca4e6c3ab076a0d6c3b689cd01ed1f563ea858ea3af11d420e854508b6164c435889ca3ab1b4c78451d3826215ec0874f9784da3e5a8e8c49b09e9473e135824ea39b19143be5137a26e042a076c12b01d9472e100822c9d1318d41398f08994b3294744829d1d6d472605280ad098d23b63a188eca38f10d48d451c58922142c81751c384e208d28e0c6e70cde1c5a8dfc615211d46f6262855ca3771b24833c3eb0f3d1c868338f1a8e3f1c8434a871e91ab184446a51b9825a04328dbc12f022123b62e284a111d92ad63e98ab4a2370a14144911aa36b024417d80511fee20b28d9c32101820d5a8d8c32307a546be3b8854aa35b231442c51ab8a0e229a8d4c621095221e445b51a7862a1f628d2c66b0f05468e1c685890f0146863c990ab86361d12152c877105612a485582a4a33f09f41de519d8c5615728cdc13b015607f28ccc32101c20d4a8cbc2cd0592088c14480189e8f0e847a35195826e168a831c6d320c5420e3cb908286ff15d41bf8744a32719dc01751918a26146c05084f881fb004c00680fd21bd463e0118025073245f406d518d8672086a8c5c0c9018e1d128c4c4910df245823f8c45710e21fc28c3c5450166036a8c2c64f0cf5460e194829107b1460606b917f872e45f642387faa2bf11c420e80d922be10da8bdc639047945e6410823aa2ef024c3e244b989b21ac431384b9089113ae32084eb08d144ae89587cea2eb04e404e802e8e171c3c38586b095632ac42c751738ef619f48b98634842f085c21d51738ef64564363867ca2e321c4404516f8a8a107421b44f781a20ce42a2855d06aa2642278c4f109ed45b642a87e4a2d700b42d35169897e146a8b3c0a70a31459637b9163882e1eca8b0c6d72129457e42a87fca2bb00ac28c515b8ca610e28acc77b0cfd455e23b87d29ecf04247b38f8089831a6c35782c4896312c426086b0a2ab09e43bd8680a2a7048c059856501ed15462a88744a297045c05981b301b2452c0375151864e0c841d8514f8e1228428a6c09b21f1452e3fb87eaa29318ac225514781961d128a2c0b301b1450e1028230a28318ac340513f8046007c012821b103e1fec3f1800181ae0004028513d8ef616a289dc55f0b4544e61ba8744a26f0e043a25135840608ba899c0b501b144c626d857f08cd44be23486690a3144b6400912b983a0362894c4690cd2145a893c00100a5449640f87faa2470d8c0ff823ea21f00cc88751219fee1fa288fc7b51429447606b90d301e9446e1908018a23319a4507511786c626a288ac03300e1444e00f802522230a7c17d510f80de1fa47fb8052a21b00e404d8082a2171d041c35109893617d42e2510784de08c2868cf7d21a14416075835306ae440e138822ea203072487fc0a91e4543f60ff821d047e186c31b867ca1f718ac22650f98072019a87bc081083143d629f8744a1e73e0c2ae50f18bb6298a877c08b01123932876c03700dd43ae04b808d19dd43a612a8240a1cf04d41ab50e586f20442871c7d1115a199a870c379025e0eca86fcbf10b0543760ff821aa1b70acc11750d98f2e0c741ec86a90e89435e3cb90aca1830c8c86050d581ae434e60e8800a1a31bc435850cf834a33ca866c33918f5432e1469084a193097c7ce50c78e9e41aa862c51f20d13da63a78f68a1171af484550c38fc21fe2860c405217f0a341ed50bd891612b24e6c9cd0b2542ee4c98a6f043225ca85cc24d071542de1469074a16b0e8485150b381e20db2858c4090f5d42be36a879ea15b0c8c3a250238b12408a855c20f085a18d2854c6f108ca1922853c2190eaa188a852c6910789))) (q (q (ReplayFast.packedGroup 6 0x36ec0128021003a00340098015174e2eac234846b0992157c5f885830b261d142748897019634147ff89cc874b4b4c1cf8251002604f409a83a91d6a35541d292d71d2a4b5496352d78c8a093a96ac0150eda00340098ba7175608c48a4866b1d5e11ac5f68bf1228e38221d2d2d307520e7c128801317563ae412f82591cf23a54116823123aa093c3698283074a4ae2969c39f258a36ec010801d04a202c45d38bab0c8e355482483ad1c8a0cbc1908745019a3824967c191259146ce9628dbb003a00545d38bab0abe158c2338eb70992493c3a28d05019a27369388e088c8f2e9c5d580c0874b0b2425a8646873f00340098015174e2eac193839f1cf2094c12f8e951d720e943228bf708d50e961cf8e7904be3ae4193835b258a36ec012802104a202c45d38bab1d6246cc1d283a10ef603043a28eb51aaa14cc2b289cd22a615144008eaf1fee4b4a8d9c327001a004c5d38bab23662fdc1da51b39d620d6c9628dbb004a00840588eb50aca03dc404889f236615042c751b381624b146dd835b0042159407b880110ba30747fb839f1cf2097c75c832723664b4c757841d259e085e0128021230e151410b52d3803a00545d38bab088e12943a280cd1c1213149548c8ea3670e7c5d38bab23654b462258eaea59f355409a9298876b04f42d3439f864e2e9c5d5839f076a1d12966c4e901050ed675c82591d2a0ddc756835b258a36ec06180cd1aaa38240d383b4a3ab08b48ea8230a59704f42d143b580424b146dd80b101e6200460e83b51e9b0cbc06b43b580424b146dd80b101e6226c40788011fee00741288013045a0a541da81ef1c890ed67a692ac873f0e7c1da512d827a1dec2d2439f974e2eac0608d5506b60054197929107420e7c29c8533019a45247048eaf225a169475a512da58a36ec01080b1002a461c3f9889b01ee454c07985631d62069475b924f1a090ed65d38bab01823554193835b258a36ec12880b1002608c431587451d5e14e40668e09076a04f409c8eb51c8a15140c8912c876b4b146dd8025004209440588015076a19ac3bd8eb508d6151475885651399404e8098592a5934a7c06b52c784a639e294ad2951a09416e82d87eaa58b2e9c5d5918aa587020c68252c1849e3a5295fc123002a4aec05880d9183a204400e81f6a57b06640c98dbb018a382295dc5410a8a111c75752b98842111a1c0c3810b454ade264928ca56b04ec2d152b391961bdc7de91cf05d54ac604984a700a54aa601a8052a54f17e493347db88e6115a2a9c11903223fec07a44cf84f200ba1c0c38102764a9c70492a91b76154c26781a50fb63412957c13b0fb702740fe44cf8aa64a9c70492a91b7602ec1c092af010a02ac04e80a31d66341464780372562014c88787db0992133c4058eb7029216ac30152b1894e155c75752af8aa60e04917c13b03f9452e42388068aa74aa46dd838103f6452c75b81c90aa63ab41b08ea306d23a5409d88668aa74a9c704818f255236ec05d85410aa644b608b912d245d452e1c081fb031e4a9c70492a91b7602ec09d854102fe060c6aa8c8f022e00d406c87f31136202c9179017029217649578ead038a452c68252af86c20da475188671d294aa62ac838125524ab60c18c8ea557180c30286f50f5d4aa69538e091aaa02d41c0813b0a822e9c5d585570b9e153c75792a9031e070c0df8eb71a0a021c9558eb3251a1324876918b0fd6043c3fb80d90e8a04841ba8ea2a557021c25384cf221d4aa609d8ba7175643e2953c17107014a960de81fca54700cc043806ea297021c8a552a1831e07f294ac2e31d59425633986c70e310e061c085538ab235521c0ce4507024a5475b818f0aa615042ab85c71d5e180c9508e0924f642546dd8eb30332138468252a1831e2e9c5d581911b7604c487cd18b021942560bb927b191e36ec25381990166457c68284e91d610e0672290950ab235542a785530a8243e41c08dbb0166491294fcc1d203d0e065d38bab0262043c2d3835b0eda1d141ba83811d463a5412b916983da3e6c1cd50f99c8a42542ac8d550aa615040589244a12b173c5d38bab010a023c04b8089191e3acc682916921f2059437586cd09b242522a9cba7175604542a9529d86e21d1294dc273005d08f631b823ca52b063c0cb819d2535154e08f8125023235547518dbb0aa602f494a529b9b76224c704529984f20ed294bc7f701bd4a5689c810ea43702243f58193243643b2949c20506594a461a28744a4f7073c93d40019fee00028bed17d01bd4a3e0c88f9ea4b3462c92c528d8156145245dc423089118fe46b88bb0c7d4a2e2348ad70a314a2626d857708cd4a1e26292858aae111a941c41d1fe14a061a28230a4ff0674902527d8de2192a01fc11f226500f601e803f0d6149ee2bc8892a4f304c42bc85a2a4ef18ac22451cb84ce472a93ac4cd00dd49ce0d2806ca4e30694876526f824611fc895526d883a18e422c40558066129c02a51f98d9a47e2449c131112549ae051802ea4d3136427186b0a4cf1bd43d952658df213ba931c5f911f549862ea81791e3d0b4616882db0d61497e0e78892a4bb159407a525b816a0ce406b522b84ae48aa92cc1310af2043292bc827047d495608c80bb03223fec0794f3381b215f6799858e819315f4064810ca4a7139c5b5525184ba) (ReplayFast.packedGroup 6 0x44aa275c013045a045c03180b1225600545d38bab010a00bc09c8e45011e025c0448c8f1d66341415784dd09d612c48944a078c86186c6aa8bab174e038c7578545022e018c006832f064208ac8c383530ff221847ce843f010a129401780670272323c0478e448c872eac5d3806b1d62038c7578d55022e018c0098231065e0c848c387f91f3a190c1a9494f8c6e191474a8ba30481190e042802f002608c400a8ba7175604e4722809701123acc682929109ba14e423345a5801a004c87940e3801a004c00a91490c563e0c11883210e8901ae6aa811700c602c40068013002a253c0718eb500d63abc8a4862b24ee15047c18231065e036c8de87f9096e323c7ce857d81263aca035c565022e018c058800d002610742a283a5230e0cbc118861b0876216c42e8849113601ac3e743a58aca018c058800d0fe61fe4424889b1f3a01ae22b925d010a1324035818f2585038e4a780e31aaa004c5d38bab074a3abc42a85a5046215f4190864290ab03bc042802f027a04ec7518ba31c8a0d8404492948b4b186c20e835b022e03bc03180130f8a009c4248855087210ec2528541140e1694127913d1745169631b866b08b6157c2d24a0786b603bc014813d1d462e8c1b0824f1d5a18dc33482e308b2341426484cd0a2e3aca4a7c47508e23ad41d28eae81c7355408b806301c63ad41d28eaf083a27347518bf7140e15a475b8b03004e21544a7861b087615042d0876d1eb9253e009894f04612c0e042802f0276391404780970112323c7598d0509c212fc0b24a0797ee2734751841d00c602c400980f711c6201c4028637108e21ac22b89a5072e0e6c465832f140e08c43da8f1f16052fde20e80630162157c07b88e31002201431b885d10d63e7422b8085099200bc09d859d1c8a19f404780970c36323c7598439094a05924e6c063016204f43bd802f076a02142af8f48929f0c846aa80e31d6a2e9c5d5857d0c87190c1a948e381ee225e8b8845a8c870c84006801317ee44b22bec321001a004c5d38bab1f061d121d2c013002a2e9c5d591490c5608c4190855081c7045c0588013002a454c4008c1d01c63abc8a4862b0a8208c419780da81c7454c4008c1d022e0e4c8c3861b065e08c2031cba7175603040318ea304ae3a541288013174e2eac071824f064e1d141ad80631d46095c74a92c51b76008400e80b1174e2eac0668f5b1c120b8c68281a524820e7e78380f28727151420e9153240610ea071c01500c63a8c12e8e7904ca3ae407191491d5e355412b8e95258a36ec01086370c8a3ac41cf8eb5074a15941c991d6873f00540318ea304ba39e41328eb901c6452475782571d2a1914758841d002609441cf82310cd618dc2d080631d46099475c825d1cf2004c12882310c5208b49628dbb004a0084058800d174e2eac2af8bf108b60a0c3a288710592032c4048e0901ea064472284b5827649aa1cfc0630471038e03180e304730c841a940e3802600347c18d5500c63a8c1328eb904ba39e412b8e95258a094411682310c5218ac2ae82830592038c127832702ee033a071c0631d46097473c82651d7218ac757861b002600347c1854104ae3a540128ba7175618dc322866b1d621d1420e80cb0876382442d885510921ff422d803f0abe40ec72240c38c861bb433f406384a20e7c06180e3047212d403181351aa9018e0618eb904be39e4009825101c608c41cf8063088a08e425a81391c8a4afc75a44b58efa0ec211cc01301863ae412f8e7904a2038c118822d0da60a0c164813d042f018401740e38026030c75c825f1cf200340318f83174e2eac94840c3802600340318f83073e09445d38bab01c635540618eb125ae3a541298e792522225c8ce823081870e7c9628dbb04a2030c19788971d6a1594128839f112e3ad40318541004a008405883ad0eda404a061c0d100c615041cf92c51b76009401082510162036c3fe889f01863abc10b8eb50aca163a10bcbab027a1dec1da889722a20d5c8df862b0cf9030e058802100c6150406d87f910c24b146dd802504a22eac20e83a508763ad430d813d0ef60ed433e9151237d018e9628dbb002a018c7588217065e0c8411c80c31aaa0d5c8a48eaf074a3ad409e913c8187085c1908ba71756030c3a243a58aca009401091870a8a15f211cc063073e004c1d24217873e09440098015174e2eac10b8eb904be096473c8e95045a08c48ea894f0da60a0c16486b1096a111a10bc0631d620e7c9628dbb004a09440098015174e2eac44b8eb50aca085c30d88e3049e3a541298e7922923abc20e80c11aaa151421d885b1092226c22d823922a5238e1cf901d0759085e9628dbb04a2004c00a8ba7175608c473c82531d2a093c31b80c11aaa085c9684897827a1dec1d84217883a00942b2845b10d2307442e8216874b094475c82591d2a093c4a7864880c7094400988971d72097c73c83a5174e2eac06088e3045a08c48ea86d305064ae41648063005d238e6aa88971d72097c73c83a5174e2eac19792910a72033470492c51b76008400e8251016200540178467099201ec682905b24e1225e1d292d30eda0e7c9628dbb004a00841288013002a2e9c5d5877b25ae030475a8e951aaa094c73c91491d5e151444b866b11c64a0419791870fe61ff47ff889f2366164a44bceb5258a)) (q (ReplayFast.packedGroup 6 0x2c400a8ba9174a1f147ce912b11361fe406b8757055e3adc9278d05257a03d4079851f0ed615ac18a8894855f025c15743b5812e15ec2bb8dbb055e3ada160c09b1c8a025c03184e91d6e0abc6dd80c503190abe0ce8f9e80d70a8c758823900aa003400a928900d6028426e802f08d2020c09886f30c960b8c0a681e280d708e406180551d7234140358e091c8a02240318015031a12fc943921b1d5e11f43e942a58df6144a151c2391c8a030c02a8eb91aaa018c0588477054a3acc1518dbb018a04c4704802f010a02848ab912b1a0a1fac2a092bd21da134493c8eb6854700346aa82391c8a0a9475980c300aa3ae403180b100262e9c5d5841f054602140478855011200bc64780f31a0a04f440388011d46209c60e80d7065e0ce473c82c1045a0abc934848905ca0ed2244c4b10e32145a151c2391c8a0a9475982a3083f063c006819d257a3adc68284e10142020a152c0c300aa3ae403182391c8a025c8ab881305490336704806b819a032c03543b59d2a0b7e31c8240854b08e47228097018607da151c06300aa3ae423b80c304723e7c722423d806a4ac211cd2c51b76015475c82391d66120409d85890186355403180b1174e2eac935802f191e021404e91771f3a1f3c6828fff1136202c3fc8ff70c8600cc0d292712266035c02992b101ea05242ec87570a3e2e2207ec03501261fbc95840c39aaa045c07140559aaa030c02a811f0246391425a8eb480ab030c02a8e791aaa018c05880fd047a3ad425a8e45054600bc2d380850136029c2af8d051d664af415290171b7603142bd8e091d6200dc239905924e90a964008c1d01b215042d442a3896a391403180b1026204f46dd8ea30672035c3f987f90ff63ffc44d8821103a211c50392511d623ab415182a510aa3e741718d05257a01cc2289016854b02c4751806323010a8e74a8ba321f908f607e80c31aaa018c058801509d603643f987f91042218415284a505463abc23d916f087e10dc758861b00123e5c33e823d1d290b36096813917450a966aa80c3002a13ac0588063054a3acc93780971c8a060c06142a580aa030c6aa801509d60b34006806701fa0a94369870f0d010b3603180b1010a029c9378eb2854b0a0c16242a38162005427580d90ffa227c03184bb1d6649bc23f808d010a025c682858f005e39142af812d1b76158c2b28eb724863ac207ec0c300aa39e46aa801501fa15041518eb50a8a3abc262844685471db403180b1160503f63b680551cf2355403180b101b21fec42380fd1d6a1dec751814b86720e7207ec0b11aaa03643fe889f0eda030c00a80fd1d5e165c2c8847508fe157c7588eb308d612ec335844881fb355405880d90ffa227c3b6901a818735545d38bab0186045c5fb40c3991e253c6aa80b101b2052c042801f011e024c0438e451d66341411c802f1d6a04b409c80c301fa3ac2061cdbb0ffa227c3f9889b0162003400a8ba71756159492e9153059a164c0c78ba3083a1db404180c305be12e475740fd801a005426e84670106071c07e414b991e253c0588d5501b21fe43f087f31016226c02a8e7900c600340098015174a2e9c5d5912b1e0e12941da926f08f611d47578eb1088e11247c1862723161d146dd80cb064e382496b80351d2a01440ff82a30532002c24484a9054a21d4427841f0a5214ac07a80f71f66052a1dacd55191e253c78384a50162018c89580d90fe6226c00a8eb5076a4a1475743b5816200545d38bab08e211e47588eb304724a248c58e451d6e36ec503927f0ef6157c1da4f07816203643fc87e1174e2eac783494f9aaa018c00a8ba7175615044a78eb5024615147578447094a12dc759809308fe1f3c7fb8f0780a600d4321494f8a82015473c8d55174e2eac4a78bf7a31636ea4a7c0630162045c4a7876d16071dec7518339139b035c3fd88470739253e08b80b120963914047894f01ae0ce47f38ea2929f018c00a87f30ff2226c7ce85a916063ac423884731d5e3acc25b844689d7151495d84c51d5d0e963b683ac859b11d41d242c385861a7416644318a8a44aa1d8cd05259a3ada02ac05501c74b146dd406b974e2eac3a240559aaa018c0588015174e2eac077811700d63ac40718eaf00aa11ec23c8eb51d664a2475b82391c8a10c4017813d1606201c41383b11a0a13744a784688763045c23d8eb50162005423c8eb325123adc11c8e45086200bc58188050fda200400f8ba717560ec464784eb099249c4321ce090c8303348a344eb802600542348641225e145411782af09610ec601983b08863067423c8eb3003e045c05080a71a0a323c019901f0763007c7fb8c1d00a610c406c423982763f8a02acbab174e01ac75880e31d5e355408b8063002613ac3218029010a1f143e9889b0fbe0ec45038e4524d602ac04e8c8f1d66341402a8295047208b21d8c00d00262e9c5d5877b139a0ed41ad8bf125220ec2321c11700c602c40098015005e2c0c4008805183a3e743218f4d04612c0e09d8e45027a281e07780b1002a281c75b857708d6493c3228d0517464af40794a0781de067493f80f30abe0d6c6128ba28c8704ec722809701123acc68284dd225d13ae5d58ba700d63ac40718eaf1aaa03bc0098eb50a8a190c3148a07045a13ac581802f027e060c84c4b038a8a045c03180b1010a) (ReplayFast.packedGroup 6 0x3eda2f3c049008e1ac22c9c0ab0a35164619c924c8afb0b843584547863e00622a1c339053a44fa295d2770c5609cc294c017045d142605685148a071384275c0a10a29132e3758491098b1b2c35844bb825a3f8a1b7c31906de3f541de44b98f2e40e225ac6f70963105c3d7448982b205547b744818d9612441688b108897121c254439f873e24c449385d912690e7e1cf8a350bc229521cfc5e70bba28e2178d27101760e7a174c2f10d4a0ba2218c72b0e521a4a20fc9230bfa28c21dac7b914f50ec67b784210e8a0ca400c438186463e921b2c6170c26112a11cc09d1e8107a608b914481f704bc1bc810a81c73fdc95440db8d8e18c2031c02d005607f202ac7d30fd601b2004c0e3174e2eac1d880090abe0154016806307023ad2066c46724fa11aa035c0330769018e06680090ac63adc2b28eb1002a157c23384db1d6611fc9278d05099208e403181a5091100261b28e4500d6036c75a811d001202c40f480d90fe6226c07d41e9802a151495d84b71d5d03ee06d8eb5023a0d947228055005a00ac05892a101e9036e06d8ea302360d94722800901de0154016802b01620034009801503fa05341c0818f1c122fc407a8801100a3fdc60e87ed01f607a40e3817f1aaa496c06c8e790a82161c13385a909ba4a2a0f4ce091a0a07a401b85fb251a129495683b5810e014a07dc18f038a341401b8183191e021c029806f094a4ada06dc3651c8a00240778055005602c45d38bab01b63ab479181bb038a063c0e48d0501f603d41d8c1170182355207dc00d00260154016802b07022fc4704803704d6005440287ed02fe060c0678c8f064e0c840438587075a01bc264928a81b701541358e9504e239e40ff806306d2036c7e0880681b702c407b80fb022e069c6aa80bf1c1100267598009022e191c6aa406b82fe3552004c0091aaa0d940bf8e4480130d9472280630162005403580db012602346478d05221a063c0dc81c7038a03d47048eb71d5a201c4008805104e307443583b51d2a0da4120823b0c6e00242348eb1074b132c3ed40db80d60e944008805183a018c1608f9d01b63aba1d2c06b06ca391402a802b001a12c480b40db80aa02c400a848108e63ae4758827304f211a473c8ea30cda0ce4225854101b501ae02a8063016200541d2881d076201ac1608f9d10023abc2408c1d1d7209b413982791d2a39e475181ff0672087406d861b0a82112a1d8c0930762323a1dac05504d6099c751925b1cf10ec61b281831c890e961b28e45100a01ac04992ac80d702c407b90170992033402a802b00c600340d2806b1a0a3ac423983b501de11741d28e95174618e413c8eb8874b00b4015886705c612e21b2c0cd01620644902889b101e04640f8435d83fe08ea160c4791f390a8e7a88052818704dc01740558c8e0152035c18f035206941d840559aaa0a8c0628e0906ca01ac75a835d0582015475c84830186018c00a87cf1fee0e9405192bb191e129495443a585460d94096802e86cb0b0415180551d7201ac75a80c31aaa39141b28eb30906018c058912b018a38242418063002a4aec27584a5191e00d402987df0fca3fdc8ab888510223ac428181ef0992065c233857f1d6d0d9615180c5031a355416080551d7201ac75a84830186018c058836508623aba1b2cd5500c602c400a84bb257644aa160c2a300d63ad46aa801506ba0b04722808f09d6323a160c12d1fc6060c160435d80aa3ae40358eb50906030c6aa80b101b21ff444f87710b2d0b360ec91fa858315f464742a380aa3ae40358eb50906030c6aa8063016200546dd82a31d5e151489582c10abe158c2b28eb704723ac2160c4830ee2404a151cdbb00aa3ae40358eb50906030c6aa806301620b341608e4506ba036415187f31d66226c20f901686bb120c166835d0906018c00a92bb09d6129425b8c8f1d66023c8bb91571f3a21243ef8881113a014c2848595000a196422d435d8a82120c16680630162005475892b909d612dc6478eb3011e0d748bb8f9d1d46226c3fc889d01ee035c2ca835b065e0e92166c063016200542af85630aca3adc75884670472132426d87d322563acc44092bb094a140a160d2ad059a36ec02a8eb900d63ad424180c31aaa018c058801506ba3a8c09c802f010a02743e7912b1a0a3fdc160435d8906018c058801517522e943bb90130a82151c2a192bb0896186c1ae84b71d650d7604991770fa2226c45680f70cc6199c1ae836306ca1b6c31f42cd9b76015475c806b1d6a120c0618d5500c602c400a82cd22a6200444d8c1d01b2060c64791771d6612dc95d42cd859a4ab21dac871004d0b3600980551d720d6c25a8dbb00d63ad40618d55059a0ed404980871d6634147f182e3027212e675683611d450ed61da848300c600343e288491136117480b84c90963063c25892c2859b0d6c02a8eb900d63ad424180c31aaa018c0588ba3059a3f8c1d58eb3065e024c60644b58c6e18e496044b1834a05c470443b58906018c0588015010a028c04e91572256323c68287df05834aec01984a500a50abe16e86b08547025c3ea423988ce136c9278eb3011a3412035c0551d7201ac75984810472391404b82a31d6216240618d5500c600541da846709920abc6dd80c50262382401782c11a0a4af4244d05921d90abe04b8eb100c6)))) (q (q (q (ReplayFast.packedGroup 6 0x12b425488e9256e083c10c8655009a13ec2eb89f312be283c8b6902e90773c7c96c482ba5b2198650886c925b50e5630886e123590a9e18b827d0eb21e2c30786bf0432216439b8507105620ec8538b63054e0cf4330865f01220e5480552df9e2222c23a4c74925bb3c7c50652db87ea1e7a96cd2d9142922be1f188af1ed14b663da92d79196285a96ac7af0f621bd430152d38d9a0b1a968c7432302127c2e252cd888210aa0adc15b0942171286ec24921b9461e3089186a58f176c4964bd98e96147c2c5875d17b22362961d23511e142467889090931b179c0c6498b931a262a7e6c15d1f994606192918082cb1b4c14186ed060e1c740b282c8a57b4b0c9428153132541a6141906893271a8c95e498d932613f44c652c58bee4592961d28b1e764a12457cfaf115d4b061a48744a57f05e42e252bd8a6a17bc2e2506f825641ba44ec6e711393c362088f0c913b19a444e8f08a57717a452952b78bbe2b42347c78f10961a3a956c08116213c3e7878c18a52b4a5451bd2ad0bd6178c51b52ad94d2178452052a1a2c20fe294ac93d1266177c4914f8d8dda3e3280bc6ed202d4a3e308848f230d12062408ae4a51717bc3d84f378f261bdc79b52898be623ea943c5fd0f614a162f787ac8d1f1a3c46b528382a24302940c3f124e9107e20f89230bf224b220fc18f0bfe107a93fc31d07d2469a93ec50b0922131a93ac30705063e22939c4150f654356059811721a949762c5925ca4df03bc2b6526d87de0e028d3c40d1f493c563af91a688973c5422551638dee458a935c6cf0c69458e2fe9162a0e310348384f078a423c1a8d8c1972361497622a856aa4b70804163453982ba421a083c1070a72033a928d14d0319428630890a0a49f04bc7d052498d4e1d128fdc3190e9e47ea922c31d17fa21f2921c5470e8948d63a787890a3e45ba347c68f0e660ef28fdc51f23f5486e328921aa4530e843c1521b871a1e0a909c61f087121f618e887ca40718a436c50b38ed642ca1ebc40b07ad153621a854ca3f71dac47051f18d5e0b1a8ebc06f237b40040f742a3806a023c15151b3816a035a86ad0d501e546c605a919f823e4b228b7c61122dd1f1e41387c6916b005400b88b4a17b13f4225454d8a9a42f4068804d03191bf621a87530c1e122c35b850710ee231458286fd095142e620890b8a33b01e40574f9583ca078c03c8f94a31b14d43a251878dc61f328c0c327003116d62da917b8d220f023adc74b0eb545d637c849b0d6145ce42685b50d1a23628b7c76711b11d6e308875b21b540e640f87c691cb0c7c81c48ab8f1e229445588d91f6a1a3c1e248d58286239226ac45509aa23527b2c78f0286122c7b25039850a40e28b6c69b0d5e0b2a212c42522d944ce30986d3208244cc8b6424b8516092c1064eada08240ac756516d888e41028acc01502d1454632081689e6b1b2c79a4f659eca44fa8a3ce511bde06a46cc503584460b2a730ccf11b3a06cc73040fb818a03ea6eac4230945345e68b8dd50342332a68bc19d0332345a1f3c3e7206945162f088e8a28300ac01483b28c4b1d4c21a8625227f148424585b4a27b1f644584625a3561892899c4230d6144be13a83b2a25b19ac3254381880a0e02894c447218944562118446a21f102c83850fd8cd64074318863308421b44223446388c60062879cf650b6943be68784d11d8943ae13b8310a1cb14842da453f815a0c42214c4290a7d43761758fa705e5231e463824e9d133a2433f8f08a1b71e3429088d6a1a3027c18850c58c6a3a241164f8b8df23e2a858c28d08160f6a83dc6cd0e3940ce1429032a0e30a3467a506f817a043282ac3190286149c4419054a0d31bb418386cd0e320b14328905b841e1aec3a68622a073088c106501f8f1e484a80dc2790d01102685886a50811405e14186cd0d613e8e2458fa29f531b547d4480d862e0f7c8cf400b801620340a4501382324a3a7f4c6150e893f9e30a90d09fc71e5c83d48bd8c2222f2473c61111cd012635580489fab47d43a24fc188e24a0a7d9c11f24893e5e090918089ab178426a4f5b8ed641a27a8c78b20e12ff63cb8bfc89a71adc26944ab891612aa3f2c4790fc90bc60d282f08aa702ec2a9439388ea0e4a7a6c03724e53d2613c91729e671dac86248a98bc622a2429c5e310a53c1e3a98fe8929f0c644a746678242199a758c12124b53abe23e926c9d5b184c8554ea3823a497274ac253245139e636691f09c8b021c8874d5584f245d2647c25922f5303612e918c91bb09e48ac48818bc623722d2c0a51101039607285a497ef09cc8a04bf184da4b5a5d5c25321b92ea634b9234974b074c92448d58dc623525d1c08722292e2613790da960702348774a55813243aa51cc12f21c928d62f5906e91a31d844684a31822e405a282c6990a09281e37c808105e5253e13e83ff07790126320804902d1102620491b08a8f0c842a3493582463cca498c307213107e60fd81f9005d249e1fb8f1e87e70fcc3cf489da5721922442c2751f9d220613782b306212156137822c86d7235c41e836a8fcb024c253843f22da015a3edcf09045d0b9614782e518291f5605084e103a63d02394c6eb0e361a6c27a46938df213ca336c6a50d5e13e2333c33901bd19660c992408c8f1a5435282c48c8720c440a463f84ee) (ReplayFast.packedGroup 6 0x41841f2821917e623c281cc3e901d64112812c28d2079176629385d918313ebe3f792269f53176439040d381a6285a769c3f101d6410476990890886446a7d2c0b32255231624588c494f33dac8e5864a861b0c3453c4f938f1a4a3a7c6c7971f193e4623e92129eef1e548ba4f358f2a3cd27a6c08b1e9922ae3ca88aa9e671d4c8454f158d9649f2582c75316093c3e35f90a689ef0e3427b4ed38da60fc4075904104560b2c844844300b6151a5ecc6cb0e31236608f912a8d071a543d64045808a37520f9c52103e61e6c341868511b2229477f49938a1613ba4b2c6c31da5253e3d68f3b0f6122ce0408f128897121c225468d87fa1a32451c0b32239221e075906c8b6f212c7ba85b691031b3437691e68c87190c0f6484d8dd641fa41bd039249916de85285b68f831e3c13e86b911891de67bb87a88e93084c2ef8f0e8d1f22042d9433d8df20cf21b5c36b130d16367ac85848b170a0c376830705d50fce7da890310a21f2c29385db0f521a242db436b87e22592069c7b501a6285219fc6ed05d90cf604082ec81a7034c154c5d113f90a9e37588a284271b942ef87a884230aa415a86b081ab0a9c4d480d381a603541f7836b01a6084c207891b01aa3c7c506821114120cf44f99263067d0cf61088a0901aa3c7c506836b01a6084c207891b0e96178419e89e91e0e45143b89024867f280c2c585dd1e0e216219ec5d301a9084e06a80d307de03540698a170f72284436490671302084450485210f161d2c78f8a0d0c1e3c5445888870e922162108c3f301a9083e1f6895e82cb264c94240d581a60dac88f840d142d034e34783dd02ca272c18c875f06d60fec3a5854107ee0fd44af898107222034427884d10a221dc41b88b30f960cfc19e80d301aa083c10982190422283436786310c6a172c2e98651085a28244f48779088e44fc24586c50b1a106c0a284ad09521f048bb468f82ca3c7c506860f129e272c18c878f0ebe1d2c2e989e90d1e282429088d90fb2229445888e91f22175c8148a0e8d1f172c0b2c9cb0ebe0dac1fd874b1f26246c5ec8f9302ca0f741b582a71e76246c4a789cb06321d7c1fd874b257a280c28f868f111e3ccc2eb87ac9f27253c20b836a82cb272c3af836b07f61d2c48d816517b32824290868c82cb0a9c48d8a15129e1e4c4e5875f0e961db42a092bd0b42280c28f8bd912be05943dd8a1082cb0a0c7c98a0d0c261b1c93a917502c92f6618c878f07c641745ec884c9f270c643c7860f11b21f6442688b120ba41a44af494f9396285c7c28f9307ba0c643c7874b07ee0fd44af8981129e0e443dc884d142220dc364833d0b96083c10c8a09141a148431890a122313e4e7c28a171e3e283430783190f1e1d7c3a585d313d21af421a85cb1412148424588d90fb221d445887b909522c1450884fb0ca21b2437687169f0b447c50b48ab8c2a46323a4c74b0e911a3618c878d028622ac8b9868c818f031c0894f5b9cf20ef2769c3e320ba39e67d7879a97e720dc19e4a7d88421a4a3acc45f08550ed63ac83b5150129e613886471cf1294e290851f14a507ce47888eb11b2228483c41f183e2006c0f948a38a163e4a3adc84b0f9242741de47598eda1eec53c468da3fe0f121b5cf5b06d60fce2d5883a86d71a3450b8a090a421e341b58f5b054e26a43af874b07de174c1f98fa91e3e27a44af8a0d09161b14307843511461f643e5887911621ee495b84a9160a28444f984fb0ca23e12346c36b1eb60fbc82743f387de0c4c7d2436ba2c61d6c50b87590eb6285c5f985db1406177c4f985d71eb6272c3468521054e26a418c878f0ebe1d2c364836b141e471485489e90ca219a4506860f227a2c121b5c3ff06321e3c53e884d06d626041f9879f12be0f744a7436b8f1e0c6453e884d0c221d7c1c8880d06d6257c11b8283140d2fce7ad89cb0eb61a3415389a9142e0ffc18c875f0e961db42a087b914221b245f985a11406162c96d8981075a0e447694bf38a421e3c92e89f30bf62fcc86d88d911fa22943d488e90dc227a48e28a0ea4bb1b943d488fd1eea4ada7c8c74b1f211a3648d874b054e26a43af89cb0eb6285c34691639412172c7ad468d8bc61a325f7d163140522562eb91648eb7272c5f7889524da0a9c4d483190a423ef4507875b111e459415389a90ebe17f42ff8a0324ba27ca936c2a713521d7c3a5891b0d1a2256504928b0f1e1db42a085a1112a280a346c3fd06321e3c2908143115616dc348868d1106234a7adca1524da1ed450b4bef8bae1ec244ac2a713522254962891a912b0c642c5851f0ebe1d2c1fe8f5b17de2252936ca150f7633d63f38a1091570ff418c814311550fae1f58cf50d3a419a8d7c6bf0fad45b693189f296c730c41c3482990522d8a817c7b9142d20e694489f286830864853883906812276200880c854f4b64153926d139521662e989e89077172c50442a7854e172c96c482b9f161abc17747598f7228423a4c435235e2c12153d2d70f72282429092d70eb24b643a5854114221b242e989e909161d241ee83f707ea257c4c0827d0d8a0a9c18b8a0d072a227450743958f160e523a4ca0925b2174c4f492d7105620ec50185db0e9120ee4c0831725b2174c4f4848b0a424b5c3ac878b0e9620ec506860f0d7a10d442c88d90a0e21dc452908b160a)) (q (ReplayFast.packedGroup 6 0x26fe5c281ff1f911f1632b89cd04ae0d6c1b1835f163a2f9405e906526ce063c0eb81cd16ca2b545a0812526ea41649204657939a0e3411b86130c2a4d749b68b1d22160d8c3e28c0f0efe26fc32b89c08f8b0e344e6936d163a0d8c9ae80230d3e1a9c3098615261e3be43c08715026e30043e28473065e2fec9b4924923ea3fd29b6c12b26e6303c987863f26f61e024e6c38d0c2618549b7936d06c62c744e69373181e4c3c77c87810e2a4dee97c8c0126f311cc5fd49cd871a4dbc9b6835f17ca27345b2937515f62e1419c812104ae3e744229377a6ba0e729bac08926c94dce98f847726e34be45fd49cd871a4dbc9b68afb170a0ce4090825726ce02c49ae89cca6df1d049758353220d4db657d812104ae2e140ff83390476208442083968f8b095c8838b8503fe08ec41088410f8a2d940be936d15f604841cb536da20e1f149b5c17f16c91f166008097024a2e140ff82570476208442087c5171e4dac1cd417d865e441c5c2833902f94d769ae936b8eda4c3a9b4c25707330e644208821047607fc5c2826f005d4d9e1ad836306be2c745f2812d0382042a0bec33515f605f45e9536585ae2b529b1c1bf11214d860c08bd2a6bf060c551535d8ee6303a9adc6130c2a19e498786fb05fe2eb29acc34d23d62bec1979357823e035a9aad2e926a70a54028535198122fea9a7c25706c608ea9a6c14f1edd4d2e60593498f6622629a3c1250c87025432182fa86032584329865706014d16044809515954d0e136867ca5c34b843bf5337a66e06440c98abca6832c5405e8af2a67f1dfc3c0813723254cf634f86970e3a02ac8c9533b8c26185477c877ea673185430c8269049d058e3a08162a66f2c3c0d28ac0a66b15642d153338c32185c02080bf00314cc618c932f84fa3d6a996c41903ae033a875d2f121d54cae30a8619265309b4127406da37a01b2993c03323694c968de924096272c4c5988639163d4c8e9918c12a6434c845b44c3388ee11d461951f38c26185c8f95323985a18e45cd532196a218e45bc531f88fa120c603531d8c2a18648e7531b88d22fea5c3cbfb0c3e2e1a98ccaa3155e1514546416382c642c298bcb2b075914fe13a853ea62b06143cf417b82f62de20b1c15f02c63dba989c54515f144663a99118a5e74bcc5da52ff8d521d0497f52158c26185490a5311838a3c8a3fac2790c2618547ef87f525f54b7e78792df10194c3e13b867ca61b1a5c0c5879ea5d3184c30c92e8a6172e2c54b84a717094c267fb9092856f0adc0ba90c107f14c1e54f8bd3094e2f5a88cc6bb22314c165498b55053a2d32981cb0717960ce45c64b0d961a2afc0cc8b32a6032cdc59d829d15214bfe24483d8a5cf04b497352fd885a157297dc69f0d2e1c722d9c48f0b653f4e309861904de3f4c11752f98c2a185c2bd846aa5ef2dec30f8b96a40f12241ed487f87ca21fa1c2c741070a0b4c885417ba40e2d320b5c17b02d62f723b3c6970f3d18f63b3863ca5eb02547cd52f395e615145d652f18c261854977c02b0cf53d8e1cc8f631755492630a9248a5db1d0416b82d507054bae309861905624ba6137822e8e0f2de43838b54a5cf07040fe4faf96ca2a8c5a0808f023e3eba972c78325c72f24509523b818a48ea970c6130c2a09b433d52d98c261854015850f0cf54b5e88f8a128d4b1a74352871894ff023c08f81ec876b0ed453f52c581aa27f24f2c48b091e279295bc0d514254a3e50887b714294a2e29690d6a4fb1b4c3358630a4db16643be48b388d622ca92ec66f0c9127464e789d30f762742192c3250e89492630b8468a3af00cc8eb5065817a41928bdd17b0e4d197e111865e87e71d8c1f9524383263472345c5db0a4e0fcc2db83c511fa1a2c3d4487390e622ac6fb84a125a1484e18b87511eb547fe3b185e90f51479e3ca86a70942490a2e2c795249217128e2c5ef1e7d409e3b087a8a03f170c3d64733a3021d12398c521204d16ce2f085b28e571cd480f47238e621c8c395873311c119f630a86130cf946be47985071e1d4636307878f04fa46ba8bbc273045d45d6194829107b545ce24990a08e5b228447c85b30b621a2439687a8a14f1e548c64993880217ac3d4465f844e30c4853864a8c4312444c944338866197c31049318d9a24c28b1c18b098d142638b85090e3108e60dc823890e70ebc43951518dd613ba7cdc12503ee3e6c1cb51458bc244fa14cc6910531112e21a844aa27f3db4568511d8d9a191c38e510f87d2443a7b1c81d1089220e3c5831911063d8a3a4c7650e91446e2e4860289ab1d9c26a5119960a2a943cd454d8a421532853c2730d01429638886b0a1431b2c7c6509d8af21682256c6730e3d0a6614c84aca1171ba483f4f3391d246ac799508982fe157283fc6c70ce642545b387171f761dfa7f0c6cd1fc1179e2f39150a0f3430c0f4410d801a04327c0c04102d13d9e24d88b2905717dc78c42498bfe23ea0f3c1090bf61be404084111e1a079c4158f67049209147c090df0b06011c3a182ef11720e127c0c13b005d3d9e20885fb1ece3e04503845f051e4602415c0810df202ac054882a933714b42cc858293332664854899aa0db00cc0365069811e3e7a833d18b021541762ba8744a09f0fb41eb503d814a0c421ebc28d02a20f5a7e1c6cb21621d047e18f8c97e7) (ReplayFast.packedGroup 6 0x1cc5d68275242a4c5c98682b680e72d9408f8b41012a1f4c3f580730cb22b52039cb65023e02545a0805501a21cfc3a086190c2e00e400c80cf059a302c0cb8f9e80ab01cc5cb82df00aa2eb412a816b16ca047c600870908a2402a0b5c055175a013416f8ff726be0bf47a5816a85fb184c30c8295053a440c5c24055809a20640398b9705be3fdc17e8ad500aa2a8c019882f16ca014414a92e907ce2e12417c2fd15aa01545518033009a01cc5cb82df08a23fdc08f9355170a094c3e9881303de067c5f28807831e27340c98b1d01f62d0202ac2fd15aa01cc5cb82df08a2184c30c8b89170a094c4038175168200dc0c08b65023e064c02a48078c32184c5c48b85009a30745e9833b02ee060c5a08b650ccb02d49ab42fd809a0b7c60e8807170a19945b2811f05fa00e47b780b103162f4c411c33b01ad0bf60398b97009a206416f8807170a094c228866516ca047c3e9881315460bf45e98823052a05e47d74823970a094c04f827505ae0c445f289bf0fce285c2018f4e900f09d40268ff70c2618648f5822f17120cbc14a8aa300023d2c08b8b4124762c72332c04d103201cc5cb8b8503062a8c1f3c18517a60bf61508e9485bf300404980971546060c5b2407388a230040398099011a2eb416a8ad480e701cc98e837b163a045c3e98f9d105e20143e28f25175901ce98e837717ca0dec58e82df100e201441987ed05fa2eb416a8ad5036201cc26484cd24922fea17ec26b263a184c30a861904b6098c5c28c0f247208bc33c82950df60bf2026c801009a0b7e98e837b06ee0d6c58e8be52462066c0d38b6502d705c45a0404d972e0f9c58e8117009a20043f487cf010a0b7c068816b1546208c3328c0090471d0430986190132025c5d68b6504ea2e240c081391e4d19960b58aa3172e0f9c58e8117009a20043f487cf0166034439f87410e7218543328c07240230245fd91531d460da45f289cd175a02540458b6515aa00e40b6921e8ccb2e5c1f38b1d022e013440087e90f9e230c3a087390c2a04f42378c0f1046157c6048bfb0c72169c3b68665105b1bec8f74823827a02cc08b8a3101ee063c1b48be5139a3f545d647e9963a185430b845108a611bc607847717f611a423584db09ba157c6058ad5036628c2237c2790ef619f2229c7410e7218542378c0682d72e5c1f38b1d022e01343a087390c2a114c0b5813d0272301c5b2808f0f9e1144237c47524024d42229c7e9010a1f3c22880a101562b545b2819920d91146309861508de30020b5cb9707ce2c7408b804d01661a7c354816b175a0bac4118ad501221f3c40087410e72185441680f50abe3edc6048c0b17f60774239845308a230042708924905b02444168ba5181606a40ce8b4116ca05bc8888bd2904702443f4906d03662e94605416b87ce2c743f4816b15aa021c420906c82d705ac1ccc2d717c905ae5cb83e7163a045c026882310020da411d923103fe069c0da8b851682302c1cc87d502d61f3a1f3c7e907ce2eb47e4827515153f2630a8617013e02b40528ad518022a8c5d184c9099a4c6a1f3c3e717ca04bc5cb869f0d52185430b82f504aa0bb40eb8ff51f9201ec04e80a108d22d946008bfb023e483a7e4c12f07ce2f94354869f05ea0bb40eb8ff5172e095482c8b65023e3f243e75059825e0f9c5f286a90d3e0bd417681d703f93fd60428fd5812a07f45b24fc9a6e63ee68748c0e88df11fc5c7846f180d3c9604c870905fd0f9e1f3869f0d520fec1754657837e07f21f3c3fb0d3e0f9c3d78a1687cf1e946058275025e0b7c5cb88c307560ecc32b8c0107ce3c94603812308fe01343e74f2598021db48fa877b17f6303c5c7863904b21c0c3324657825e3ee21f3c7410c26186404b809316ca2a8c5c48f2485bf2e5c34f8fc906f22f949a5835b10461cfc3a087390c2618541f380210246301c7ea8bfb05be303c237c77b24150f9e1bc8be506b6208c3098619009a3fd460793730cae08ec0ff8b8523d609c4117834b07ce2f4c2378ad50116021c82c446f8c2a185c91d8b410772277431c8bfb09d215fc2374ff59fea43a609784cea0b32a8c5c48bac809b184c30c801d04a6095412c8b85175a303c9758b89009a2a8a7fac12f0c2618547fa825304aa09645c28bad181e3f4c7ef4ff5810a0d6c41186130c2a1f3c9b98c0f241648e41ae8b849f930d6c5cb882310021d0439c8615163a0e2c08b80b3246203dc2af89cd175a09547db8c0b1f922e940428c090f9e2fec22990e8974b063c5d281fd15aa06645b24fc9822e02cc07b855f0e821ce430a813d1812301c8a98bfa974b063c0fe8b65012a06443e78b410faa30045d293789f6f157c30a86170ad211ac5fd49cda6ca21060c7819921fe2d923e2c2750c2a186412782d306f60b541ad8be5163a2b540d892308caf09643e7404d81a2195c13a8811009a07dc5b2813901521f147d08ba923260c423e2c7410c2618541d083570cf20c1c974465784ea20443a081f716ca04e4054929b1e4d0e6630c861304e208bc34f861502fa303c90a8fdf23f24a6a0becfb7243905ae0498c008267095c4e687c526ba05ac32b8b65015204cc0be83988caf27343e2816b26ba195c12b86130c320e6c4208845104208ec0ff8f9d170a023c5c48aa282d70454092811b16ca2c7405e936302d5))) (q (q (ReplayFast.packedGroup 6 0x40b98afa800301340008bc501a2098412e8bad26de2e12026c04d00022f140908055163a02cc05c8aa30266035c16f8072826700045e286130c320cbc19c8337170a2f4c15e82328173015458e80b3009a30040008bc5024203443098619012601cc06b832f06722e149b791fd04662eb46078b8f026501ce0598c0100022f1409086150c2e1fcc3fc889b1f3a2e3c2398bfb08d6157c07b835b06c64cac5cb4055809a30040008bc50242015403987f901721f3c40c816b170a0ce475880d7168202c4003821b23c22a8c150817917a505ae0268c01017201540008bc5024201cc3fc80d10e8205ac197835301ae02d40bc8b4082d70004068936f175a2f1409086130c3247f41198c0f02670a5490b40b980022f1404c808d175a2b5409980b880e7013416f807281730b545cb4073809a300402a8001178a04847ce405588fe11cc9b88c06809b00045e2812101a21d0402a804d168202d4039832f06aa035c9b787f30ff21fec5d68fff1062211c05c8ad501163e741ce876d1e9a2c749ad9373181d02e6050804d168202d40008bc5024201cc19780d70ff6211c068874106aa015430a8f9706b63c845cb922b06c62f9458e80b925ce2d9205cc04d168202d40008bc500e60cbc068874106aa048406b8c1d10224dbc8108bac80e701345a080b500022f1402a81210c2e01cc06b87f9183a20c440880b916ca05ac5d680951f2e07b41ad818f032e06440c98c0b163a2b5427091310142020c5fd800d05fe042c8048f9d0df6477c619416b800201345a080b5178a048403980d70ff6211c02a9376817301345a080b500022f14090807301ae1fcc405869f0d4e185430b80ab017204cc5cb9339070a04b497681fd15aa063c0e1810924e600dc0a48c0b1166405205cc0b9170a01345a080b500022f14090807301ae1fe43f08bad02d62a8c14e80b682d72eb405c8b85009a2d0405a8001178a048403980d70ff6211c3fc881d00aa05f40b5829b26c105ae0008bc50242184c30a894712922eac0b58b97181e3ce41ad932a82fb02e4354869703020b120b5c001178a048432a839c817301345a080b500022f14090807301ae1fec423805523fa303c3b9839c816f00d4048805080e701345a08001178a015409080d10e7e1d0439c86130c2a186430b8339066e2e145e9936f23fa08cc15e8bad181e0a5455180911e961f7c3e9915726e62fec9048c04809b01340b88b64809b00045e2812101a2013404a808f01122eb45518ad526de05d43ea923b16fe302c58e8fb7033a228a02ac6130c2a09441328261181e2eb438a867a809b00045e2812103ee00045e2812101a22a1c30686130c2a204c40a88c9106200ec5c2936f175a0984026832f073a1db43b98f3d181d01360008bc501a24dbc5d682610c261864119829505f500ee40988c91022206460e812104ba0ce433380d7073a0e5c00380b9016e1d7c3a587d3043608743ec86bf116210ca000c03b175a05ac5b28095023e01cc02a84fb009a3fdc35486130d2e05dc0bc817d15460b2417e896100ae01440008755091a0ade35e91a882fb2eb413180950d52184c34b861502ee05e455182c905fa0c044b1416b82e201ca01dc073009a3074309861902d62a8c01d8b8902ea2e145e9833b02da0f9a0b5c073009a3fdc1cc82b715aa00cc028829525d22e141508bd302fa0e640268ff7056e2b540198051052a01549748b85242a303c12f816b183a1a7c354811f01ae02cc58e93730fa63e743f5880520da1f1440382f2856f05ac039804d183a010415b83e796ca047c06b80b11edd0e66039808f010e2d9456a82b7827206e4448416b80e60cbc8f58b8506762f4c0b5808f02fb05bc5b2416b80aa01cc0268ff70d3e05ac028803315aa1f5460587ad142e1e941cc416b865e47ac5c28055242a303c12f8295043214fc37d816b022a04f4603931f0ee2438a0b5c32f23d62e1419d8bd300aa09d414a92150a7e1bec10c8c0f04be01cc7d0876d02de2d9408f816a80e701540268ff7168201cc55183e7175a0adc90a817d181d0ade15b8b65009a3fdc5a0807315460f9c5d68139016a015460e869f0d4e035c06e801b0246045c2a092a9180e2c7493c84a5251a4be427c8081112105f60268ff7168201cc55183e7175a09d415b8b6502720154354832f02fa0eac00d811725522c74252928d06f60de4503889087cf024417e8f4a82fb0adc5b2832f23d62e140be805502722d040398aa3009a3fdc13a8fa107561db41f3808715aa04e416a922d11210f9e12f8f4b052a086429f86fb21c505f602a82b716ca04e45a08073154601347fb801f1e960bf45d68275242a05f460742b7968201cc55180b5009a30747fb8613023e489c9ac80d7170a0864506416b82fa438a039cb41016a01540268c1d02d62d9408f80d7065e47ac5c282b700e6096c12f8bad242a303a15bc0550c2a185c00f82b708de303c9b98477163a1fa45fd880508d21fb426484dd24e22b5215bc0a7263e3ee4229416b82d62eb415b9361016a013460e80d7065e0cec8f58b84856f04e402a80a7009a206408b8b1d10ce12ec5cb8271170a06045e9829b1d2905ae02a80b5009a307413a816b01ae045c25d8b1c82d718643098b89170a0cec9b0407380aa2d0405a804d183a2d9408f80d7065e47ac5c2833b17a6) (ReplayFast.packedGroup 6 0x224061823f15be090456c80010b2a0bfc57386190c262e24562861f0c2a2b2431c83910efa2a0a1c8c2ff0ee22b9a134cadf15ce184c30a8783159e1ddc541423f8112030c1208ad90002165417f8ae70c32184c5c48ac50c3e021430a823f157a1f0c5648639110a0e145678363137908fe09580010112030c1208ad9083a165417f8ae70c32184c5c48ac50c3e007c0428615026222140178acf04d22b2431c8a43047e218c7c8843b094a150428b92791e3221bc5718a170bca116a11fc1ff003e0074413881f115a08fc92683910cc504ae00080890186090456c841d0b2a0bfc57386190c262e24562861f003e021434f86a7099213e4417812b24f204c42a0802f087609a442d8ac910923aba095c0c30c3216543098b8901122b14120882f09922b6400082ff15ce187c00f8085085a1cfc3a08adf10322b2413482fd005e2b3c09584f715712066000841d0c3e3abc434881910ba493421d832f0a8215140768ab8905f13240448ad901122af4000841d0b2a0bfc573861f003e02143098615105e2b7c900856508ae297c434863910ba2b2421d933904d215141c2802f026a2ae2417c089157a00042ca801d010a1f0c5648eaf0c7221bc413888522462b3a3e1d339110a0e12166c01b003e20ba120c0010b2a0bfc04480c315ce18643098b89158a187c042816b2492136c12080890b2a030c00082ff15ce18643098b89158a187c216873f25f20b340c3855c859b2b7c00082cd0a8a061c55c42cd8c26292a120cae303d61cfc3098abd0b0606744428385159e4ce45648363122a07840a691e0843b137492440c382ee030a0a2c76506321a2a061c0391ede165430c8613171205147d382d7043a0b340619165171a22645c1421d8e7e1d0441940c38002030c30f8039028a16547d38f6f05aa1cfc3a086130c2a05f416681050b8a45940b58a17043a2c1c578824115f9087601c8fa722ca285c3a0873f0b8a000430f818f1ede02c416a86130c2a087419d818b17be2e4c5ea8241946618e4535421d8036007430980d70fe61fe4405881d249a087459c8ba1000628cc0a440c38b2a00e40a282d71f4e030c17f8b3117f20b348b288991869051606180391ede02c42ca82ff0c32184c5c4869f0992138426e814504820b5c3d9889917f1090630c85950c262e2417f80391ede02c406184c909c213740a287c3032e09023e1c2d500022ce459b8b431d5e07fc4378827191d090630c85950c262e2426484e109ba1d0416a801d000210b434f86a90c2a0b5c3d983db0102285c3e192f70c3e2e1c7578b830c7221bc4ee882707fe09023e1c613126d05163a0873f0b8a165416a80010d52184c30a8ba1171a2d245968c1b186a07fc461841d0c3e18e4757893f14d621a40eb87c307b605144f148c3832a0b5c5fa40c38186063c0c8819d221a13845a4482f905e03d2422c41d08ad030e2ca80391ede1cfc3a080ef019e0b5c42080b10b2a0b5400d8085240a03cc2af816b01860da41b18bc304ea04d47e840c381622e545cc83611d462e445cf82750185210644d880f03e120be402886b08ad165604a80970e7e1d049a28595176200e47b7882f01de05dc419c187019d20be01c8f6f26822c5403982cd16762ee40cb882f007e307440881f0905f2c5403987410e7e0b342e28541097e453491f85d4904b023c01f90c32551208e05a81931f65201e2398f9c8fd311dc7ce47d985ae2fa23e2c0e30f9d1dd605a912a8e97132403846678a224bc232ac69f0d52185430c826b049e219c1bb80ad1fad0d063aa83408b2b02540478a9a8b1f049c08c8b288ac3064c992453f812e48da25dc0d5131d12365b08b4d05aa2d440ff80b115d61cfc3a08b0f019e0da40ba917916ba1fcc41144758e0647b2237c29d236906fe39f81fd038e06fc2c34453a5ae285a228c117114510ce05983631f2d0f9e264900e87332a9c2688ab2872f07243d7437b829a4d3219ac1171f490c0605581ab034a2a849738a8e85ff184c30a87151df10bf61bd931c80030af400042df87c61e6a15ec6130c2e11242e7836484371dd450940bf8d3e184c34b86150cf24c3c38e40bd985e02f42b08563163d02f660b8569165101ce06291e0809b4484028400180022bec02680bd0abe086c60380bf0afe2fec23a8173031205fc0c38b4117a62d94551812700e6489c3ef900300a9086e05e804d0af202fa099c29b066a251205ec00115f602f483780bf963a000457d817302fe2d045b2821b026502f6026800115f61a9c35480bf025602f492f81d91ede061c02540bf963a02fc15e8b40817f000457d80bf26990af60008afb02fe063c5b28133823204ca10dc00115f606440cc8b4126662b520bec0bd1edd02e608d8363269e0e6c4128844809b302c0008afb009a301c0b9818902fe061c5a08bd316ca2a8c0cb8127017105ae30a861708d501360268c0b00022bec9b5800115f615640c38aa3026e168c2af8173168216a43a08197011e154c58e80bd01da2f740c48fd117a60e9c5e28351024a09bc908829f175901360008afb26d63004605800115f6025c0268b41032e05ac0928bc5069a2e140c4818703e22f4c551881105423fdc7a5416b981601345a081970267000457d8189030e2f4c55180b9a42201ce14a82a1053e2e149748bac80ab163c06a8594809b)) (q (ReplayFast.packedGroup 6 0x60c01c801b00022dc45758ac116661514059808d266e03645b687f3240205ac44d8ea316d1015630c861317121cfc000842d0aba00e43a0816d02ea2dc45758b4d15822d741ab8545067602344c88b6d05fe05ea027c619000e184c5c480390036007439f874100e6033c0b682d70919007e01c801f16aa2dc4575808b013202cc5608b6d043a2da42b28054803f001c39f874102da033c039801f00ea2b7c2b2804e80eb157c0458bb502d615945d7404f95962b6403a9222803f007c027808b157202cc02a8ade80e7186430b907280ab007c00085451269013e000842d176a2bcc97980b31269001e01c801b000210b439f86a90d2e01cc04880c3025648040b58007175e2d5458a8bb50aca42240bf818515e64bcc16480b322be013c4b540078256030c0398087007202140dc800706b64ce40f58b0f15822d441b482d716c1001e0dc812b018648040b58073010e00e400d801f010a001c16a8ac1157a2b7c56c85651e46063c07c8809113e0152003c1b902560bfc061920102d600e400d801f003a021400081bf03d62dc45a8932116d210742b2845b11c621bc003925683d70bfc3a0869702723c8c3be912f1f420e2c96d841508a506fe0dc812b05fe030c900816b00e6021c01c80850e8218545878abd16264c44791838b038e02f44da41b98256030c0bec2ff25c904ae06180730122021c0498039010a2db456d8bb102562f1c6118781043504ae16a8b9b18462c8c39f874102724c440fe8be90716071c1b48c270b06158c4d240c380e6024c01c80850d4e030c5b6813b025605f48fa8f8b03f905f60958073010e024c0618adb00722db409d809117621a7c35384ef038e2242095c0c300e6024c0488bb1010e2b6c01c8b6d010a0b545cd813b1646000430986150c2e11a4442802f178e0e14137827706c62e2c61693230c3e26f2061c0730122021c04280c302562b2c10e81b9251a04ec39f81fd0b9e071c0be41b9800204ac0398091010e2b2c10e8baf083a2c54061813b003e1cfc26484e10b0e2ee42d185690a82115c4348c1d03d21564579412b818604ec0398087010a000430982ff0256087455e8ae703720e14567933915920d8c017826f158a187c4db41b9810a2212095c88502560bfc1c2933903722b9c56c8639159104ae17f87c3110a04ac0dcc2ff02761dfc0df903a82fb161c2d1412b870a00043098615157a2b9c5648acf06c626f430f8feb04de2b12061c0730122021c01c808515822d5410e82ff05aa2d44990888516f22c3c30a8b59070a1dfc1b18773138101ce0618aa700722a4c095807323ea071c544808d155601d6900816a80e704ac0c780c3154e2a3c01c8a930c2a185c0b5855f00e62a342348a31099220143f681b9151205f40dd8a91006e01d20becab30d3e05f20dccab300722a4c34f81c502fb4d24550412b80722a4c0bf80c3154e05ac000842d01862a9c0958ab323ea4c645468a8f0abe02cc01c8a93003607a43f9889b01ea05f40b88a9082fb069c0d28aa115120874555809905ae2a6a095c0c3154e00e454980850e7e175c0b5922f0b05030e54780010e7e113c20e8073151a02cc06185d70ad2161c095817d03722a240d984d1059906e62b48001083a00e4549801b003e02147a084c9059a115c0da88711542202417180f715320d8c7918a9c82fb04ac2b48a91035224b2095c5690bae000420e844f00722a4c34f873f0e82063c1668399151207140dc87b30b8a0f9c50b40c380e600e45498ab301862a240e3812b1556026454d82d5153205f45468a8f000210b439f8741027204ec9b78a9d070a4c642ae8a9706aa0ce44bb417d80722a4c04281fc82572acc01c8a9301862a240e380730036021428184a5245e2a3c54680b3000210b498c915e818701cc54780c300722a4c0468aab01162a6c546801b02e206145488a9f0602228c197833b220e2a5a061c08d1556022c54d82ff156e00e45498a8d0166000420e801b003e157c2b28567155e04ec2d1854102e22a44180803703d2457c3f987f9101621840a4843b0c3a12aa039c03902fe2a4a01cc01f0002023c04485950072486454482ff05aa2adc54c821d154e107431c8073151e04ac54880bb0322030c0be845b22e248120bec21d154e157c2b28aaf026e4cd2061c039011e01cc547801f24320224544859505aa2a6417f8ab7043a2a9c31c812b15220644000841d010a1d0430a8a8d01861594557888526de2a741aa8385152e0ce41b189788257000410e8aa7083a4ccc3ea8a8d156606742b480c3912e28c2039c08f00720224544923b0072023c2ca808915120b5454c921905fe2adc10e8aa70c721aa43a08615152201cc54f83d913ba0ee416b8aa080e700e4047859501122a2416a8a9924320bfc55b821d154e18e400086130c2a4bac54b861f143100e62ca80970c2618645c480730a7e062c5c5803917ae05dc5a280c302fa0b5c5808be9067606547aa40c3812e01cc5918b450322210404b80730b2a14fc01c8f6f01620b545cd801b01e60da43ec40738c3216543098b890112000417f80c315ce2b1430f824115b204ac11f8adf07224ce4169835b15a607ac03982fd157e1e0c5678269032a1ddc522894108aa042453041eb95a62b7c56c81eb00021cfc3098abd0b0a15941c9819b157224bc8f181de8723) (q (ReplayFast.packedGroup 6 0x31440488d5a94bb024c04c8c4c949b38cc6768d951bd60d8c1784933926624f452e85dd14d129262cf90f890a71d844294a47801a0cb2522c6f1140d2866136802e939b27348948447143128b618c83c4920b24145224933945a4aec4994a2d8bc64b1a180cca506020a6c1508c9886030c046444929949a28b45238a4909aa24a2530c2a114bf187c4b84a4b94961c243828e2e949738443818e14948b3a1414e8ca094870a746514915922a340414e8c4094671c147634a19840a18d241ac6bf1069281e3358a7893c7405480849df8aae11324e6c015002e0cb245fcd91033233a2016c02d0b451f5630f847d21c502e60ff80b88b070b845b986b08903160c3ea84808faf0c7c11747a987421dfa31ec49f23cd141e01483aa87a731640cc8c3c87271e3487943918fce3ef433d877e86cf09cc13c83548667143c185807b103e1c72126ca170a5a280c2e38a090b9e27a42ed824d0b8e14742aa854f0ba229b41b389d914261d0c3db877d13021d443b186510d820e4c78d83dd07ca0f8445388a50f96141c4808333141a18bc33589df12e629d414383d307f6251a199c33307210d9e4ec854f1426427c31e89d9142609342e385d114da153c2aa851d0b9e1df4504928f13d226a4328866f0bb618bc5078f1b141a229c45287cb0e9a22fc8b7890111a20d9c4a3463d8a5a280a126c9d90b8e1744536854f0a5a1d0c28e85cf1426296c5338a29139a122c12688a70f9622fc3b1877d0c7a25d436287d714ee19bc3358a7b14e21b743d4463da51e1944480866f14ee1b844a3863d07f608dc2c549d98ba2447a3d4c9010f5246341fd89d88faf240430886e1128e1f5c1fd827d13b342dc4f049cd8bb6299a126ca671e0a28a2081c24d020527062cc8a12937f0a7491349bd810e3d2a4dac0911f3926760d5804c9333184c3a249938fb2408c783499186360d424c7c1c9112125e604391bd064d25de0f190f703c1040e378864f08c2020420882f3051e0a2c8c08019020642e21c6c7650b322d1c296926d071a19441b680ef117925ae335877e89d7137427549618cde2b0c7ee91c0877f1cd41df456b88aa19bc227877d0b1215aa4a4c4c9129225824b1c3ef0ba925864ce8f8713b125263378ac71331251e3709026928b00f403347c78f8e0d72462c78d118925061b19254927f19cc38b49358ce6418a497c271075524b63a8839286830c5c1a040f3834e046c1b080f322963ce21bcc36321a904be09781c106f11fbe04882550fde02da495c13b0f01249612a82611d35245614f829b1875241614f829b1909009e238802691c74bfc25c48c98e9a2412079c11b01e507ce3c481f28e631e3439844158d86105205cc2570171230e1f092128d171d8c34548ad824a07da451c74f22890a663438298912f1d445f948838e9e44fa1a0c6bf068121c63cb902482bf09f40af447589f611d216fc6c305bd21be04e9310864b186419246e38dca264a26ac6e309a9218e2ee8f988c4b1af431240d7822e035a422c471108916c624e85b086bb094c1ae485b8bea3d9a32cc0890cb1210630b9172864f021c8364107864e041a41bc78f20a920ce0ff8836872b1d841ca46fd8f1a1bf2024c6a7009120be35b90bc8a2f09dc7f540d78166035a002c4a70fa61f7c02980050a2d201e04b88069053129c1cd48238d52481a3dcc7b91425207e34a869b09e5206612a8fb09013067c0cd8cd28fb323a48d58b048fab2b9428584910dd6185c30a846b09de13cc16b87e70b9218122c1c2a715ca09dc5888481013e00bc39f867d0b3a2cbc2c144ed8dda3c84337888120fe30c215fc2ad057e13b2027c1ff009d13b627684e70d61198e0448c1d1022198a3e1c57920a51dde95b8928819304bc064913920cd1dc618d908e8e6f0a7c05b44c596e6020c28c851500861bb426245ad88ee43221e2c5210eca1b741ff90db0e6e46b447e8fb50f5216b41e24759832203d2373c08910451586044856080770484047803b1e9d115e3f6886b00de001422b4663834207ba322c41b088d18ee296863a8bcb17942f5892a8737023c95440f984ae0d8c1cd914b01f1017e36b828900be0b1a31fc7430eb2006231cc12f20cd0de61bc906681f7073407d46319ea607da30ec32106ad16c6147807f009508c636a82c30592080c1184595805e221413b877e8ad302b431f88850efd159e379912d239643f22a2c6c70ce618c229fc74f1eda439228bc4a708f23fc227bc7bb1425123619c8e3488ab1b9c92e43e7886a0f9a20ac3ff07c64cc21f3d061154a3c021dcc66f0ef90e663b288828727176c39043918c1e401219dc3391bd50c0614f8e8084d31b047d14241835a06946d4423f99f606a4661421b9bea433c6cf41eb82f23c0a0dfd1dd0b6106e6361932e809b00cc043804d20d905ae3a98f2c82bf3c3c1ef882881870c5c3ab86c1018504ae18d90a681b310d478040c387c239e41df4027883a009c7e088710a8244ec22b407584da191433d405582be0cac858404f981a4494758401b8d7a471a003c039000e006c0c18b0e803f136c924401b800e061c0038177003e001c01c801b010a0004216873f0e82184c30c80cf00e6013c5758ac1016602340458b6d16aa2e2417f87c3169a05ec5a8818b16ba0cec06b91252499013e0c18006803f001c00f804f00aa) (ReplayFast.packedGroup 6 0x706130816d046e40e412c826707ea0f742a080eb0382048419780df0ff6211c1fd86fb0f6a0e743b6875f13a21eec1b7827d06d5099e2a080eb0382048419780df0ff220c413081bb1bae0b8c66a808b1f3a444c0c18c6283832c245858d31025a0704833425984c205b412c854102420cbc06f87fb108e1ed41ce904d01a509660758b0b1a6235b40968657197e06ec0c0816f18a634f44ce829d1a9e099c7908349237e07e408841bb825a46641ac810b04ce07ec017416d87060e1c74e854101d635940f487f31ffe0cbc17a825902da3b540dd86fb0e12071476e47b9830a42020e2c0ab03fa173c82341bb8376071470c8f4d1a2505b61b4816d21aa3b3c0d3816f1c310e1e2a08383070e07a43fd884702360bd412c832f13490e1e1c380eb1aa2445c1c14387870603bc18d838682db07a43f9882106d2435411d81a7000638640b68c9f053e024448243b58df61ee41da438381d62454698896d01d624546988b0b16120c6c47a8382938b1c246bd496d825a03ac5858b0905ea195c4dc8d6d038204444b6810a93730fec174491585ea26e46e7891507f60ba432bc12d013a195a4dcc2f504b20cbc2a0812101be1fec42389a5934a0e724d7c7bb142926963dd85d1142925b6190908e922b2f3c5e88ed51b9e04b40e0906711eb07043b8824091ab1f7c3fb80dc8f6b04848bf80de8f47169c2d4855f0a8228c486981e88f3304c42d340fd88f203f2132c6970d4e131a097c1c1025e1e5c3c9841884b3099412c826304aa3a7212cc2651d260964755426584ae09941308e98829709740a546d5897a411a166c41d05991a0e24588d48c6f1c146c945918e0a33aa266ccf11be606946ce445d9b1a37d40cc8ce2847f08fc0d58195034e330a11fc21b032606446664205846208140c8819719a503e607c8c4e846308c4102823e8463335c6c081b31bf503e60928c4501f2312a099cc771892315c63d8c75022e0d8c12b83391ec5023601a803319ad01c66928d951b3616446cb40699a8634fc01bc11b01f100262e98799137205c44b68683027600243c88891125600ac051809d0ba2061495a879f1e3e1a5434b869b0d3a1b543d6804b0ae23d142158547046208d448a8d05187a0a8467f4009830a23d43bf87b512da05c4341813b0f460a54099808d00d21e443cf8f1f1e621a5434b869b0d3a1eb43d78397131e24ac01580a325de17448c2804b0c6e4ad4618855f0ae23d1421582090032269423c8009099a117442b87eb174601c401b914f18d500268a780091cf60a8464949a5934a453c75e49a5811a11cc266845d10ae1fac5d18071006e31ba47ac7b512da05c409d80690f2206143cf86950d2e1a6c34e87ad0f5e0e5c49580a30ba2012c47a496d830a3c7c2e8844c8f6b060c03488cb0f691f666ff82a118d51e8e2e881850fb21e8c3cf42318ba206143ec8f1f046225b2495cf23125607f23ecc1330b9606143cf8f1f1e621a5436a89710f5a175c4b9870312d21f644b749a184aa09846da4133934a04ca482d07900a104ce09989af0f5904ce3cc817113be1a0c09d8791030a1e7c79886950d2e1a6c34e86d50f5e0e5c92c898f03fa00ac05180ab013a174402592b511ea3d142b8877f085646142a38c31041200644828dc31b62372c0998dd2920b24147088c951cfa002468582a113412416482895e9343069402646838ba2061495a879f0aee1a0a3ccc799134226960c28f1e93431df40c28f3100ea1df43c0813904f200bc04e89c50f3e1a5434e82ec8f33060c3cc81850f3e3c7c36a8c3113491e663be87810f2226944e780ab0fea26841bb83730fce3ef43d789ad0f324bba4d0c9cf013a1ed63c0877d0272271413c81850f3e3c7c798869b0d3a3f7c0b8804b02fe17443da89a0939f1e040c28f230f3e1a541cb49c58f021df413c80a9262a1c4436a831093730e5c4d7c695262926b63a28b27205526963c0877d04f206143cf8f1f1e621a548c24397872e1eb24d0c79f0daa1a7434d86951e3e47941768c31239a3c9c3a189498856151a47ac02b1e2e3d142b8857706e210ac2a383aa8f6b174c0c28f1f08991e8e36a896c8f431fac95147998d2a18d2369c76b0d1b149c346414582860512344c1390156133a2d7c6130da61ac2107c5e3041e16bc3e588f512023da44a38a0f0f321e8494784530cde22044af45af8bc6083c3db85210f6a1d3c568908d0b5e05040a186850d121e6c47588f9128e47fc78e89490f4627d24a4c7991406283c3d0845316b64a3a3d1c7a3135e26844d28b5b13591e8e86089dd12922712107c7990f42114c3d187b70802100c2f18a871372273c1c090c10282291c10747a38e9e178c3d181f30626100420183fb151223ac450908d02822a3c85f8996951f43044e54a8991922832543c74f0a4218bc339842d1102257c7b488f11112152c2c4877c841f083c4e54a47a11a3d7c7b442db8c120b6c16b87ae88b3107442b885f22b61162315c6a70d3e13ca294c62b0a5249da120d18b237108160c982408027184c31a90c50026081487a48b38286216e66e8def0332361a213c49b10b6442421388b2926f176c4744917801e291a488c209049d242e488891712164b7c49b4a83824204946924a799b86378c6f08d2d012a11c43ba4a6d83be078c040860094d711fc2cb4a5d94ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6646914565851e3054176448389fa27ca17dd07d05f5099e6b18d3b18a2098401a91b48473363c05b8c6080b301642a34053924a08e472a8da51c7e0d8c3da404d85ea03ac2a08053009a159452584830e0a0cbc1c189c5012202d406e87f90fc23d2c39b829d04ce0d2c3848ee08907060c241457f857a1d122b2c1710905158e28089e88907013407585410e0a39c419782391389113e67381991b1d107e7178d7b23623bca19acc611b6226fc6c742678e123a420e9c0e5057a462a037c1d31f010136026818500dd015e14e805684c7232c82941bb8142099a037c335014201340c5805306960cbc2a081bb00de05e43828dfd1c76320c67e80b5053a23544de406f80de06ee07581bb066a028404280eb009a062c13184c900a60d2c0bc87051a7a314c6a78cbf137e064c89090ec86d70a7452f43358df6099e2e7851a8117022c0488c3884c71bec0e0c5cf0a2501be2a0832f047101b608f929f01bd013637d85cf0b261bec2e785130992174402980eb065e1504416818d00da146c050804d038201bc11c826680df01bc0dd41c18df60daa026c32f24f60cd411c87051a6235a465f8c5303320a7c026406d905a1bec2e78513099203ac197854100da107c28d8085014207040dd8263089d070611c806f8e0a02546bf8d31038232fc0ce806f200207c220fc06d01d620b40c686fb0b9e144c2e8805306d70dac07dd28f142d01b6075882d031a1bec2e785130992171c2e88053065e150427084db01f601b419ac1bb04cf1c146d58e6319fa320c045856283771c146a4406d8a82025403680d30e0a34c46be8cbf1af206642b2841e80db150411c806d03aa181493683b480db1c140e08cbf037601b207dc0eb031a173c82385130ba203ec92f926d254e114a131c26304ce33e466184830669099e1318267090631fc72f8da70ac70a7c269c0331209113e73b8e751b5633f42b181b308a111162a3801904020d5a1b5c6f501f61eca036c0951afa01b465f426784b2037c3fc8f9d136a022c61c42598246045c6d341cd8232049c69741c1997e00cc62941bb8332067c6ee406d824e01b20bac8e500b63e0a0b6cc7b187e316c0cc8c7b18b6047c05992c881e7022c0488c3e818b031408740538e0a05b40298e59012a15040758d65023e0cbc0dd4053839a046c130805307ea05b4075832f0a8203cc6a4836b03d103ce130809504ce025408d826102ea03cc3da80b306c20d8c96481910332381471182e319d503ce04a811b01e609620bac095023605d431881e882eb070408d89a906c235b40ba8c5305c632fc0cc8978839b098402983f5065e15040e6812101be0dae3fd8847135e0e720e6c16d00a609840758d311a9204942278445039a34f407580950b9e0daa0e6c09504c203ac19782671aa202545858b0904c20cbc0e68d6d06be3e6a0e6d08f0399113e07583f10692353c0c58c53053a257a222c0eb02da014c1aa817901d634f41f88c31088a3524092809504c20daa1c3c0a70a350dae37d89e90ac22ad42808cbf206235ea133c35b1f3507360e6840680a705b4075832f0a82014c72c8d6504730254069c11f0375014e8cc816d207203ac197854104c2014c069811b047209643da81e906c630747208e05102202540c881ec84b335446a48d3d06c6025492a41c1823609840e087b503d20d8c60e8e411022408211cc26101d60cbc2a085c702ee07043da81e906c61fe460e8e411d3e322c3f08811012a29fc14f8051031e00c40b441c184c235446a4836325e9034e0b680eb065e150437d80d3031a47bc7388095024a27140ddc63101bd034e029816d04c2420418d919920720bd419785410df606ec09087b501be1fec60e884710220e740bb85c70b9e034c11c904d008e1bd479d8513031e3d3c73840478f5a07540b48041008e0bb20ddd081063646640758d511a6235246b48095024a06ec08590090052173c6be81770a36314c6bd829f08fe20620ddc2f5039a072c4dc8d6c80a705b41309081063603ac1ac919920720cbc2a0894d1e4219240dd811b03821ed40f487fb108e0e7406987af082e40a417185d700a6063412c8095011633f212cc0b305ea1bec8f78a4b259e39c2029c261023615040f48c1d10221fe43f088310fe63ffc2e885c713b6113c0bb8169006208e404889b5120a014c889829717c234642698ba28473408464141c1823603ac1978d49012a07040bb80f381e634f41718191264a32fa0e0cd6904c20dac62982e3053e35b40cd9346837705b4840831b01d60d644a68f2104c246641978541037604843da80df0ff630744238811073a192406987af082e40a40e090211b5507062bf811283770c6c4a68f210c921d0c3a0873d01d634c48e9905f0b9e108455d85470c5a0b9401e836a82db05b40e0818501d635942a0908106b23b3c18d894d1e4206ec0c186491b9e327c14f8091120a00c401980350a8e344c70c84610471070612c8185038205b407583591e42099c2a080eb03060b8c1b581e90ff6211c08d826105ea0cbc37d839d02e217447c28417038a292c1c18035236a07a43fc87e105f20cd414f92a90a023b821c1c709195d0dae1308d6918a632fc14f932684cf046c13080eb065e15040b880f303d21fec42387b5073a3ef406940f39ada34f405d80f28383070412cc31b0f71) (ReplayFast.packedGroup 6 0x31a462a8c6d18ce07fc9a740718df60cbc2a08461095216643c991a11e7e12d437b87af25821d14833860312360b4c190831f15da13242d88f7d0a8e110c20d8ef90c3613543f587a3016a03743fc881d10c201c421e843b034a140467b47a399ae2e8c632445d847e11740cf819b19811dae2e882770a391d7e69d88071a7115f66c08ded06f237c2049cf3b0af9021e04380931a151cde3818dc88da707a406f81231b891a3e0d28dc28cff07a406f81211b71197e27e806a8caf342c3818d0e8c9346844a7463199361c0c64a461d8efa11822c0c581011e025c64a458198f2024c726452f9efa3c4a044c08919de021c63c451d88c20e9c3bf44d58fee206c0f4807089573b243f48ec288d3049408c8d28884717441dac77f08c10ece5818a551a150bee72980d31ac10b9672687031ca50af66b087031ab508de3be8462844f357c65c84d11ab1022604780891879088e4e58a091166246a029c76b106d01363a68fa8808f27dc50f84d51415007617a801d008e01341f8818305860d14111817103060a0c16486970d321a6c3a28f83049a012c43792b2809b011c0c2801d009a014c3bd827905ea03ac113855d01ca1cec3a1873f0a6209341ab86f70f5e21bc0104227808e05c40c181850b9e007402680530ef6171c1d082790ba203ac37d82bd0aaa3554294859306ae187439e822703f218e42c28421046e16c42a34227863e12a425a8f3f0c0616c47be82fa808f007402985c70742174411386490aaa011c820852d1ef212d4157ca15049728345018a091352272c48d874d0da5011e11385cf0c92007402985330a621cfc3a1873b0a3a01342e3827905ea03ac7bc84b50dee3cfc3d785d707f6011c1ee87090e02092c4af89e91412272c48d82970d05011e37b87af1ef20d5c1008047031a4534010424b93d212ac5044227803a0134029877b07520e842e7905f057a19243c989ad0642089c93182370b0216142fe810a846f108455d866b08d1089e026801d00a6192417a86fb007b1dec82f82bd01d6173c3c989ad06864a4425c85c70752174425a86f71e7e180c01e818d05860b942f3403d857a47bc01e8061099d00f6172914d007a108421184f280a7013400e86fb1182014c126801d009a1bec113834b031605e4814852f0a5a1d0c12584b51f0616c43014227849a1bbc297852d0a661d0c39d80eb06ae197c11b9029096a0a3c3018fe70c52406a029c04d003a09e40298139044e0ed2029c04d003a09e42e880eb00a604f4157822786360eca077c48b0d1d014e026801d04f203ac37d905f057a19fc80d86f30c4e0ed439e834300de014c4c640218dee080417682272269007600e854f01dd0076010818500390bee53e8546803b008402680ef0ba20bd4075832f0a821bec17d84630eda167c5a3848505de1d041a48a490c923cfc2e38557031605e430185b102da134c50c8709124a007492984e9129105b626d84d712910076384891b003a18c41ce8e83193a0a740b646319a8a34b40cc8cbc89a701ec05744858f2612a2231c5d108c326bc5094443863e0c842a3842b08c2118c30143b5809a174407582ae85f717440e242ef86ce3fa44cc867a855f1bec1b3867f1e560ed20e2c4b5095103ce157918480df18c437982ee80a71cf4340867f08861bcc01ec03d0a8d007617a801d14ba0e740794021890a2d1c8cc9081063603bc2cf810f0eda1bec02680eb06b209cc81c82f5065e150432484b50dee1ebc01089110b8e011c02981c5030624ac04e80850e122494037839d04cf3b3464e829f02d901be6b38c51053e099a029d0810c9212d42428b470df6013407780eb06b21bdc13980210cf6171c17a9039063624443d79199008e173c443859f021e0cbc2a0818d23de4534384891b00a6351469d81931979008684086f70f5a12d45a39199063603bc2cf810f0eda0134075835904e60c7c19785410df619ac117802f052a02140308021038a0274384806f02db358c64e8d1109a6372a037c26105f6195c08d8d2c804302148cc903901d60cbc2a0818d0b8e05a4037803112361cdc3af816d236a014401092970fbd1d7e6948d43033232ea39bc26105f6046c541465784c2048417d46498ba212a637d80fa890b03ac1ac86fb009a173c2e3827301de1a0431488870cfe42043a0873d20721744379836f205212d492c85e70952063409d859303fa027438484851c3a359c68a8dd3034a1e8a254d08101d60d6437d804d0b8e40e413980ef0d0218a433f86f30e821cf41b784b50bce40a492c85cf110e174419791ef030625140428709090a38746b38e5d1ba602d40c8919e890b1bec4e88431942a0ef61f1895e86df17441da40ef8f021bec02685c7207203ac077874306aa42041b3824d031605e429684b511961bdc4a786030b6219fc11bc65f1f0503be075804d0ba240e42e386fb0b9e417c15e8bf706b20fc40c58179076a0b941aa831f06360c4c39e842d096a1bdc4a787af07f619241ee82f5051e16c42b286b10c0608dc5f884850b0a03bc4af87090e021bfc37d89d104fa0ef44278fb510ee10c4254836f133d192617786318cf2110c2a342ef8a8e10842218ff90c9d0b9631386d8844f18a411385650031080637b8793040230c400c866b0c520a3c1728f2108260bba1cec12122fa0e72316ccb51a66)) (q (ReplayFast.packedGroup 6 0x349a02ccdbf094e370a028cc3d18b2069463540339e9601440198cdc807b00f42e786fb00b2144c82380050ba212a42309263213e0924088403d8ba212a42e88461000a03ac37d806f00b2052c01e855d0e8607441ab8175031a173c28986f504921cfc93187930b8e174484f877d1ef2179c31482ae83a301642e7806f0b8e00741f481790df6144c1248222807b173c28992630aaa146c8f991a1228200f43be41758df647bc02cc00500de17442308117074e0ea4059800501d601642ae85d100de1cfc230877d049a14c43a180e503160d5c0ba844500b608020bac0eb00de001402c855d0e7e17443a1818b06ae11840728117074e1df412685310e7605d401040598ba212a42e884610ba200140378555085a000408b91a10f261bec1d383a90e8a1df40598059096a00f431c8584816702bc0174059805e108402c406f829609d44bd823703a201bc0a580050b9e171c2e880eb0df6121415a855d0e7e14b41268f79096a232c4a792d50c060b4c16782ef069602cc34c818c85df03ac1ab820d02f216c47c142b58aaa15fa0b6c1cd02d908de002823683a301bc0a580050b9e171c2e880eb0e860d0c82f818d0c3a0c7419087410e7a12a425a869902d2189c008844880df052c13a80050ba203ac37d80a5207a074402d874320be187403782b3875200ba120c4d50c5907460c585a506ad05b67fe8a6a829700142e881178f02118206fc04103a205a2062c4f7127502ce15a920280e3048408f81171b3500162e8807108c21dec37d85d100e200142e7851b0142021428984c91f5603ac2a78593208e47bc00e85410b321ea4059818d018a12a43c9824911f6246c26d814b01be350469381991971037e19780df0fe61fe47ff8ba3159633bc6878d092522047c2d68cfe81bf07a406f811f1b31052e1e98c7881671bec2e88071000a173c28d80a10a2603ac2a791ef02f20d0c2548249087901c62e884610df6173c002851b0a26150419780eb003a17442ab854f0b263eac04280a1076a4b6481c904723de171c2cc80b302f242048cc8359216a1cf40878071029619fc6a08d27197212a40cc82491235052e37d85130ff21f8425482490dea179c0b4862900624d4c36c40b38df602cc25440dd8cc61992059c51b0a264b643c988fb0e8a16c40b6407198f2313462c8c3d033201b2002c5d101661dac03885d1016600140b88183030a04ec2a785c7003a03ac1978541057a18c452580b5006a03743f98fff0952052c042809d0cae11842cc83a70f5243640fc894f0e96180a059c00502e2060c0c2813b0aae153c2e385d1003a03ac19785410df640e4840919906b21cf43a0831f00e20ed41398461095207e4017859912360904324809d0c0613242d88f7d0a8e110c20d92ef0c3602cc33f8d271a6a069465c40b38fe63ffc0598c951746342a059c7f910c202cc64886591a0d02ce23c843a80e31744002813b038a2242002c5570a9e0074075832f0a821bec00283f1208201c48aa80b305660b0c177834517622ecc3a242b38df6155c002904100e245542e8813d00c2052e28e802e816700140388305110901c62ab800520820fc414a85cf0b8e174400e80eb065e150437d9039210246641ac873d0e820c6c11484230d0216645a9810f00e2085c0a580b30b02034a0a5ce4d1c92350463c92332186197a038c2b505661e8c0c640058ba200143b5800500e2155c2a785cf003a03ac1978541029618c41778bb117663b2475f92910e8a18cc73e834314c23aca177c5810e060bea0a5c177229a292c17282bd0dce195a002c0710aae173c00e80eb08460ecc00280b39ab631340598d56800b01c400e8557084617441d985812072153c2e380eb065e1504002811f01be1fe43fd8c1d0fc2211c408814b031a42041ac873d0e820c7c13987b5045d052e08f817905de2ec45d98ea708c21db40a592c11cf90bbe4568e07191a20a475240058b021bec19785411c9a39247218b5718f211e42538121000a037c177825d0ff20c7c71a886122ee186c21f43b38ba2173c00e80eb065e15040c58177229a42041ac831b063e09cc8bb83b31a82354c69a8cb9024a15821d9c3b30f72047c06f8c1d102222b468186e71c0d1ee672184610eda19ac1ce891104ae38f2038c5d10f7201c43b5c77b08c101c637d87b90ed640f40758071031a174424285570a9e173c2e380eb11c61eec1ab92e90e891eee37d8741068a18cc36c87a28f731bec3b5903d01d601c40c685c70ba240e484083590e7a1d0418f822f076a1ed631487a389521a6625a86f70bcd197e0f480df1506366a32cc7f30ff23ffc3f0865f174501c637d876b21a240f477a85570b9e171c2e880eb02f201c41a1834b0cb23d243bd91550b4e18d434c91be8cb317441a181790a9e03ac25484b5087b118425485990f521e4c8298c0480e31bec188808521a240f477a85570a9e0ed48758071087a118425485990f2612d4524891b09ab13540c981911965135669281a5196d10f669d8c471a6e02ce25389e880e31bec197854100e2047c03680df031e1fcc3fc8fff10421f84430846109521db42cc87931e7e1bdc52487af25821d1430182d306420c7c26485b11efa151c221841b1df2186c05981910cb230dc667882919a102ce21e8ba31982339466f8cdb016610ec1b1918e887b) (ReplayFast.packedGroup 6 0x1a4c340891a81cb12d42d68053030a1bec289818b0c0600b436985bb0b723c5c3c982630d1e020c46586f70022010c3d78467088e1ac417186d90ef64614038862901fa1c240728e071c1a37fc12e809681cb0d140c880e503d236cc6dc805904ae1f1207ec0710e1238d463c8def1c86392412e80fc8db31b4c1a1c7450efe0d0c59546d38df61854309867b08e90bbe098802e83030604177844e8d33232c5954693822e246a347c70909c90bbe33f82ee83db3c5c917406d84ae03f201fc071068a00fc384892500da34ec70b812f1c0101b60c88a78807f07b4036803e8d0315f433f8709089d19fe0c981910e1233422bec70903010cee19d857c89cb216c177c2ef0326064466442ef99de06946cc4053800a014c2e882bf9ef20fe2158c09f0b29092e1778c7c8303369467b81a51bf1014e25a859f0f261bec00284e525121bd496a805305723eac2a785570562160499d809f1109014e25a84e525124b541fd86f507ee0fb400283dd0f26155c0c5805309c213a40c082bf207e232c171864f0495198e0c88de68497246c12589e1150a287c50d8a05141626c44c387690eaa20da0c0c6970d5211d48fe82c680a7062c25a84e503024a2496a83fb0dea0fdc1f680050b3e0f743c9828311960bb431684d70b5e246c12589e1132a26ec5338a7114b6183c3aa80528c5b02bc31688670efd0606002859f030248bc01580ab013a1bd414188cb05da2cac1d58c250d26136c7ab896b1e41139625a85c70c0512760038b2325c22e6c5b68b4512822f1a158c2ab05621ac481f8499093a1394399856f06060b4c8c2877e88eb47b423a870517610b9673882e486930d24806465f809213ca32cc99f13de255c4e1874f12c9195e8e8804909e90bbe1778649853a38e206ece111ab6342c06e8ec689870d942614639830e0992319c497009518b650c82e3015d0cee19d8df086b30d4c3eb83588c571d0439f921e8c4f0a1446d461d9b5639dc0d48dfc8b5b247427e89228b4b16f42fb922f0319165e09d92a488772db48f4843a8267070c448404f809e024409942f1987231941788c56846f08dc0ce81911c25080609882008b0b09dc7f94581a3ea18aa165c6970d520b2a100c79321f101c61008070855b0ab4821457f840608ca0afc98913aa259c0af8a1c8ac3255450a455592fa28541f289568a531bdc176451d9236285450489cb14061d442ee814304d113de708868f1a15136e34d91f089ab387c77381ad1a35123648483e11219121600c8f83085511fe08f81251ac511a68778eca88bb3aec0d18eca8847108c6a2404f9bde35047218e35009e38f2221cd41091a390a21fcd5b1d4e0ce473e44239caa0ce471c42ef85de3512210c11f0ee90dce092916884df441c13782b1201a1d120a5d1d52286052a135c26b06e624421a2c423084100fe1a28811102a3fdc60e803f087e1d7c62889bf1a9907a623984791bbd01b60f4806d04c2096c6d741e9840207b44088c1d03d201b421fc26104b6352a038c0711a4a046c6a1443d887a06540c88dbc887b382c0cd8d8688771bec4c54423812a1602210c5810132024463e43d3802245621dac20906fa0cb21d9c3b30322065c6f443b39b26067471843699bf239bc0d48da482f705ec982897086c700041618a9b174e2ef45308b7c86c30d7c7688dd906c63a821afc3611b960d7c6db436186c20da474d421b88ba086a1ced2930e8a47f43834345823204946e542fb8c2e22d2160c1a71be500fe01f81e91b1d04fe09f8191032e3792036c20103de204440a8c1d100e01b40f482c11add01b610081ef102230740368d2a85df38fc72a8df9009e38e215ac1a119810966278849908d504fe716819d1b1d025e04b813e847f378c0c88e288437086c11f8cd70362360211bcd87032e371a111c19103360674710406d807e01b46c483391b05080608f846883a702d47d941d184b6098471b41cd827a4a620ddc1bb1d8211c476241bb88fa11dc75e416d810a146c2c0414b8c321d1209fc479156904be12e83390739034e130809b866e0e72037c91702d100f620983888043433463a401d8ba212a40028021003a118c3c9909f165e074c085810f03ae4a1a00ec5d10952008437d8005037600742e88461013a1e04495886f038e1ec200ec5d108c201bc00e803d0b0203ac19785410136356c0698e4c8137001484f876d00de007401e85810a820cbc075812f1aba35040e68d27013611fc4d480f1156104be36987fd113e034c727847f1c9e09642cb403d804200142e8803d08c1048e6a08d350322349a08bce4d1c2206446e140e598f2064462c409b9aba356c0b68d40807b173c0c5809b229a00f4043c3a9074e00ba01ec0eb06b204fc019c229005d00862e884a9004200f40b88183000a17442308793025a427c3c081d317ba042c087812f250d008601e85cf0df6164c2e884a900de00142e8801d01d60cbc2a084610eda008465c8d0d1a161b4c09187fd113e29aa010c175007a05c40378005003a03ac197854100421b4c0a58d3480431bec2e8801d00de00f40b8817508c200143be818f022e3c8c97883a7030601440438793030a173c07587f30ff23ffc3f0803300d60a540e8855d01ca1d0c298802106ad074614a852903a206945d184fd1b8507463ec8e0882eb12d448d414b834a))) (q (q (ReplayFast.packedGroup 6 0x1a8435682ec8c6f38dc14e8c7a8c632d5c56681a117750dd62ce905d06ea419a316c5ef095118a679f84a88c3b10642d887328b8715e43d684a88b5f498c25445a588e23e7a2cbc4830b27285c4f985df1411090e12182ea8afb1a8435584f885df0bbc3a2455583c217f4254452f8bf613c42bd81e08a3b19d43bf41df83be15e40f244f78b321182274c0a10a31139e2788495155912666b58be717d6329c768803b1d151256353869f09e9110e95b89fc86e709841b944238ba60fe21e9cf6114663bca12ec93b0f6e24f20e8c1d11c6a097472143c994ae43c453943b5824a04646e6433b867634ca1d9cd41016a37ba181c305060600ba177c6f90cda14bc10482ec85c30f3c20c42dd8d661ae44b841e99d1219e2033d14d166a019a0e0ce7719fa134473641bf876618720dec6371b0d05be76087091dd503f6525834505ca074c155408b8a4206fa044c08b0111037e81582fb088d032e03682ee812f1c246a0406d8e1238f47218c7900da3922009c237228d001679f801302e6001203ac1e91b85001600284630b4101be38187091d7101260008ab5012e11c460940058df6012400285a3027a01d478b85190dea17cc1248f790daa01ba03ad1df0efd01be00987930bcd001600985bd0df6004c024800500ea1e4c3018f79119601bc2a785cf0e8a4b6428d407580921bec03a40058092173c37d851b0056001434c40a5a47a029203ac5ff0381012600985bd0092004c3c986fb037a168c8ef8641096a180c96a86f501963de40b785e701be1a7436b881f1dea01d2065c4b525aa0fec0248013037a00b43bd865102f2175493090af06b23de407e406f819601ba0dec5cf0f26004c25a904d037a16f42e88005142a272c4f4898107c214720b7c6130cd6190406f816e814b26040528a0c837b0f3c2a784890e8901be002806e82df180c1e985e708d6207a024c04902ee004a066c77f253a0d0a024c09b002616f482684b502de004c301854f0092160416b847480931e4c3208745079e167c3d5860301be01241e984f3019a0b4c316416f802641340b78f170b2d05be00981bd02de04ec4c784750f561e4c002877f0b2e4abc01583b5165614c42e1840906ee033432f86028127110c38484228027004c04984bf05c21bec78b80930a32092494492d50b4604dc95a818d0f26138493c82010026124437a84bd0d620f241ee85d307f63cbc2eb88cb23120b74327891b092a25444d889a711be265a24ac9cb0632113a1bcc44306f10c4624a905084cf244c48383e3121d024e1708f17005a3f3c25a801305c23c5c91785c90c06168437b87af1196414c7bc802d0df60c44369838309d20b8c04986d1230a099a188c79326760c448c48f370c05120e50a89f31412220c4fe43799b32390c71e83791a81113e5078a15141226a44fe876903e71d3c0f942ef8e1237ba170c5cf002508063a0873f1809039699b8b0c81170254045405183fe1f1a009c0510b42014400986fb005a3c5c1008311215e12d437d8051005a3c5c10088cb20a60c4414186f7245e004c3c9919501c90aee24189e8855f33f46fe81a51b5503960c685d500b60aec2dd80e484031bec0288f170a3612d4917801304023c7c2e5879f215e180c34a869d0136168c09b818d229a01d440f420180a24654100426784c6246a100c01300a212d42ea85f30df63c5c28d922f005a169488682ef0705026e7ed85a280a3118c37d8559002601440c691ef0b3e171c2e88793096a180c96a86f51236014c04d84e7229a3de446582e10b5e0aba04dc581040200c2028c6fb0ab2153c2c981830b3e1db42e38557000a004c2e885410f2612d4917860325aa4abc448891b005602142c082010e8a0ed43bd805109ee113c1338261013632f469681a51a75014638480510932129c2be8555052a0b0c3f2861b228515f66828e09034a36ea24ccd071c1a06946df446792be0f944c043b58efe4a74595432d876a0cb410582ec889f374c68a81a51c39098e1728a4b0322098c217c7090e6d098e17281170e0a098a1c1c03112350b6e138900c857b18c4382838283d31c146f34013802616842e881e885733ef4171864e85570af438289c483d31184009c18900250606156900c81fb28344c0895f014b4b7c4e5407580ea0bb2029c0a50b2900c6272868f0afa19fc227401380a61bec0168f1700624a24009831107ee1752009c6fb00a63c5c28d84b500624a2496a802d0da617544b181850f3a0fdc177809301fa232c94492db005a1bec78b851b0da64b541fd86f50f262cac32880130302242a049c79309ce232c04940fd896a014c0168f170df6146c01892890baa0bbc1fb879d25b606144b186d325aa0fec37a87930d1e232c59586511216004e503801309e61ac495c8c0904164312009c499222a004a018c0531e2e00b425a86fb0c0616ec01882db03161e4c18882b90556232c37b804b20a6039631586b08063014c25a81850c0616ec2dc86fb0a263c5c016876d0f261b4c0c585cb01ca03f40418f7911961bdc00880310086414c3d78467088e1ac434982e312361c140f482630ef61d148c28925122e186c8998629065e00fc32c842f1a76363c70b84331c0510be0c88d2d1bc236dc6d880b5085e20ca131c663149507a637d82e50ef64614314824a81fb00b4369879324b2) (ReplayFast.packedGroup 6 0x624011877b00e217242e98179094a16642af891b00d602dc06285d70ae215dc3038f290d02022c08b8123076636646f78c791c86392c95484730fbe1fdc40187d301ae0e3c07b408b868a19ac30d84a50ef61c2463e8df91caa4aa404582610fbe024c71c86491036087a062c0130e120da205bc06b0046167433a802f123617240bc866b0b3204fc2b885770c0e3ca434085c90c0e175c2e9818b0da2022c31a84b300ee1e4c2a38f790dee4a82045c3130da20f748a484c7092e460422740758286022a035c0230316167433a84d3005d010e9608180804b15e403540238df6009403a851324c6010c011836e80eb173c021406b8d661ec2021c023088500960128559008606140c5818f0a8205e407e4043804a008c0bc81850ba2010a012c023004a062c0c4818f02f2061450980d501f900960c280230049010e13180c4804b02dc3bb4023830a167437d855f00ea15d42bc857b00460b9402181890df60b948f784a5097a12bc25b8f091cd200940b78c791ca639447258e4919de134422c87df00d505be19387051cda39ac67e81c1108a215c3f58ba2804b0b9437d84e91fa2138c264802516ae394c7258e4924d21074422886910ba3e4471a92c1055a15fa012c251064e02443828d491cda39ac422802710d204847fb8e5900ae09c471d402380ea15ec2bc85750df6009401180438a36144c01580a10afa1dfc89c834280471bec01291ef00ea15e40c484a5097a12dc011818f008605bc31883750efd06ee08f81251aa505be0c78f090af21bec27484e3215248f422e8bbf0b05010e0c7857b0af216743b686fb07ba157c04a87050e02010c0dd816f03e211c420e81f504160bdc12a825b21261f7c3f1885710be233422d843708721d4c31188b110ca21b447888d10f361ef2105c471012a3e7440a902083eb32c40d08c4283e33bb40d08d1e82df13a47e884e309920944013816e8377047c0928b0b06ea35920b7c18f18223bb42c181a31dc5010e0c78c211de206840d18d21055e3b92011c4a50df600948f780750af615e40c480230556010c64d808f041611a47228d0e8087062403a85790af61bec01291ef094a008c15584b7037612f4257855f008602240b7811f189a355c1138cb908b21e820b7c16f1922107411b81f482df07bc407881110923fdc42e806b02de341a021c57b0376167437d84e91fa2132412881f120d2047c57a804283e3324422c881303e10aae6498d59023e0a8c0bc8e0e804712dc25286fb23de15ec2bc859d0abe025438282bd04160aac011811f18a635d465f8d7f083a13443f892a285571c1404a82ab196232ac621847109a2115c3df42ab8e0a0e9420f8471055632fc2688d7e855729fc15583d31021107e77684d11a3d0e963828095074a2114013886907a70bdc98443a59aea198c68f420b896e12bc25e84a523de16742748fd1099209441d2811f1616010e934905d0086462c105863e874b009c65582a302f2389a15ecd79195a047c15181791c5507ae0f585d4855f13a42718582855702547cf416f883a456c22d4025804a02de0bc8262804b062403a85790af616642af818b07a60aac08f8589057a0d140f7880f102a212415784a5016e00947648ec5094e0e94322816e804b1c0c2558ec3004a196c22d841b083a111c75f40b78556047c1a281ef10223fdc407880b102a1c1437f87091dde05e461586b7068a0af4155811f1496107c07e8035016a02dc0a4875705ee0a5c29088c51f3a222c238854a855f0a8c0bc8a4a846f11f4408881310ba1f4c32e8438837b04640f7880f0aa6226c5188c4c80eb05e40c486fb0abe01d417281bd046e0abc38284e50daa004a157c1bf0daa0aba11bc6fb05ca47bc11b8c791bde35045188801100a3fdc3f6886b085e0214044816d0a3212dc26484dd1c922114725442fa552129428d8513014213249388cee846f08dc3828dfc846f0c9c0488236864f1c1464142378df61c146418d49146220044028ff70fda4aa4252851b064e028467e41bd9b561c146cc40758df601d4217818f046e06f40c8819d0332164427480a10daa138c28d8223169612f42c141bd8df608dc0de81930e0a1cda11bc4e50daa08da39bc1bf0daa3352217c6fb00ea47bc2af842f010a023c04a80890a32146c39b8c6b0992137425b80bb19260b34648442f83121bec03a91ef0abe246c21784a503c110be3a1842f023207bc2a9c80f1022226c7fb912701e9078628d8513014217ec0f0407580ea062c1a2407580ea157c2a98a4a885f06f421782a28e871cdc3a1855318d51d0e2f2870518e51cde62c870518c5179608c80bb1ff61792217c11f1a4e1c146984075885e01d2399cc7d0e0f28c47ec92a88dcf203c408889b1fee1b641cd8d8f146234ea36ccc7118c202ec2f2415b82b64b4236ac4e109d1192663e86491c9904fe0098709027d098e1728a4b04c6065c2bc83d28da713a48b386330a251ace3c986ad8262042a34cc1951dcd042e8c5837f0215198e08f86628d2717c443941339a2e3982096c12d0265015e0488056840b0504102414587fe0512347c6c912c10cce37683328bcb04643ac45818bbe179224ac581092907363bd81cc8d03124c96646218dd6188233fc7411045153635e854c8cdb10447ca4663811e475a1d8c7970761197e14e894a8cb3)) (q (ReplayFast.packedGroup 6 0x174c35386a920622f32018c021004a11d401386fb0d3e1a9c2bc92f90ba64642013c021004a11d40c4803102f21aa437d84a90c56498c369402582f2008401286fb23ee1a5c30a81e90b32477c978929b11ba009c00386fb23be4bc401782510002184c0c481850ba60fd428d8983093a2cf48f487090ac6404c58a40278042009437d91df25e2185494d88dd0af24be40c486fb23be4bc4017874106ce094434f86a7031606142e9851b068a13bc21d82bb08fe0122012c1790df600848fb86970c2a07a42cc80250baa05942544025804247dc37d86970c2a07a42cc8031004a47dc35386970312009a012c73f0e82171401285d48063008434f85c2804f458c39c91ef0daa0802012c6a70e7e1ce434b85870312062c8b1821d040100860c280208047041408480268043008423184430043062c0bc80250042042408281890af215d4011877b0df600dc018803f03ae40c494380430e1212a45b78e651cde0fbc1fa87a5073a024c4c440439ca22264723403f804206240188037004a04142bd85790aea008c3bd859d0b321bec0218513015e2864017867504e6113401f8709049500fe6f78e431a823934090806c806300dc0128021021204142bd81890aea008c2ce85990df600c40eb92872062013c1a2818f0ef61c24254847f0f221e741f783f707ea1d1401380df139a00fc49280571306169476d8d7706723a3a02bcca917fe3b5c7468d71180600ea027c6fb006e00c481880250042075c010818900461dec0dd86fb02da00949438109020a15ec2bc8575031e16742cc8651095207bc3c8879d07de0fdc1fa88150e8a009c06f89cd009e015c4038251233a00ba02bc2ab1d7a129c649404f89323b1c3d2815e8063008c3bd8025031e00842bc8189006e15d42bd810503be010c37d85130b3a02bc017825104e619d4018867107f61c240e287910e8a0f1c1fa847f014a190a018c089037600c40f788130fa613fc2808a20806306ec01840438afa0bba01bc0250ba60712018c43f01b9009e9609292804305e4012818f00461dec2ce85990df6157c0c4818b00e200840f08031004e00dc7268d9918f2350425384511c9243ec0494037831e1dec01b803fa33a2862013c55f0ef601c401883450b3207bc40788111136307401380431b0e349c6dc803f1d6243ec6d64043946203d405d8d34807f016462c4027868a1dec03881ef102230747fb880f1136157c01886b70b321db41ee87090db200fc6968d8f1b960cd411c91b306e643ec14a832f23960d7c013403f9462179469d40278e1207bc40b88cd102230747fb880f101634b46c78dcb164a08e45908de1016a074c8d9803506e60cc414b85490292051c1e28f5b0f7900863bd818900e2062c0c7859d0eda157c25285d3006212dc2aa807100621bec27480a11fa213742648a1904a209cc01f833b06f2008417c804e804301c401380691462114440080e30041009e6d180271b4100fe01f808f012a03e46358c911926316405a82cc807f07bc4088ff7008600fc6df80271b81010e407889b1462154c07c403f807e31740138c5e807f0e6c02b8d8280630d1401881ef10223fdc3738709037a361c1cd8c5880630d140188da51bf21ccc6a240318e12025c6cc8def0e0e31e2012c179006200942bd85790aea010c2ce85990df600f42ea87912316042c8339137064a00fc28d80a105d100fe48d803f0576017c0288a371cdd017e51b8e2c80a3065c34c403f9efa499201ec795214e056c83340318086008c3bd85990eda1bec0c4818b00e200c428d85130056021405084c924c63c0c2ea89630f220fd448d821b09ca0904035841909ae137c7a285b106b60df48c08181083600f40e882f1011a46d414e8a4d0c6d00f601e8051007e3152028c19919b6337c05c8cd8807f36246c28d8313423d740ff8542807b064c0c880b5186e331c662803500a100c60c58043004616742cc86fb007a246c01880b70aee00bc01f87910f3a172c1f783f707ea3d14269860701fa232c4e6403f923602dc021859900bd00f60c581890086008c3bd859d0b321db401582510cea09cc136844d123600c405b85710aee494c215805f0f22172c1f783f51e8a00fc0418607007a245a01fc0b70aee022c2b884c924c6187401f408b80e2032c06b403f87120d14038843d0e1200fc06280d506c210d44d5405f8c5a1752021c5d30166017c2ce81171fa2010c01186fb0cf617240bc84af097a022c48d821b00d615dc30387930dde03ca08bc05f0df6174c2d7915c80d7081411888bf033a0ad201bc76d0e12369472a80371c7d017e02180230df6172402f867b022e15e42bd802500d615ec2ce8ef720cd045e02180230df6017c33d85c90ba605e40c5859d022e00c405b8577005e03f4269860681fb03f433d41178316097401790290dde02bc2bb82b881fb1bbc15c40f798620fc47ab405f8ba602cc0bc805f0705035e125811680bf05e401185d30056246c13985c9008616641ee84a924c6020c02f82dd016e175c24140d5847e009c062ce250322378205bc13f0189010e2e9804301670094254406b8d561a84277929518521c245dd40438b92174c0bc86d1004619d42ce806b095e12dc7e886351236086c04586290ae2181c3d5879300863ca2045c50d005d01ae0c580230cea1674059818b068a) (q (ReplayFast.packedGroup 6 0x6f6043878083771d4c21a86ed0d9a0c1c440871d0ca213ec15b41a7845649f20d2c3bf0b690316062862f088200620cfc6bf04320a9c572865105ea2aa478741938ea209a20a4c6730a8a05243c2416382c601542058f8d22ea12847b9401b8ea6006a0c0c3170d1505be509902f142105b6376830720f503e614883290419037e06f80f91ccd059607e8df5036a36020b0cb4903222cb20afc73f25fa00020adc001085a0992025c29300950526138822c828f1d0497483568247048c08381a719a5022e045866f181104fe5b9871305a1048e0d58106822f1bac27a87290cde0962079c0f304cd042e0558f2281bf03e406f41079a3a38840d28dda820b04140ca9242820b38840cf8ce881f303e41118d910346363207ec1a9035e367a07cc1950322376a07bc1930322332a07ac7950936189c05240f3891a0f7c1f2891881c734746ed81991ccd037606e8e8714863ad206fcdfb034e36a206ec0dd192e0a8473f40dd853e0a6c64340d7941a2edc4fe40d585321bf2067c60f0f1e0c5c89e8f00819b25644b8843512ad032e18d83a116c6426a062c2250a8902fe33b83a70f0902ee288802e8173097c3ea40b7942a272c05ac3e1130102ce67d81b11b5102963668f7e812f0ce414e8942812b25f44e18957068227aa049c69f0d2e02fc38b408f81421312046c6e10dca3bdc51d408b8dd613e2044c095011e326203ac00108fa11c460f402780022acc5ba8b071692309c25388248047009c2e58022804b1a9c0b08df68047009c1f780230d3e1cfc3a087390d2e18541ee818902f2174c0c580250112022c03a8a16811716749318f190a1215e433b803f1809022601180010c2616640108059949e015e5378435144d00960c58179030a0624011869f0d2e167402c802505623f9401f40258e7e1d0439c81df004a3012021c07913f9009e02c80230d3e1a9c39f87410e721a5c2ce818902f2062c01380430b9215e4602850300ae161438e40578a061c6c1848ff2807f0ac47e8871c804f01642cc802306ca1a7c35386970b3a17540138511007e015a03cc95f130227a41f38a0c80eb02245044023804601642ce830b0b2901b619583cd109900de1848fec8047008c7bc80230f2616641ee80590dd23c643c392851e8a0c4c4fe8a091e32175c3f383fb123601d44e5402380da00dc2e580370a6a1e5401180590b320f7450b8a1512361d3c03c89e903d61b044f9879b0bd623ac47c8a351352022c85689ca811710044a38ac7141d01e62e4803680e31a6c351871c806f01b403c83ef1412166402c802300f201c452883dd07de29a42c48521150224f43a7808b14822b9401b408b8e9e14842f08c191106229435d888914e6152c216862e80f301b450b802300b20f7403c86c914122b0c044c91b1396283c3708852810b20344ae4079941201c61ee8a15041e246a034c40113a5008e011879700d214d42f8816711da1d12034c06900db16644fe406980460fbc02c83dd0b1201a403689f313d2285450486eb0d821d3c290879b11e2222484a854b086a2832036cae513e501a601183ed099216641ee859712be1b0c50a405f8dda01e484b403794561b043cd88f11112152c21684350c5e29ca011c0590b320f7450b80230d920fd41fb85cb1586174c01b805f00d227c44fd89c712fe256450089e713fe0c5c13e88350d8a3e4a034c589141227a44f98a0d0bbe3c1a02fc59d0dd62b8402bd1930e31008e50b80590b32008c02b89fc804716643ca85350be217240a992bf0316445431e862f07f2136c07b8ad7075e161c011874480af285450489cb0e9e017c1f8895f082a015c4d4405f8a4228543a789cb07ba0fe44c086cd062e2b0c507876103e61e9447040578212015a02cc0211421015e2088f46806f1414363803724961472028c521072900de2a2862f069240b2010c057247e008437d80370ba2016201bc0210df600dc02b923f1dea0fd435386a9261a4cec1588179031209d41d5804b020e3dba027cb6b05a100f69108a16806f015c2e886fb0042015c1fb80590f223bd41fa83ef006e174c0298051056200f437c926300be01a42b885790aee17b4137881f09e6179c88a8635009e086c48d40698df20ac427884e70cae13d42b9846508be16c435785950c3a4604015891105e5017e0bc852e807b1bec010805707ee016401e80519dea02a42ca403d8042015c2e9879100da00f42b880511e89013e3c8804f1df21dfc13a80cc80a30fd41f787910f3a172c30386f7119601a43d7403d8df6008402b85d307ee3bd43c880371e7e0aec48d817900d615d4356803d09aa017c02881ab19ed01b601080570ba61e4403685711e8a05e42e583f507de1e440ef84110f3a01a2036c0570042174c0bc85cb07ea0fbc3c881e51e163c342ba879d0e8a01a617d8049122e128a02bc4f700ae18b402b80430d464a1425440578baa062c0c4817900ad016677a85a880af008423084a90b3a1e4c79f86f7060615c42bc85770f5e0afc16b82cf0c6630142a38493098610aa027c2d905a6193a021c535257d00de37d80211f5600dc02185cd007e16a2024c2cf05b21ac2021d23f1de900fe2ce8568806f1bec01085af23b500c60d68cf2804f458c2ea4025820a075c5ee40218042009423a86fb23de0624013803102f21cfc3a086fb019e) (ReplayFast.packedGroup 6 0x62403980270496000c013802300e61a7c35487410d2e1dfc01d87ad0f5e05e412e818b06aa0b1c01f81270ba2062c0bc869f0f5e1ce41fc9077081e414c100403f8a0613840ee911a80770004309803b0ba2064201dc0730efe000c0138023142e047c33b825d0eda1a7c35387410e721a5c01d85410b3e171c01f812f0116403c06e412f8c024b64017403b831605e450b878b000210b4353873f0c1a168c0938131025e4afc2ea8f15201e2e345ba8bcb160e2acc0b0803a825f140c27085c90c01047e30986150cf64bc428d85cf0059009e03980270efd015e000861300ad026608f809881bb2f2c5c6812f160d02660928af6804f01cc03e8179004d01f634f86130d2e18549b782730e3a19ea013c00300e6000421686a70c261a5c04c82770046062c8b180270ba2172c2d1812702620b5c315807d0b620e4430280dd142d009e0c580030132008c34f8739004e1eb43d7814b0b3e171c15884950c06076c100414b85ae049a013c18b0006008c04c80732676052c2a0859f0b8e0ac424a860113c6009a0a5c74106aa1aa4093830707f20b5c1ed41278e72168c098820081bb1d041aa80010c26260c80793028133000c34f86970e3a477c01185a30ba21a5c34f871d013102c6000842d0c26289c85d930a8133284411280fa80e705e4001877b01ba04f430a861700e6195401192cb08d6150403a818b0b9e15a401ac843000210b434f86a90c261a5c11f82c70e3205ec8188bdd016223645468aef15d22bcc01a846e80e7000c3bd80dd000210b435386970c2a185c011846b0316458c039823b000210b4353869722c61a7c38b86130132089407d85d101ad0266000842d0c2618545138a7514de4c2c991861f094e2ada039c0030ef61a7c34b8717000210b4354861301320b1c23a817b0d521a5c1638001085a2e3c3098973144e29bc980930b086a187c10a84211611000e3c0807302e601cc0c382530005047621889ca800701cc1a682cb0d521d041ec8003026a1a5c3be879f05fe1954068856101c2133c0508bdc81a300045ed8b3f024e2a7c5c08ba7172611ec14e87ee800701cc0b98002812b0b2c00086130481000e0a582530d521d041ec86970f3e01cc1a682cb0efa1944000842d0d4e131c0688613000603ac2b093070129000e0a582530e821a5c3cf8073069a1df413c8001085a1a9c26381350e7e185430c85d5000617141d080e1239e2f7408e81d920c9094e0c480728297061c03940dd800210b439f87390c2609c41a5814a817b00043098a9f17020dac5f14073817a1a5c03981790f3d01ce03980bd0efa1864309817705fe1aa434b8179059245dc30a8fdf04f219440af82530b92199c5728a8b24021aa434b82c904b603744af425b82be000430a848906f6098c989892884a7186430b81570ba908fe01c8b5501222a4a11ec603081e180205ec15f0002184c05e81918ba6035a05ec19100e6184c30a877d05fe09e47ef823d0b92199c5728a8b2492480411f80bd140508fe34f86030962180211ec77d05fe057c34f873f0d521d0439c85d50b8a140c10082fd05d906460c586970f3e01cc3b6818b04be1aa43a083d9014e021c05b407380e6057c000842d0d4e184c34b8177098e035a039c0730eda1aa43a086130d2e18640c883d90f3e097c05b8357171206320fbc001085a1a5c30c82710fb5026601c8b6d01322d52039c6130efa057c3b6869f0d521d0434b861903ee06441ec825f031a1e7c05b8263074245dc0398f890f5e175495e87ad03b628e20fbc15f0002184c3158191031a017406b419182be000421686a70c261a5c8b180d6823b047412d8007032208fc0fb8ff317b90646003825b0321000e3be834d026a096c076811d000647920c8c0010f9e2ad47fb8b6d166608f454940038d521d041ec82cb00060ddc2b0819104a5000e1ad80070d521d041ec82cb000608fc2b0826484a700042168b5d260e2a7c1518b3e8007001c0018ab516a108fe5a6825316a107de00081f7156a204411f8ff715362ec44148b3a84cb2cfc92a8b18824f2d740938bda84c71d041ab86a90d2e0b142b040738d3e1cfc35487410c26185430c92391712473c17682eb265a01ca12fc00117b62be45f68b3e823b163c08e425d8c2618648fe83f122ed096e000847908f6308a11dc73905aa0bf4100400380021f3c3e88ff7104e08ec1ae800317164ac454b425985ae080212ac39701f5092e17f877e848f09cc33d4241969a2d745498a6116f104765b8811d161d08fe12d825516f508e634f86970a2a1c7208cc11916b2046c58741198232049458b42378ee602e2118c70d2149065636390c4832306440ca82c11b39066e007800d051221320cccd8b033233820cac19b032a362a0c8ce5b1ba2064470d422b9ed63fbc1168017088d089e2d68938844b0084002406f80de3b843828eb2843f2a2c4cd410184f2040210ed26d0cde14b492385990b19086e3cf820b80461e02103c4611421081634e8a9483ff081c92d4101821204041d541f59352285c504874913e507ce2ce802e83e319ac78441ef8976284a0f5d2471eb218ea0b3c02b0a0d058e0b3816283d309f43c7918683cb1b1c49f41e18a4e14844fc41dfa3ca1df20e8c6dd03a1074e84f8f470b1249ba0e8c7630bb61de20e2c31b06a9070612386710c95))))) (q (q (q (ReplayFast.packedGroup 6 0x442640cd80023e32060c0011eed02f60008f348173000480b40b18002132a056c0010971027e00086408133000494840978002423a04ac00122c1024e000918a811700042a8407d8002435a03ac001119d01ce00080c080bf00047a2405d80021ac202cc0010e89015e36591c08053044c088800d0052020a023c0471409014e363871a809f28bc2f48920809b1114472403f8002027c027403b880626c200fc0df003e05941118d8c8073068c0b24031806200e40d781a3036e335a01cc031020a37ec0d58cfa806300e401d80311be900ee0cb81a119c500e60828e66806b087c5a340278282048a010c755019d007e0cb80fc800f0c1c02f40058de60702001c7530a99000600085d10006110a000c00100061a7c3d6845280030084039800502fe06140b88183004e43fc9b782cb0e820d5497f86970f3e43fc05682ff0006000409681fd233615842308007022a2f245c080b917c5001601a802100e60bfc0018005244a4b8a002c03500424dbc3a0835500e60bfc000869700764bfc3cf803f0df6001416580950ac200e404c8b8117c608dc5e04005806a008434b803b0f3e01cc17f801f00ea000c0bb800500a6022a01dc03500e60084001873f0e821ce40c58179009a174c2e8817d0a0600ea026c179031600d4010936f0e820d5403980030e7e1ce402e83f90cfe016402685cf00ad01760108307007d0166001802100e60bfc9718035804200d43b3805d069a016202ec021006a017403e8147126200fa03ed10700b1017601080350c2618645c48058806b00840c4818b02f200d41fa805c806b000c34f80350f5e114a039c69700fa1e7c039408b80061d049b7835316fe057c0f7407d800210b4353869722c601cc2e880010c26035a039c02100e6000c34f86970e2e081a039c003261d017611d80030e821ce41d6924f04020b5c1c5405984ea000c3a090e71196114a02bc503180a014e2bc8798809b000c39c909d04b100ee84e8c04804300840c48767004205fc0108003244a008401d92ff009a1aa434b8187059205cc00187410c2618648bb920d26860d442b080d080770624010c0530d2e1e7c029803b0006000439f87410e72184c0c581790ba617442d0909d0042301402c85030125014e026803b0006184c30a86790cfa00ac8b590570b9e000c11c926308a5013634b869f0e3200fe00182068077000c0af8442806b09d4001873f0e821ce487082d7180900961f181b88007000c01a803f027615a401d800302fe009430c874106a6184c0c18ba904662dfc97f803f027600d405586970f3e1dfc99e8519023e498c2b086970f3e18643098ba904662e9c5c0865f153d00fe3c0803b800600d405580250d3e1a5c09c84cf11721e7c38c869f04aa07f201ac02525fe000c01a803b0a2e1dfc45c80028077000c0bf8183007e186435486970592184c3a08353046600ec3cf8560807f1aa434b82c902b61d043bd92fb03ee11d401f4035806a1e0201dc74106a62ea40ad8001085a2e9c57c8b81153e4c1c04b8bc0806b1df43fa8002804f1ce40e381c3040100960c28002800b4bfc9b78b7f0e820d540038119070a18ac99c805b108615847ce8b5d15f22cfc3fc86648007001401280032676009c01a874106a60d4409b8fd2806b0014012877f05fe4cec34b8003000210b435380352392131c99f9193026201740bb862a806b00148838025004e000c01d859f026e2dfc01a403b800a009401b933a804b000c002813d0ad200ec000842d0c72000c3bd869f0d2e1c5c01d8173069a009c00282750d4e1aa40c382cb004a03848688bcc804b009c01d834d0006156434b879f030e0b2c2ea877b0d3e1c5c354874102e60f6409e800501da0ac4965849501ca0094079822717ad00ee01d8027000a051c1828086807701340029107004e1a5c3cf803a809b000c002813d004e441c02982ca800b009c02b86a90d2e001402684bf05921d0430986190f3e1dfc8bb83510075015e001804d0ef6009c35486970d3e1c643cf813d0caa015c1d380fb1fa214a202bc005009a12fc001877b004e1aa434b82c903ee184c1b180bd0f3e4bfc2b0404d804e1d0402b804d06a21a7c30986970c2a1c74123877e80af009c02686a90d2e1e7c3bf91fd058a00ea026c0030ef611d497d8a10806b00043098982800b1aa434b8027000a00d43bf834d058a1e7c3a0861302e6061c1ec8363023a02f201ac005004e1a5c3cf80030ef600d201dc61313022854506887f12bd00d600086a90e82184c34b86190ab205cc1ec8187059245dc1a8856117022e9c54f829d0199001601d80030efe04f400286550d2e1a7c38c80270f3e000421686a90c26185430b8387059207dc1b180bd009a1504923846b00ea00d4244811c809b186430b85d502ae063201dc02700061d043bd835323fa2dfc4c04005800a11d43bf869f0d2e1c7401386a90e8200ec16481f7007f0d5c058403b8006001423a869f0d2e1c7401f8599007500fe00180050efe04f401f8271042e07da01fc03f0006001423a869f0d2e1c74013879f0d521d0430982c506ae05dc8a683d9092a171c5138a6f14b229ec5328561009a28f201fc00508ea1a7c34b871d0075001634f86970e3a009c3cf8003000210b43a086130ef60d4c03e8b7f13062614923800501f500ee02b8a4e804f) (ReplayFast.packedGroup 6 0x61c91f832f04fa00e44fe87570a4228344f98a11091e1ae41ca8567141d00e608088588047285c02f8317030e1a3c2e980390eaa057c13e80230d7e279408089fd00a227b2080c02113f900e60c3832f010a2832011c18702f2073c01c802315fe19b2011c7550c1e017c13e81871e620f742e98179039e285c1db8039065e25dc01181e113d20e6401089a280473cc43648023043604043be417d874605f202fc9cb07de0f5a01cc05f0072055a042c5d30109055e0ab89ca8073285c0c3923f065e0c5c41d85ab007218040af827d038229145088a03141e1ae429385d313d2122c1ca87570551070633982a70109057e91f895e8073061c1db86cf007248fc197879f084602140af41398cd619348e58f6a810b48fc79886730ba204e4011802d045500e601c805f8bae48fc2e889fd12be174c2e58a0d0432081201cc32f030e246c2eb923f02ae092c50b803900be283c4a388fd109617444e3889d12b1017e503866b0de23dac30491cb010a070201cc187247e0cbc01c805f141e281c33586f11ed618248e580858aee193202fc039142e092c0ab85d7247e1e443088761128e23fc47e884b04a6017c18980848073094c197923f0072285c12581570bae061c0e08a0f0c221d844a388ff11fa212c12a83171395095691f80858e6202120e0d1cb234a0b6c0e040398a82285c12581570bae061c7b5926b0cd600e4507923f0c221d844a388ff11fa1cc442580858b96021201cc7910626174c01c42538b961812125c1570ffe285a123c6110dc22312042c085139101263768048847f05b48a641818802050c0c0421f8f12121c77d90c68363061c2304107849a417a013c027020e06c467440d9827a1dec2d340218c1e10d424586bd04fa14843c780d9043200844588f330f4e1f32064cf190b32087c2fe819b0191081650689e91e662822073c31d005e039c10283d90dda1c7436591bb0f2e01648d3823681cf08fc0738036847f0c748d3831d06a646ec22983a9006d00be8dd9071005d02fe5b980cc805f114c01780bb8752039c822402f847e02fc11f831d0f2e00bc5fe8fe301a2016429b80bb0f2e05643be812b2326143c251402f805e3c6405d8f31063a1e5c81b815d0baa093402c402f805e0c743cb850f047a09062dc8058847b180411e87e6847f0c7411f835306ae04f47dd82711fa2090485a877b0d4a13b419f4241863a08fc1a9813d0f2e16a404b85a6847f0a340b9887c8477464c38f4239923606be2218a1313b212d450b41a9835206d40db81af198100e601c844c846f16fc12685d48407098412b8e9683b31e4c0ec40e58a8a014c10180e510a908ce29d842a825b1b04245812c81db4a04076406d8e7a01b2006c3f1001908063cb820084631e34516422786b219cc3bf42238c0a007e00f891a844304cc48d40c98bf21e4c064821c843f1e4c04b87e706e21e02053c0a7005d06b650185e9142d041e08381a9843e06b40d48ccc843f338c0d98d8c819303245a34217942e100420189cb218226a2076c0650b163d5c076421582a23f0a076c30705064b4a00cc0ed10820a3486086ed080a125c0aa90dd0031000e10c80d90c4a22dc0a08879111a000a108d1af20c10806299832b00b103ce24880f283ff178c48d40538ce6014a06fc66f2652037a0fbc50f010d07be8c9850f00f60ccc61280de833703ac0cd409f8a9e427a02dc28520690036008800d00b6465a039c073013e0632030c0610a2907a61418307082202047e541df88aa19bc1dc877f0aee00b478b82b2801f1b3444086770cde003a048c2050d121a92044c0891ca2024464041db9ee2025202ec6cb017a10a402e41b1836236420cec19d19e50766374805c838322ac0e041cf830a3cc20bcc1791e61071e1f088e083871bb406f41c18c0e3dec30241b9884a41020d5c54700b1006e329801a81eb119480e40018d9a1e5400080f48337156407481df0f01045608a906e832f028c0fe41118222020a0c8c27d08020f7c34141878ba2110a0bec0230f0504161b6876f0ad9003e18382830f2602e425a87e71e321ba438e810509ae14a41278017001e07fc03284a28127024c089417b90a21f2c2d94165a16a465484f415f8bf605940af85f10bfa175c0bd817d141a03ec50985d313d2264c154417d8be228220bdca0902f603ec36792da82f728440bd892701f505ee4c08a13062e27cc4af848f04fa1ae40bd85d101f505ee4fe85670a421d5c1ca8a0e82cb17f450b415f82be17449624161891e1b0c0f488eb05bd036e33487dd2396036a0afc76d0bfa114a0adc5350c7a37da0abc3ef1e3d052e0e78f4681ff0c6c84f80ff0b45037e10282ec807340ac4cc401f81be00e400f404f873e013c1cf85810bb6178c48f404980921c720a4c3e92089051e0a1874f062e0f843cd853f11d61a44848413f8c1e1af422541398ce615140a482210455013e2c0804e825f0b9c08240a181423d0201ad26d168e09e401a412d82861c9a000c001033504ae000870a824f000411840f5800203d2091c001027d029600080a4823f0004855406d800201b2024c0010091046600090f8822b00041bf411180021592082c0010b05032600080c881fb00043b840f3800221c2076c001214103960008210811f000404740e1800204aa06ec0012515034600090a6819f)) (q (ReplayFast.packedGroup 6 0x2842007c00f142107be0f78a1080a7014c50840df81be28420efc1df142107a60f48a1081db03b4508405d80ba2842000c001142106ee0dd8a1084eb3e3c50841c383862842139d1511421015e02b8a1082db05b4508412b82562842093c127142103160628a1083cb0794508419f833e2842138c3b9142109be9568a10822f045c508412382462842038c071142102960528a10806f00dc5084007800e2842136c935142109ae83f8a1084cf12b450842658c422842131c56b142109862768a1084bf1a94508425da326284212dc455142109662848a1084af24c4508424b854e2842121d08b142108ce2c58a10819b033450842258902284210fd275142102f605e8a10817302e450840b18162284210ed095142108565638a1084232d3c508420b96ce2842101c787142107ee56b8a1083d7141450841e39e3228420e9c673142107363378a10838f0c2c50841b58e2a28420cec70f142106563768a1083131bac508416f8dd228420b4c6cd1421058e3658a1082a31b1c5084147860e2842094c50f142104562858a10818f0c8c06341138626225c90d82108223044c83281ea81b7050c06d410f836a0672026c3f100990116941804481770fa405d40ff893e08ca06dc72507821a1c8bd407980f2070202ec73b00b900fe01f811081b3443407b40cf8286051c1f083170d0e1a141e18fbf21c902ae1ff81c6813f171c0b4401f83c6007a048c11520c901b62e7925080ab04940948e72808b054402a840b07ae443c10a804500da06140c486ed0f5e017c07d809114da2cbc0874091841649b410e8b2f23c901b68878151081645d414680550f2e47640678efd0e220c24595805e808b0f5c827910f042a0544858840b22ea01142e380430381011620586ed051a065406d86c7118e058c066806d008a0bca042c69d0d2a090a037cea91abe371c75b8e9704060cdc2194051827601bc04280ab1f76219c02880911f1d02661358058810b0214028871f01522212028c05100de4132042c77b00de021446e8fbd02dd02163bd806f0fce017a037c13b00de017c0e98793010a02642d4821f039a03f406c40998dd21c7c38b889122023eb4897408580de017c0e986e9013202ac3448fbb01fd01be037809f0ef622e4042871f0495021609d806f013e22e443380850122095a042c05111f63f12037c77b015602a438f805100de0894508406f810a02a4055877b00de029e38f8a108133498c81d4085814e0264042808700bd029e04c809f027645940fe409983f6021405380a9014645043bd825924fe253c3c983dd04b60264161811c84b715c42a781ec84b302ac054871f00a1029e054886f07420dc41bb903b2096196404b408587ba073404280ab0152029a042c13b04b215bc04283ac84b304ec0fe83dd07aa02da053c1670e3e02dc2048050810b04ec0fe83dd04b2021405383a3125d029e0538647072e014212cc13b03fa0f741eb42579f1e21bc19f42558a3e2382024c50b00910666145828f035503de26680f70331094e10381c084973cfc02840498f263c643f386cb0622012211bc5c713f908c61878fe0809b03ac2988533009a3e0a115c15d01f50436086808281ff2f6428a4075863601d407f421f84f2412210dc467038108661f480e682fb19cc0be4207941a2604108895e836708ec2d340a78586447418680a6833b06cc0ce42058476464c2b7878483e3017c3c381d283571e5429e81aa83c3170431e4003800608da01dc003007501a60018068808f000c023411d800604720e9c003040d02de00180b683a3000c25441cf80062d7a0e4c00314e107060018a148323000c5334187800626ea0bcc003132905d60018a7682cb000c540415f800627820abc00314b504e60018a288233000c51f410180060fe207dc0030ba903d6001897481ab059c28a40cb8c22087a04fc1c91e4500261d0800901d6027c1a78164813f0e841f889908033085400c40858006158202fc00308a5014600180fa807303fc04f811e8007057c15485d31076014401c8a030a82110c001923f0f22047c1d092db07ea2b7436780ca80a3000c4f4803907ea3cc45018a1100be05d49318f1f13e628342f0805080bf26a42a0844307ea3cc450886c50a42172c50b86dd0eca017c4e5803d04fa07d404282310ea64b72042c60f0c22283407a8a0e80bf4914841815107f607fc3bc405191d2229c43b843501aa3cca01cc0030072110c00e86608073172c50480030ba627a429383f51e62284400e89fd0072285c3b1893703a2176c45283fb10f60fac0e9803c8073000c1fa8f31142200744fe85d313d2172c50481750bba264c96e400380062602011c131023100867e6815d0b7623b2004c3f12145000e2e881870042174c91f832f02ea257c4f489fd0d8a172c5048003141a02140118f1f1422283c1f786110db6272c13e8f648007172c50481870042174c4f4923f12be002410c80030c4a0fbc0a189ca8043172c2e9815f0072285c010891b1412178c4f48a0d04323ccc1544039a47e257c2e980391075008e367802280731744010891b142e178c4f489fd0a4206440ab402382724ae40f84021907617444fe80390046285c02f923f12be284435c8859247e257c13e85210eae0c5c0c3832f0042122c5068395148a283a01cd23f12be008c50b805f062e) (ReplayFast.packedGroup 6 0x1e5c011891b043201ac16b808f014e099c32881cd008e0194103404180361e5c0aa83d1014a0b5c7a080a105c603e4133802b03f611b402040a58796006c3cb8023123605c410c821b0265025600d803680bb00dc0534059803608f403487970046246c013805902e2026a02cc0690f2e008c00d823d004e019414680a11e86421405382670ca2094a01fc0691236006c01f8cf50c163c5c0f6808b112604c40868030807f01a401f840520a500fe07d8069003608f40f68f170f2e00fc0aa83d1079e006c3cb819500ba016201fc91b01f601ac0b182e705c600fa045c01f1e82038a039ca170382280c4c0892d141101a600d804480cb006c022801b0115016e3d4865120b6426a00ec1e70b25006e00e8a090b92006a00ec0f7003a27cc00d85cf00b6070435a80650166246a032c1d10382016c35a89fd112a220a02dc05b077a070202dc1c103a202d41ee87930036019436b805b096a1bdc84c81db060a46647918072803b02940e0891b028601a400e87b7076e27f450b86f5012a257c08e8a47115e175c1fd87b2812b07043db8a170dea1e4c00d8491012901a648d81c11302033c00d85cf13f9006e0e089e903a201a400e801b01ee02d408182491302246c0a18751032641ac2eb88eb11423c440d283fb24cd040e0e88069003a070407b80b5003627a4081891b130227cc3a88fa917dd040e0a189f30bc2064c4c040f783a2035e7bc89ca8037006c504406981f6006e0e888390b8e27a40e089fd03a241347bc83fb1396006c863872300d223ca00dc9e90b8e132415281d11ef2272c0e089fd09fa121c36f878901ee113450680d7027e006c1dd8a0f1c4a16f481440f793d2171c0e88f79038202dc08e81b10f2a27f482081a701ee3ab42168a0f00b24af44178313140648d443a406993d2171c0e88f79139641341fd81c113fa121c36f88770f8220bc4af842d01ae41048e288cb016e280c8fd89a8807701a406e803a8203041c0759229074214ac0e240ff82a617d40818426810f0fc404340f79da606e204fc17700d5022e0a383ed0f2e02e42608381050e022c04f826104ed021e1418169028e0b141149033001a08c40f98087049e08cc13b841903ba075c86f4087839a021c3c140e7942e100c4d440df83aa052a06cc151089103560e781648167228c4fe404983c617fc2fc8048813302cc04c824924c6012447d85d72512061c12189b71236050c3a680d504d226ca06ac3e3001e254a059c24924c6012447d85d72512288c0ab891b209a0fec09683e3001e256a057c03703dd026629382491236050c47d85d7209a0fec18c85b7107a223c85991a310c501de2ee81430a4e1d7418c868d01e20ff42db883d111e0412016c1e30b7a01dc0168781013101de46580768133171c22140778b923de42e3844303c617bc2fb85f3005a171c3c98cf5048602cc0ef81bd03c21df4226846d038e03fc0cc812b00ee21bc0e185b9013101de01681e30bde17dc2f98cf501661df40f087930b8e090c22681df08da03fc0cc812b017206f40e391b71236035403b811d015d01de0cc823f05c601dc0c681ab0a8e0d2c10640af81ee062c05740d5868e0902059d1b701aa059c0b68f23040a04d406c40998f26077c04c87808137039c059402d8b92171c0b792850b424a2413c8f170f261454465809b014e00b480f8f4100b2070c10480de805b171c0b792851e2e168494485150136029c32881b3026e4b2c0f1827919ea232c3e1816d081a090c1fd922f005a16243c980d9044e0f742dc80590626040451189fd14ae44640ab4101919627f408089d7144a25a409c87530049040628f89cb02d626dc8fd81c881b3246c05b810101b2063204dccf503c61e4c167809b0b76049a04dc16f0b8e4a1404d85a0804f009c48d410b89ba023a013c01f0216009a090c8ef09de099445d411b9e461e02087cabb04e5042e3d8809d245e3c8c3c0805e818f007c06383da81f32dcc03840e78346043c66681a11b3d009e0d4802681c7246c4998605016702cc071409f82d202fc0b6408b9ef2017a020cf4100820b8c0b68f1701f2027c07383cf046a022c1068484813f010404f40f98796027a02ac055076a395a059c8090165029612481d08007000c47d81d080ff02442ae400380fe246c124812900060e8c02f400380fe246c205807f1236092407c868912ee06d487b8189022a02941d681eb029a0cb400140f980fe246c07c80a50efa0eb207cc129027a3eec433825f0679029603f891b049207dc02f407f80fe07dc0f1805e80ff046c0c7811502160eb447d81eb00fe01ac170800300d501fe08d818f075a23ec20c82e3031207ac091821d051a136405291c301f201fc08a812f09ba048446d80fb04021df4092c9df090904861d681eb05c2000e0018058823704a41d188fb00bd024612680fa80ab049408d805502422ddc6d480911a8d04be0ce812e8347043c0d181b7198500860b4802101990a261f890b4850b058c079801881570c54055423f847e2842022c045142101260248a1083ef07dc508417d82fa2842102c205142106ce0d98a108433086450842318462284200cc019142108f611e8a1084f320ac508402f805e2842064c0c9142107660ec8a1084ef0cfc50840e781ce284211dc23b142102fe05f8a1081cb03945084227844e))) (q (q (ReplayFast.packedGroup 6 0x85407f89fd12be04747e38a0f13e609f404680ca8003003c0a9818f0472056c000841100e9000629c89cb13520c6411b800d142e003c0a9801b02b6280c3b185c90a72272c0e0874f04aa0f7408e8257000201840b6400f801a14e44e58a170382006c48d84010b8e110c4fe874f001e03840688087062600944af400f801a171c4fe84430a72272c50b891b08021e540e0801b032a06b4008811f0012085429d811d141e06644a380bd11fa003c4f44011801a171c4fe8a030a3e285c3b1891b035a07043a784430a72272c20087950f12006c4d4841901e20c647a88a0f04c6024c4478b1b11ad00060a985f50001003e3e490c6801303840044005801a232413583c88007003450b8a091426003c0e0801300ca246c001821b041e0034509800f002601944fe821b00e60042001c00d0026001430283e9017600bc0fe8891013a045c00140138026246c50489cb0802050c501814503020fcc4d489810e5e002408e400f9426003c4fe80130382246c00a801900ca086c00b4019923602dc00bc20f1411005648d82191412083c29085e307ba04744e5826d0802050c4548a0d0e5a26a4458805a8027003450b400f801a284c4e0800f002a004c50b40158b9e26a400680eb05120402009c00d1236003c00980b7002a00ec0c8815f01aa1cbc7da890304e2251c0ba40159236003c0098a090bc6272c20080da802703744d4400f8a5a003c3cb8065015a025c4af81c11302082c0898a0c801f272c48d800f141100462e789e8801f00340a185cf13d2285c2f180ee801b006c007800d0022284a006c00d002a26a2006c01b005a282425a891b001a01dc4e581c10e8e003425a891b0bba005c032821b0e42004c4f440178382006c0168a090e8e12d448d800d0eba006c00a89a90d1a08644e54015896a00342af801b005a104c95581e2801b280c9318a030eda07c400b801b0232280c007801502f214b4056815f1236006413d827d01ea05a41f8801b0462051c3c9800f012e0c7c19081d91ee20034162859b0065006600d802d0322003c29680ad02be050c3c980fd030e0ff404b831302f6234a00bc76d140606bc48d8747002a006c3c9898124c6005c4af801307e2051c14180b9046214540384017801e14b405689cb0f2603f44d483fd012e0c4c01240159406070406b83e10eda006c01681f122da33d448d8a090bc20fec06d401181920042006c01b02d2003c0168793028e02e40068dd5009a417a009c5cf001f070400d802d0886004c465800e8027232c00d8cf5081a26a408e89cb0036110c0088203123633d41fd81e30bae036c00d84430022080c48d89fd0e9e00b44b2896e802333d420b801b03c6090c209802d1236180c4d4840d001e272c04c819114c625bc3a689648007018c032801b047a078c499800300263c8c051818502e2460c8438010800702a40014013803608f40f1817f1266018c0a48065030a05c40c19183002308b401440038006046c002c01b000a03ec00880190026006c00281e301f600444fe891b01ce006c0f18a5303e9004e00289fd00ca006c30186050486012410c80788023058c07940059236019400d8005047a004c011900704b6173c00a8011229a027a008c01b000a08f400f80130046401c12d85cf002a246c008806b02b2375400d80cd02a2246c03583cb0b9e088401380170891009e00d80cd02a201ac1e583cf00ca441410d401580fa044400a8b9d01b20332008c01b003e0194002823d03c6013c0ca82d70f2e008c04780530b9e11240088017010600ac1178027079600a6180895e804f006c0328005047a078c011855b0b9e27a4843806d07ba01ca011c01b000a08f4001801300fa066c2ae401f803600140018037047a078c011900704b6246c03e80290136007c045828d1e8600ac13a8027049d00a648d8029080e00c201bc01b000a08f4009c1e3049900160018f790c0a004c0028023849a01f401f855c800b004c0028f790c0a006c0118036807f41940b9801e806f1e5c2e78037043200fa01bc0c702b200da01fc1890d5e03940874037804e031c0aa8f7d076209ca013c291065241d2011cf790499004e0028f790c0a006c009807b038e045a009c405000a3de4302801b0f2e0a34058801b0312000c10c81e504e2081409080e900fd00167bc801b022a27a40328219043601ca001c797003600fc0c4800319ea01a4009859f00461814112802702aa056400280e3006e010405f8fd109d62dcc10e80850249010600d807b0475001600d8004802701a40f68069000600fc00d801319ea1e5c30282250455004e03480030036004c8609052802733d4111400380d2000a002d19b11224abc08b4003808e00fc00d804b03c624cc08a81290082246c0c4876d00ca1e5c07d85410b3e156480c85570046097404a8251000a000c033805501120144171810b00260f2c037900b00b211f42388ef080b33b7c76c80d31ae5004e0df8013201611dc23e8ee880a31e5c011891b014a01aa025c01b007e06243cb804703c6089407d80910b3e01f4057805c808f3de43024041807e019409d8051233605fc0a488910036029c328818903ca094a01fc065003601a401f859f047a016402080471122065c8cd92af014e01c40e6846d009608040c2855723061212023c06500d2006c11e80590082) (ReplayFast.packedGroup 4 0x3b40be860103f219b2002c00d0036285c00489cb080208e448d803d07f6000450481c1032a05040a7814d000a051c0f490970b26072c7a38981016e064c4f480c501d9001600680091396257c13e811d028200f400d8a17080208e448d8001141207040ca800b07863ed439288f7003a0012005c00d0002282400489cb007a006c50b84010472085450786110dc2050408e81c112be1b0c13e800b12361cd418b83931302123c06f826f13e5002e4f4848b0e560e4a004c00d07f600045048a170382006c03280452196086c48d81ff1302085c0738141050a064c4f44001801a285c004891b0002100410b815d13950006000801b032a171c22189fd001e002c01085c9051a01e40a881d301820962007c00d142e006c3b2876113520854507400b801a000450b89cb0382171c221800912361e5400d819504d6002c37189f30936172405c8042801700044c089cb062e02dc0e087510eb623f2004c00d000226042d58a170382006c0c780450b92272c4f48009135200f411b87650d821d4406180ab11861494291828104fe002a004c0011302006c02289cb062e054c2e489e9016e063c11c81c10b8e08544fe8693141e431c9618a02800300343ca8a170382006c29c89cb001e063c0a982390b92056c4f486c1000200f42e3811f0012)) (q (ReplayFast.packedGroup 3 0x28244f9848f0b2600140078a17042623f47ba8eff13fa23fc41f801b03d61db4001926d012e16642968651039a0c4c507838d117a04244d44005801a00244e5800512be070401e801b142e100411c8215141e0004504819504d628343a6800702c227ca003c00d001200f400d8a171396100411c819504d628340f58007000a257c13e811d12360fec0cf81e700722602003c00d0012272c002895f04fa0704361811d007a006c50b8401047208545078001141206544f4824711e623241358a0c800b0034002801b142e00244e584010472246c01e83fb000207a4003800b0a2a05b2005c00d0466091400381e9043e) (q (ReplayFast.packedGroup 2 0x9ac506874d082a257c10881bb006a27f2002c00d001227a4000801b001e00145048a170a4e176c78d88a50f9621ec480894704c6283a004c00d0002006c3b68003000e02040028a17032a124408a824b00ae19444738a0e800f0034000800f000a282450b89f3042623f47ba80070bb2280a003c00d0002) (ReplayFast.packedGroup 1 0xd00be00340008a09142e070400d81950eda000c02289cb000e00244f4848b000a280c0f385fb1352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31097 : (runProg 6 (evenMask 217) (s31097,get4 s31097 0) p31097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h96 h100 h110 h112 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4441 u32 32) u48 48) u96 96) u112 112)
  have u66 := (R (R (R (R Z4442 u32 32) u48 48) u96 96) u112 112)
  have u3 := (R (R (R (R Z4443 u32 32) u48 48) u96 96) u112 112)
  have u67 := (R (R (R (R Z4444 u32 32) u48 48) u96 96) u112 112)
  have good : Claims4 f s31097 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5612 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1569,Z6606,Z1569,Z1569⟩,⟨(R Z2448 u112 112),Z7314,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3691,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u53 Z1043 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z6790,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2718 u100 100),Z7509,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z526,Z3885,Z526,Z526⟩,⟨(R Z1208 u32 32),Z6146,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2042,Z6949,Z2042,Z2042⟩,(R u64 Z2874 64)⟩,⟨⟨(R u78 Z692 78),(R (R (R (R Z5345 u32 32) u48 48) u96 96) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1381,Z6362,Z1381,Z1381⟩,⟨(R Z2236 u123 123),Z7173,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3498,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z894,(R (R Z5656 u48 48) u112 112),Z894,Z894⟩,⟨(R u65 Z1689 65),Z6648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z7367,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z367 68),Z3733,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1093,Z5994,Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z6842,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z7599,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z5004,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),Z6209,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z7020,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2911 u128 128)⟩,⟨⟨Z714,(R (R Z5432 u32 32) u96 96),Z714,Z714⟩,⟨Z1424,Z6438,Z1424,Z1424⟩,⟨(R (R Z2289 u100 100) u112 112),Z7194,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3581,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z942 u3 3) u23 23),(R (R Z5737 u48 48) u112 112),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1744,Z6721,Z1744,Z1744⟩,⟨Z2645,Z7421,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3791,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1121,Z6042,Z1121,Z1121⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z7665,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨Z1313,Z6262,Z1313,Z1313⟩,⟨Z2136,Z7070,Z2136,Z2136⟩,(R u121 Z2943 121)⟩,⟨⟨Z737,Z5500,Z737,Z737⟩,⟨Z1471,Z6494,Z1471,Z1471⟩,⟨Z2332,Z7231,Z2332,Z2332⟩,Z3317⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3637,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u4 Z987 4),Z5804,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,Z6758,Z1803,Z1803⟩,⟨Z2681,Z7450,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z472 78),Z3854,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1169 87),Z6084,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2012,Z6922,Z2012,Z2012⟩,⟨(R u53 Z2817 53),Z7757,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z638,(R (R Z5121 u32 32) u96 96),Z638,Z638⟩,⟨Z1347,Z6314,Z1347,Z1347⟩,⟨Z2194,Z7116,Z2194,Z2194⟩,(R u57 Z3010 57)⟩,⟨⟨Z753,(R (R Z5570 u48 48) u112 112),Z753,Z753⟩,⟨Z1507,Z6561,Z1507,Z1507⟩,⟨Z2416,Z7266,Z2416,Z2416⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5625 u32 32) u48 48) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1592,Z6612,Z1592,Z1592⟩,⟨(R Z2452 u112 112),Z7333,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3710,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),Z5954,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1877 53),Z6803,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),Z7528,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z538,Z4907,Z538,Z538⟩,⟨(R u87 Z1215 87),Z6162,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2056 u48 48),Z6975,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5351 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1392 u123 123),Z6376,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2242,Z7177,Z2242,Z2242⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z901,(R (R Z5691 u48 48) u112 112),Z901,Z901⟩,⟨(R u65 Z1703 65),Z6664,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z7377,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z377 68),Z3739,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1103,Z6004,Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z6857,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),Z7640,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5014 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1279 121),Z6214,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z7042,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2919 57)⟩,⟨⟨Z718,(R (R (R (R Z5436 u32 32) u48 48) u96 96) u112 112),Z718,Z718⟩,⟨Z1436,Z6455,Z1436,Z1436⟩,⟨(R (R Z2294 u100 100) u112 112),Z7199,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3589,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z954 87),(R (R Z5761 u48 48) u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6733,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2660 u123 123),Z7426,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z3803,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1126,Z6050,Z1126,Z1126⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,⟨(R u117 Z2781 117),Z7676,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z621 u14 14),Z5083,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1319,Z6282,Z1319,Z1319⟩,⟨Z2156,Z7080,Z2156,Z2156⟩,(R u57 Z2948 57)⟩,⟨⟨Z741,(R (R Z5513 u32 32) u96 96),Z741,Z741⟩,⟨Z1475,Z6514,Z1475,Z1475⟩,⟨(R u110 (R u78 Z2383 78) 110),Z7236,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3331⟩⟩,⟨⟨⟨Z281,Z3644,Z281,Z281⟩,⟨(R u68 Z1002 68),(R (R Z5822 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6766,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2693,Z7461,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z479 78),Z3868,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1176 87),Z6106,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,Z6929,Z2021,Z2021⟩,⟨(R u117 Z2834 117),Z7800,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z651,(R (R Z5131 u48 48) u112 112),Z651,Z651⟩,⟨Z1358,Z6322,Z1358,Z1358⟩,⟨Z2207,Z7135,Z2207,Z2207⟩,(R u57 Z3014 57)⟩,⟨⟨Z757,(R (R (R (R Z5591 u32 32) u48 48) u96 96) u112 112),Z757,Z757⟩,⟨(R u78 Z1532 78),Z6578,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2420,Z7290,Z2420,Z2420⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z869,(R (R (R (R Z5634 u32 32) u48 48) u96 96) u112 112),Z869,Z869⟩,⟨(R u87 Z1596 87),Z6624,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7337,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3719,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),Z5966,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z6821,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z7555,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4945 u48 48) u112 112),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1234 u96 96),Z6176,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,Z6986,Z2072,Z2072⟩,Z2898⟩,⟨⟨Z706,Z5376,Z706,Z706⟩,⟨Z1398,Z6406,Z1398,Z1398⟩,⟨(R Z2265 u48 48),Z7185,(R Z2265 u48 48),(R Z2265 u48 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨Z175,Z3548,Z175,Z175⟩,⟨(R Z914 u66 66),(R (R Z5718 u48 48) u112 112),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1723,Z6680,Z1723,Z1723⟩,⟨(R Z2608 u122 122),Z7395,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z387,Z3775,Z387,Z387⟩,⟨Z1113,Z6012,Z1113,Z1113⟩,⟨Z1954,Z6881,Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z7645,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z581 68),Z5028,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1291,Z6226,Z1291,Z1291⟩,⟨(R u121 Z2117 121),Z7051,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2926 57)⟩,⟨⟨Z722,(R (R Z5441 u32 32) u96 96),Z722,Z722⟩,⟨Z1444,Z6470,Z1444,Z1444⟩,⟨(R Z2318 u46 46),Z7209,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3595,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z970,(R (R Z5773 u48 48) u112 112),Z970,Z970⟩,⟨Z1770,Z6742,Z1770,Z1770⟩,⟨Z2666,Z7431,Z2666,Z2666⟩⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,⟨(R u87 Z1158 87),Z6064,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1995,Z6911,Z1995,Z1995⟩,⟨(R u117 Z2785 117),Z7699,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5089 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1336 u122 122),Z6298,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2164,Z7105,Z2164,Z2164⟩,(R u57 Z2953 57)⟩,⟨⟨Z745,(R (R Z5518 u32 32) u96 96),Z745,Z745⟩,⟨Z1487,Z6528,Z1487,Z1487⟩,⟨(R u110 (R u78 Z2393 78) 110),Z7248,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u23 23),Z3651,(R (R Z304 u3 3) u23 23),(R (R Z304 u3 3) u23 23)⟩,⟨(R u68 Z1010 68),(R (R Z5841 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z6773,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,Z7477,Z2701,Z2701⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨(R u87 Z1180 87),Z6118,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2025,Z6936,Z2025,Z2025⟩,⟨(R u117 Z2844 117),Z7830,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5172 u48 48) u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1368,Z6330,Z1368,Z1368⟩,⟨Z2216,Z7146,Z2216,Z2216⟩,(R u64 Z3069 64)⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R Z5598 u32 32) u96 96),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u78 Z1543 78),Z6584,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2440,Z7296,Z2440,Z2440⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3489,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z882,(R (R Z5638 u32 32) u96 96),Z882,Z882⟩,⟨(R Z1602 u96 96),Z6636,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7351,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3726,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1082,Z5978,Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z6826,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z7576,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4977,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1248 57),Z6194,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6999,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R Z2907 u128 128)⟩,⟨⟨Z710,Z5420,Z710,Z710⟩,⟨Z1418,Z6422,Z1418,Z1418⟩,⟨Z2271,Z7190,Z2271,Z2271⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3568,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z926,Z5731,Z926,Z926⟩,⟨(R Z1735 u2 2),Z6716,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2623,Z7405,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),Z3784,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1117,Z6030,Z1117,Z1117⟩,⟨Z1962,Z6889,Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z7650,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5038 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1302,Z6242,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z7061,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z733,(R (R Z5490 u48 48) u112 112),Z733,Z733⟩,⟨Z1450,Z6482,Z1450,Z1450⟩,⟨(R u110 Z2322 110),Z7227,(R u110 Z2322 110),(R u110 Z2322 110)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u78 Z256 78),Z3625,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u4 Z980 4),(R (R Z5798 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u3 3),Z6752,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2671,Z7442,Z2671,Z2671⟩⟩,⟨⟨(R (R Z462 u2 2) u14 14),Z3837,(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨(R u87 Z1164 87),Z6074,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2007,Z6918,Z2007,Z2007⟩,⟨Z2805,Z7709,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5117 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1340 u122 122),Z6306,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u110 Z2175 110),Z7111,(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u57 Z3000 57)⟩,⟨⟨Z749,Z5556,Z749,Z749⟩,⟨Z1498,Z6549,Z1498,Z1498⟩,⟨Z2412,Z7259,Z2412,Z2412⟩,Z3359⟩⟩,⟨⟨⟨(R u87 Z315 87),Z3677,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u68 Z1016 68),(R (R Z5847 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z6781,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u100 100),Z7502,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z518 u3 3),Z3880,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1198,Z6130,Z1198,Z1198⟩,⟨Z2029,Z6941,Z2029,Z2029⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z5322,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1373,Z6342,Z1373,Z1373⟩,⟨Z2222,Z7156,Z2222,Z2222⟩,Z3076⟩,⟨⟨(R u78 Z785 78),(R (R Z5608 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1548 u96 96),Z6594,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2444,Z7301,Z2444,Z2444⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5618 u32 32) u48 48) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1572,Z6607,Z1572,Z1572⟩,⟨(R Z2449 u112 112),Z7326,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z329 u67 67),Z3692,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5854,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1838 4),Z6791,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z7516,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,⟨(R u87 Z1209 87),Z6148,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2052 u48 48),Z6971,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5346 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1389 u123 123),Z6366,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2238 u123 123),Z7174,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3500,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z895,(R (R Z5673 u48 48) u112 112),Z895,Z895⟩,⟨(R u65 Z1692 65),Z6654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z7368,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z371 68),Z3735,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1095,Z5998,Z1095,Z1095⟩,⟨Z1919,Z6843,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z7633,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5005 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1274 121),Z6210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z7037,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2916 57)⟩,⟨⟨Z715,(R (R Z5433 u32 32) u96 96),Z715,Z715⟩,⟨Z1429,Z6442,Z1429,Z1429⟩,⟨(R (R Z2290 u100 100) u112 112),Z7195,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R u64 Z3218 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3583,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z944 87),Z5738,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1746,Z6729,Z1746,Z1746⟩,⟨Z2646,Z7423,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,Z6044,Z1123,Z1123⟩,⟨(R u110 Z1967 110),Z6902,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2762 53),Z7667,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z615,Z5076,Z615,Z615⟩,⟨Z1315,Z6266,Z1315,Z1315⟩,⟨Z2140,Z7071,Z2140,Z2140⟩,(R u121 Z2944 121)⟩,⟨⟨Z738,(R (R Z5509 u32 32) u96 96),Z738,Z738⟩,⟨Z1472,Z6498,Z1472,Z1472⟩,⟨Z2334,Z7232,Z2334,Z2334⟩,Z3319⟩⟩,⟨⟨⟨Z270,Z3639,Z270,Z270⟩,⟨(R u4 Z989 4),(R (R Z5817 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z6762,Z1805,Z1805⟩,⟨Z2690,Z7451,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z473 78),Z3860,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u87 Z1172 87),Z6090,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2013,Z6923,Z2013,Z2013⟩,⟨(R u53 Z2818 53),Z7774,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z639,(R (R Z5122 u32 32) u96 96),Z639,Z639⟩,⟨Z1349,Z6316,Z1349,Z1349⟩,⟨Z2196,Z7122,Z2196,Z2196⟩,(R u57 Z3011 57)⟩,⟨⟨Z754,Z5572,Z754,Z754⟩,⟨Z1509,Z6562,Z1509,Z1509⟩,⟨Z2417,Z7272,Z2417,Z2417⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3441,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u65 Z854 65),(R (R Z5630 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u87 Z1593 87),Z6618,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2453,Z7334,Z2453,Z2453⟩⟩,⟨⟨(R u4 Z340 4),Z3712,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5956,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1879 53),Z6816,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z7533,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4914 u48 48) u112 112),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u87 Z1218 87),Z6164,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2059,Z6976,Z2059,Z2059⟩,Z2891⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5356 u48 48) u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R Z1393 u123 123),Z6378,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2245,Z7178,Z2245,Z2245⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3531,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z908,(R (R Z5692 u48 48) u112 112),Z908,Z908⟩,⟨Z1706,Z6665,Z1706,Z1706⟩,⟨Z2602,Z7381,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z378 68),Z3741,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1104,Z6006,Z1104,Z1104⟩,⟨(R Z1948 u46 46),Z6861,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),Z7641,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z574 68),Z5021,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1280 121),Z6216,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z7046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2920 57)⟩,⟨⟨Z719,(R (R Z5437 u32 32) u96 96),Z719,Z719⟩,⟨(R Z1441 u96 96),Z6456,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2295,Z7200,Z2295,Z2295⟩,Z3257⟩⟩,⟨⟨⟨Z225,Z3591,Z225,Z225⟩,⟨(R u87 Z956 87),(R (R Z5768 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6735,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2661 u123 123),Z7427,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z3806,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1127,Z6054,Z1127,Z1127⟩,⟨Z1982,Z6907,Z1982,Z1982⟩,⟨(R u117 Z2782 117),Z7685,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z624 u14 14),Z5084,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1325,Z6284,Z1325,Z1325⟩,⟨(R Z2157 u46 46),Z7084,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2949 57)⟩,⟨⟨Z742,(R (R (R (R Z5514 u32 32) u48 48) u96 96) u112 112),Z742,Z742⟩,⟨Z1476,Z6522,Z1476,Z1476⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7242,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3337⟩⟩,⟨⟨⟨Z290,Z3645,Z290,Z290⟩,⟨(R u68 Z1004 68),Z5823,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6767,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2694,Z7466,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z485 78),Z3873,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u87 Z1177 87),Z6110,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2022,Z6930,Z2022,Z2022⟩,⟨(R u117 Z2835 117),Z7806,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z679 78),Z5148,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1363,Z6324,Z1363,Z1363⟩,⟨Z2210,Z7139,Z2210,Z2210⟩,(R u57 Z3015 57)⟩,⟨⟨Z758,(R (R Z5592 u32 32) u96 96),Z758,Z758⟩,⟨Z1533,Z6579,Z1533,Z1533⟩,⟨Z2421,Z7293,Z2421,Z2421⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R (R (R Z5635 u32 32) u48 48) u96 96) u112 112),Z875,Z875⟩,⟨(R u87 Z1597 87),Z6630,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7340,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3721,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),Z5970,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z6822,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z7567,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z545 u67 67),Z4950,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1235,Z6182,Z1235,Z1235⟩,⟨(R (R Z2077 u100 100) u112 112),Z6990,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z2901⟩,⟨⟨Z707,(R (R Z5399 u48 48) u112 112),Z707,Z707⟩,⟨Z1409,Z6410,Z1409,Z1409⟩,⟨Z2266,Z7186,Z2266,Z2266⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3550,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z915 u66 66),Z5719,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1726,Z6682,Z1726,Z1726⟩,⟨(R Z2610 u122 122),Z7398,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z6018,Z1114,Z1114⟩,⟨(R u110 Z1955 110),Z6884,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2754 53),Z7646,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5029 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1293,Z6234,Z1293,Z1293⟩,⟨(R u121 Z2119 121),Z7053,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2927 57)⟩,⟨⟨Z723,(R (R Z5447 u48 48) u112 112),Z723,Z723⟩,⟨(R Z1445 u96 96),Z6472,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2319 u46 46),Z7215,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3596,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u4 Z973 4),(R (R Z5789 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1773,Z6746,Z1773,Z1773⟩,⟨Z2667,Z7432,Z2667,Z2667⟩⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,⟨(R u87 Z1160 87),Z6066,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1998,Z6914,Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z7700,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5095 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1337 u122 122),Z6300,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2166,Z7107,Z2166,Z2166⟩,(R u57 Z2954 57)⟩,⟨⟨Z746,(R (R Z5519 u32 32) u96 96),Z746,Z746⟩,⟨Z1495,Z6538,Z1495,Z1495⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7251,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u23 23),Z3671,(R (R Z306 u3 3) u23 23),(R (R Z306 u3 3) u23 23)⟩,⟨(R u68 Z1012 68),(R (R Z5842 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6777,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,Z7480,Z2703,Z2703⟩⟩,⟨⟨(R Z514 u3 3),Z3877,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u87 Z1181 87),Z6122,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,Z6937,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7840,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5174 u48 48) u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1369,Z6332,Z1369,Z1369⟩,⟨Z2217,Z7149,Z2217,Z2217⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R (R Z5601 u32 32) u48 48) u96 96) u112 112),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1544,Z6589,Z1544,Z1544⟩,⟨Z2441,Z7297,Z2441,Z2441⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3491,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z885 u2 2),(R (R Z5641 u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1659,Z6642,Z1659,Z1659⟩,⟨Z2560,Z7353,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z361 68),Z3727,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1087,Z5982,Z1087,Z1087⟩,⟨(R u117 Z1911 117),Z6827,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z7582,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4984 u32 32) u48 48) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1265 121),Z6197,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7003,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z2908⟩,⟨⟨Z711,Z5422,Z711,Z711⟩,⟨(R Z1419 u32 32),Z6426,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2272,Z7191,Z2272,Z2272⟩,(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3570,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z938 u3 3) u23 23),(R (R Z5733 u48 48) u112 112),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z1736 u2 2),Z6717,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2634,Z7409,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,Z6032,Z1118,Z1118⟩,⟨Z1963,Z6890,Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7658,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5040 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1305,Z6246,Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z7062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z734,(R (R Z5492 u48 48) u112 112),Z734,Z734⟩,⟨Z1455,Z6484,Z1455,Z1455⟩,⟨(R u110 Z2323 110),Z7228,(R u110 Z2323 110),(R u110 Z2323 110)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3632,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u4 Z982 4),(R (R Z5800 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1789 u3 3),Z6753,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2673,Z7444,Z2673,Z2673⟩⟩,⟨⟨(R Z464 u2 2),Z3839,(R Z464 u2 2),(R Z464 u2 2)⟩,⟨(R u87 Z1165 87),Z6078,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2008,Z6919,Z2008,Z2008⟩,⟨(R u53 Z2807 53),Z7712,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5118 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1341,Z6308,Z1341,Z1341⟩,⟨(R u110 Z2180 110),Z7112,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u57 Z3001 57)⟩,⟨⟨Z750,Z5564,Z750,Z750⟩,⟨Z1499,Z6550,Z1499,Z1499⟩,⟨Z2413,Z7262,Z2413,Z2413⟩,Z3372⟩⟩,⟨⟨⟨(R u87 Z317 87),Z3682,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1023,(R (R Z5848 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z6782,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u100 100),Z7505,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z519 u3 3),Z3881,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6138,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2030,Z6943,Z2030,Z2030⟩,Z2859⟩,⟨⟨(R u78 Z689 78),(R (R Z5327 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1375,Z6350,Z1375,Z1375⟩,⟨Z2224,Z7161,Z2224,Z2224⟩,Z3098⟩,⟨⟨(R u78 Z786 78),(R (R Z5609 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1553,Z6602,Z1553,Z1553⟩,⟨Z2445,Z7304,Z2445,Z2445⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5623 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1590 87),Z6608,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2450 u112 112),Z7330,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨(R u117 Z1056 117),Z5855,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z6800,Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z7525,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z532,Z3891,Z532,Z532⟩,⟨(R u87 Z1211 87),Z6152,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2054 u48 48),Z6972,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5348 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1390 u123 123),Z6370,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2239 u123 123),Z7175,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3503,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z897,(R (R Z5687 u48 48) u112 112),Z897,Z897⟩,⟨(R u65 Z1694 65),Z6656,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z7371,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z372 68),Z3737,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1098,Z6000,Z1098,Z1098⟩,⟨Z1924,Z6845,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z7635,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z5007,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1276 121),Z6211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z7038,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2917 57)⟩,⟨⟨Z716,(R (R Z5434 u32 32) u96 96),Z716,Z716⟩,⟨Z1430,Z6453,Z1430,Z1430⟩,⟨(R Z2292 u100 100),Z7196,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3585,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z948 87),Z5740,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1755,Z6731,Z1755,Z1755⟩,⟨Z2649,Z7424,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),Z3799,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1124,Z6046,Z1124,Z1124⟩,⟨(R u110 Z1968 110),Z6903,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2763 53),Z7671,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z619,(R (R Z5081 u48 48) u112 112),Z619,Z619⟩,⟨Z1316,Z6270,Z1316,Z1316⟩,⟨Z2151,Z7076,Z2151,Z2151⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z739,(R (R Z5510 u32 32) u96 96),Z739,Z739⟩,⟨Z1473,Z6502,Z1473,Z1473⟩,⟨Z2347,Z7233,Z2347,Z2347⟩,Z3323⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3641,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u4 Z990 4),(R (R Z5819 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,Z6764,Z1808,Z1808⟩,⟨Z2691,Z7455,Z2691,Z2691⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨(R u87 Z1174 87),Z6092,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2014,Z6924,Z2014,Z2014⟩,⟨(R u53 Z2820 53),Z7780,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z640,(R (R Z5125 u32 32) u96 96),Z640,Z640⟩,⟨Z1351,Z6318,Z1351,Z1351⟩,⟨Z2198,Z7126,Z2198,Z2198⟩,(R u57 Z3012 57)⟩,⟨⟨Z755,(R (R Z5587 u32 32) u96 96),Z755,Z755⟩,⟨Z1518,Z6570,Z1518,Z1518⟩,⟨Z2418,Z7280,Z2418,Z2418⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R (R (R Z5632 u32 32) u48 48) u96 96) u112 112),Z859,Z859⟩,⟨(R u87 Z1594 87),Z6620,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2507,Z7335,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z341 4),Z3713,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5958,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1881 53),Z6818,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2731 53),Z7540,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z541 u67 67),Z4919,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1221,Z6170,Z1221,Z1221⟩,⟨Z2060,Z6977,Z2060,Z2060⟩,Z2892⟩,⟨⟨(R u78 Z699 78),(R (R Z5366 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1394,Z6390,Z1394,Z1394⟩,⟨Z2256,Z7179,Z2256,Z2256⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3546,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z911 u66 66),(R (R Z5710 u48 48) u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1712,Z6666,Z1712,Z1712⟩,⟨Z2605,Z7385,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z379 68),Z3756,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1107,Z6008,Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z6867,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),Z7643,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5022 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1282,Z6222,Z1282,Z1282⟩,⟨(R u121 Z2112 121),Z7047,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2921 57)⟩,⟨⟨Z720,(R (R Z5438 u32 32) u96 96),Z720,Z720⟩,⟨(R Z1442 u96 96),Z6462,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2310,Z7203,Z2310,Z2310⟩,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z228,Z3593,Z228,Z228⟩,⟨(R u87 Z961 87),(R (R Z5769 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6736,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R Z2663 u123 123),Z7428,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z3808,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1128,Z6056,Z1128,Z1128⟩,⟨Z1984,Z6908,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z7691,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z626 78),Z5086,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1328,Z6294,Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z7089,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z2951 57)⟩,⟨⟨Z743,(R (R Z5516 u32 32) u96 96),Z743,Z743⟩,⟨Z1478,Z6524,Z1478,Z1478⟩,⟨(R u110 Z2391 110),Z7245,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u23 23),Z3647,(R (R Z302 u3 3) u23 23),(R (R Z302 u3 3) u23 23)⟩,⟨(R u68 Z1006 68),Z5837,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6768,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2696,Z7472,Z2696,Z2696⟩⟩,⟨⟨(R Z490 u66 66),Z3874,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u87 Z1178 87),Z6112,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2023,Z6932,Z2023,Z2023⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7815,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5150 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1364,Z6326,Z1364,Z1364⟩,⟨Z2212,Z7143,Z2212,Z2212⟩,Z3052⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5593 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1534 78),Z6580,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2438,Z7294,Z2438,Z2438⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R (R (R (R Z5636 u32 32) u48 48) u96 96) u112 112),Z877,Z877⟩,⟨Z1598,Z6632,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7341,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1076,Z5972,Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z6823,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7568,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z546,Z4960,Z546,Z546⟩,⟨(R u57 Z1239 57),Z6186,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6995,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z2904⟩,⟨⟨Z708,(R (R Z5401 u48 48) u112 112),Z708,Z708⟩,⟨Z1410,Z6414,Z1410,Z1410⟩,⟨(R Z2267 u48 48),Z7188,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3563,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z916 u66 66),Z5724,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1729,Z6702,Z1729,Z1729⟩,⟨(R Z2611 u122 122),Z7399,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1115,Z6020,Z1115,Z1115⟩,⟨Z1957,Z6885,Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z7647,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z586 68),Z5035,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1299,Z6236,Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z7056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2928 57)⟩,⟨⟨Z724,Z5476,Z724,Z724⟩,⟨(R Z1446 u96 96),Z6474,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2320 u46 46),Z7216,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3613,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u4 Z976 4),Z5795,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z6748,Z1782,Z1782⟩,⟨Z2668,Z7438,Z2668,Z2668⟩⟩,⟨⟨Z456,Z3833,Z456,Z456⟩,⟨(R u87 Z1161 87),Z6070,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2003,Z6915,Z2003,Z2003⟩,⟨(R u117 Z2788 117),Z7703,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5108 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1338 u122 122),Z6302,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 Z2167 110),Z7108,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u57 Z2955 57)⟩,⟨⟨Z747,(R (R Z5520 u32 32) u96 96),Z747,Z747⟩,⟨Z1496,Z6542,Z1496,Z1496⟩,⟨(R (R u110 Z2395 110) u112 112),Z7254,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u23 23),Z3674,(R (R Z307 u3 3) u23 23),(R (R Z307 u3 3) u23 23)⟩,⟨(R u68 Z1013 68),(R (R Z5843 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6779,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,Z7481,Z2707,Z2707⟩⟩,⟨⟨(R Z515 u3 3),Z3878,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1182,Z6124,Z1182,Z1182⟩,⟨Z2027,Z6938,Z2027,Z2027⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z686 78),(R (R Z5176 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1370,Z6338,Z1370,Z1370⟩,⟨Z2219,Z7150,Z2219,Z2219⟩,(R u64 Z3071 64)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5604 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u78 Z1545 78),Z6590,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2442,Z7298,Z2442,Z2442⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3493,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z888 u2 2),(R (R Z5642 u32 32) u96 96),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u1 Z1663 1),Z6644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,Z7356,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z365 68),Z3729,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1088,Z5986,Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6833,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z7586,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4995 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),Z6202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z7006,Z2083,Z2083⟩,(R Z2909 u128 128)⟩,⟨⟨Z712,Z5428,Z712,Z712⟩,⟨(R Z1420 u32 32),Z6428,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z7192,Z2278,Z2278⟩,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3574,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z5734 u48 48) u112 112),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R Z1737 u2 2),Z6719,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2635,Z7411,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1119,Z6034,Z1119,Z1119⟩,⟨(R u110 Z1964 110),Z6895,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2759 53),Z7660,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5041 u48 48) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1310,Z6250,Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z7066,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z735,Z5494,Z735,Z735⟩,⟨Z1469,Z6486,Z1469,Z1469⟩,⟨(R u110 Z2325 110),Z7229,(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3633,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u4 Z984 4),(R (R Z5801 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u3 3),Z6756,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2679,Z7447,Z2679,Z2679⟩⟩,⟨⟨(R (R Z465 u2 2) u14 14),Z3840,(R (R Z465 u2 2) u14 14),(R (R Z465 u2 2) u14 14)⟩,⟨(R u87 Z1166 87),Z6080,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2010,Z6920,Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z7721,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5119 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1344,Z6310,Z1344,Z1344⟩,⟨(R Z2186 u122 122),Z7113,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3002 57)⟩,⟨⟨Z751,(R (R Z5567 u48 48) u112 112),Z751,Z751⟩,⟨Z1500,Z6552,Z1500,Z1500⟩,⟨Z2414,Z7263,Z2414,Z2414⟩,Z3373⟩⟩,⟨⟨⟨(R u87 Z321 87),Z3686,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u53 Z1032 53),(R (R Z5849 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),Z6787,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u100 100),Z7506,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z523,Z3882,Z523,Z523⟩,⟨(R (R Z1206 u23 23) u32 32),Z6142,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2033,Z6944,Z2033,Z2033⟩,Z2865⟩,⟨⟨(R u78 Z690 78),(R (R Z5340 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1378,Z6354,Z1378,Z1378⟩,⟨Z2228,Z7165,Z2228,Z2228⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5610 u32 32) u48 48) u96 96) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1565,Z6604,Z1565,Z1565⟩,⟨Z2446,Z7305,Z2446,Z2446⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5624 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1591,Z6610,Z1591,Z1591⟩,⟨(R Z2451 u112 112),Z7332,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3707,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),Z5923,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z6801,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z7526,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z535,Z4905,Z535,Z535⟩,⟨(R u87 Z1212 87),Z6158,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2055 u48 48),Z6974,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z2878⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5350 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1391 u123 123),Z6374,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2241 u123 123),Z7176,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3105⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3505,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z899,(R (R Z5689 u48 48) u112 112),Z899,Z899⟩,⟨(R u65 Z1700 65),Z6662,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z7375,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z373 68),Z3738,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1101,Z6002,Z1101,Z1101⟩,⟨Z1937,Z6850,Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z7637,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z564 4),Z5011,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z7041,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2918 57)⟩,⟨⟨Z717,(R (R Z5435 u32 32) u96 96),Z717,Z717⟩,⟨Z1435,Z6454,Z1435,Z1435⟩,⟨(R (R Z2293 u100 100) u112 112),Z7197,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3586,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z950 87),(R (R Z5754 u48 48) u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6732,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2658,Z7425,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z3801,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1125,Z6048,Z1125,Z1125⟩,⟨Z1973,Z6904,Z1973,Z1973⟩,⟨(R u117 Z2780 117),Z7675,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z620 u14 14),Z5082,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1317,Z6272,Z1317,Z1317⟩,⟨Z2152,Z7079,Z2152,Z2152⟩,(R u57 Z2947 57)⟩,⟨⟨Z740,(R (R Z5511 u32 32) u96 96),Z740,Z740⟩,⟨Z1474,Z6510,Z1474,Z1474⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7235,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3325⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3642,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u68 Z999 68),(R (R Z5821 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6765,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2692,Z7458,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z478 78),Z3866,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u87 Z1175 87),Z6094,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,Z6926,Z2018,Z2018⟩,⟨(R u117 Z2833 117),Z7784,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z641,(R (R Z5126 u32 32) u96 96),Z641,Z641⟩,⟨Z1352,Z6320,Z1352,Z1352⟩,⟨Z2204,Z7131,Z2204,Z2204⟩,(R u57 Z3013 57)⟩,⟨⟨Z756,(R (R Z5588 u32 32) u96 96),Z756,Z756⟩,⟨Z1531,Z6577,Z1531,Z1531⟩,⟨Z2419,Z7281,Z2419,Z2419⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R (R (R Z5633 u32 32) u48 48) u96 96) u112 112),Z864,Z864⟩,⟨Z1595,Z6622,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7336,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3718,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5962,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1885 53),Z6819,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z7546,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z543 u67 67),Z4938,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1224,Z6174,Z1224,Z1224⟩,⟨Z2066,Z6980,Z2066,Z2066⟩,Z2897⟩,⟨⟨Z705,(R (R Z5375 u48 48) u112 112),Z705,Z705⟩,⟨Z1396,Z6394,Z1396,Z1396⟩,⟨(R Z2264 u48 48),Z7182,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),Z3547,(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100)⟩,⟨(R Z913 u66 66),Z5717,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1717,Z6678,Z1717,Z1717⟩,⟨(R Z2607 u122 122),Z7386,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨Z1108,Z6010,Z1108,Z1108⟩,⟨(R u110 Z1952 110),Z6872,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2751 117),Z7644,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z5023,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1288,Z6224,Z1288,Z1288⟩,⟨(R u121 Z2115 121),Z7048,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2922 57)⟩,⟨⟨Z721,(R (R Z5440 u32 32) u96 96),Z721,Z721⟩,⟨(R Z1443 u96 96),Z6466,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2316 u46 46),Z7204,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z244,Z3594,Z244,Z244⟩,⟨(R Z967 u67 67),(R (R Z5770 u48 48) u112 112),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨(R Z2665 u123 123),Z7429,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z436,Z3809,Z436,Z436⟩,⟨(R u87 Z1157 87),Z6058,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1986,Z6909,Z1986,Z1986⟩,⟨(R u117 Z2784 117),Z7695,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z627 78),Z5087,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1331,Z6296,Z1331,Z1331⟩,⟨(R u110 Z2163 110),Z7093,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u57 Z2952 57)⟩,⟨⟨Z744,(R (R Z5517 u32 32) u96 96),Z744,Z744⟩,⟨Z1485,Z6526,Z1485,Z1485⟩,⟨(R u110 (R u78 Z2392 78) 110),Z7246,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,Z3351⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3649,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u68 Z1008 68),(R (R Z5839 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1817 u67 67),Z6771,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2697,Z7476,Z2697,Z2697⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨(R u87 Z1179 87),Z6114,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2024,Z6934,Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z7821,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5165 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1367,Z6328,Z1367,Z1367⟩,⟨Z2215,Z7145,Z2215,Z2215⟩,Z3068⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5596 u32 32) u96 96),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u78 Z1536 78),Z6581,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2439,Z7295,Z2439,Z2439⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3473,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R (R (R (R Z5637 u32 32) u48 48) u96 96) u112 112),Z879,Z879⟩,⟨(R u87 Z1599 87),Z6634,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7347,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3725,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1079,Z5974,Z1079,Z1079⟩,⟨(R u117 Z1907 117),Z6824,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z7575,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4972 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1242 57),Z6190,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u100 100),Z6998,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z2906 u128 128)⟩,⟨⟨Z709,(R (R Z5418 u32 32) u96 96),Z709,Z709⟩,⟨(R Z1415 u32 32),Z6418,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2268 u48 48),Z7189,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3566,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z917,(R (R Z5725 u48 48) u112 112),Z917,Z917⟩,⟨(R Z1734 u2 2),Z6714,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2613,Z7400,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z395 1),Z3782,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1116,Z6022,Z1116,Z1116⟩,⟨(R u110 Z1961 110),Z6886,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2756 53),Z7649,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5036 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1300,Z6238,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z7060,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2929 57)⟩,⟨⟨Z725,(R (R Z5488 u48 48) u112 112),Z725,Z725⟩,⟨Z1447,Z6476,Z1447,Z1447⟩,⟨Z2321,Z7221,Z2321,Z2321⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3620,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u4 Z978 4),(R (R Z5796 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u3 3),Z6749,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2669,Z7441,Z2669,Z2669⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3835,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u87 Z1163 87),Z6072,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2005,Z6917,Z2005,Z2005⟩,⟨(R u117 Z2789 117),Z7706,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5115 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1339 u122 122),Z6304,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u110 Z2173 110),Z7110,(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u57 Z2956 57)⟩,⟨⟨Z748,(R (R Z5525 u48 48) u112 112),Z748,Z748⟩,⟨Z1497,Z6546,Z1497,Z1497⟩,⟨Z2401,Z7255,Z2401,Z2401⟩,Z3357⟩⟩,⟨⟨⟨(R u87 Z310 87),Z3675,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u68 Z1015 68),(R (R Z5845 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6780,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,Z7486,Z2710,Z2710⟩⟩,⟨⟨(R Z517 u3 3),Z3879,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1195,Z6126,Z1195,Z1195⟩,⟨Z2028,Z6940,Z2028,Z2028⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5317,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1372,Z6340,Z1372,Z1372⟩,⟨Z2220,Z7152,Z2220,Z2220⟩,Z3072⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5606 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u78 Z1546 78),Z6592,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2443,Z7299,Z2443,Z2443⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3495,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z890 u2 2),(R (R Z5645 u32 32) u96 96),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1680,Z6646,Z1680,Z1680⟩,⟨Z2576,Z7364,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1090,Z5990,Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z6837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z7595,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z5003,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),Z6206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z7014,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2910 u128 128)⟩,⟨⟨Z713,(R (R Z5431 u32 32) u96 96),Z713,Z713⟩,⟨Z1423,Z6430,Z1423,Z1423⟩,⟨Z2284,Z7193,Z2284,Z2284⟩,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3575,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z941 u3 3),(R (R Z5736 u48 48) u112 112),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1738 u2 2),Z6720,(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨Z2639,Z7417,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1120,Z6038,Z1120,Z1120⟩,⟨(R u110 Z1965 110),Z6899,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2760 53),Z7661,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,Z5042,Z595,Z595⟩,⟨Z1311,Z6254,Z1311,Z1311⟩,⟨Z2131,Z7069,Z2131,Z2131⟩,(R u121 Z2942 121)⟩,⟨⟨Z736,Z5496,Z736,Z736⟩,⟨Z1470,Z6488,Z1470,Z1470⟩,⟨(R u110 Z2328 110),Z7230,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨Z264,Z3635,Z264,Z264⟩,⟨(R u4 Z986 4),Z5802,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1802,Z6757,Z1802,Z1802⟩,⟨Z2680,Z7448,Z2680,Z2680⟩⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z3841,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨(R u87 Z1167 87),Z6082,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2011,Z6921,Z2011,Z2011⟩,⟨(R u53 Z2809 53),Z7745,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z637,(R (R (R (R Z5120 u32 32) u48 48) u96 96) u112 112),Z637,Z637⟩,⟨Z1346,Z6312,Z1346,Z1346⟩,⟨Z2189,Z7115,Z2189,Z2189⟩,(R u57 Z3003 57)⟩,⟨⟨Z752,(R (R Z5568 u48 48) u112 112),Z752,Z752⟩,⟨Z1505,Z6558,Z1505,Z1505⟩,⟨Z2415,Z7265,Z2415,Z2415⟩,Z3375⟩⟩,⟨⟨⟨(R u87 Z323 87),Z3689,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u53 Z1041 53),(R (R Z5851 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),Z6788,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u100 100),Z7507,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,⟨(R (R Z1207 u23 23) u32 32),Z6144,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2036,Z6947,Z2036,Z2036⟩,(R u64 Z2868 64)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5342 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1379,Z6358,Z1379,Z1379⟩,⟨Z2233,Z7170,Z2233,Z2233⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z5611 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z6605,Z1566,Z1566⟩,⟨Z2447,Z7308,Z2447,Z2447⟩,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31097 ok31097)
