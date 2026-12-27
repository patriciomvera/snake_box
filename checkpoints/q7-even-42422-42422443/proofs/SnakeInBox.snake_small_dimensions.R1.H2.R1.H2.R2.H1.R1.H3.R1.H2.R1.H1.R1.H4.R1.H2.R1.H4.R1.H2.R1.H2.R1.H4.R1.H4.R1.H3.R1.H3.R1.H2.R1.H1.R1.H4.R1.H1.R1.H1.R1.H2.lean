import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 53328528793625) (lf 112162266251316) (lf 53328528793625) (lf 53328528793625)) (node (lf 1423205656064065580) (lf 846764697520144416) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 62129454227529) (lf 1153022670817132582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 12416589993) (lf 983118) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1022431477373730878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735143)) (node (node (lf 7674638256168252850316) (lf 12080021511) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 8053850190) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 7231844330904412749838) (lf 62127843418129) (lf 62127843418129)) (lf 8121131093)) (node (node (lf 14698143899) (lf 138549069316126) (lf 14698143899) (lf 14698143899)) (node (lf 9002857885867424759972) (lf 1022399588314824718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 999903580947726358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249042672))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1135006070466002996) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 1022425978070679588) (lf 69823216607263) (lf 69823216607263)) (node (lf 1080992018976014504) (lf 1153030368069730352) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624270987) (lf 3391851) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 139652339056726) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 140754334384208) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 14630838362) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 131948912312404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1153025967741452302) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 1269901) (lf 837764093925867564) (lf 1269901) (lf 1269901)) (node (lf 16577454247) (lf 140752723230734) (lf 16577454247) (lf 16577454247)) (node (lf 827491) (lf 1153022670011826202) (lf 827491) (lf 827491)) (lf 3244301))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 8412526040113556504708) (lf 12482887738) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 1022418282294476848) (lf 13624713411) (lf 13624713411)) (node (lf 1941675) (lf 1153029269363392572) (lf 1941675) (lf 1941675))) (node (node (lf 43433863667727) (lf 3375481) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304007577765) (lf 15301804132) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464107210014896)) (node (node (lf 10671546515) (lf 8053702663) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 1026940569861783642) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 999895884231999508) (lf 135804653068439) (lf 135804653068439)) (lf 2056411)) (node (node (lf 34636831121431) (lf 94566053691436) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416622761) (lf 140752723279892) (lf 12416622761) (lf 12416622761)) (node (lf 134705812644037) (lf 999895885037305888) (lf 134705812644037) (lf 134705812644037)) (lf 3227927))) (node (node (node (lf 598033) (lf 3490133) (lf 598033) (lf 598033)) (node (lf 3288670247) (lf 117661435084876) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 1044959920468590648) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501005) (lf 140752388227152) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 981896877006602316) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 140752387670028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586)) (node (node (lf 10805780631) (lf 95668115193886) (lf 10805780631) (lf 10805780631)) (node (lf 31339638464533) (lf 1022405085738827788) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967241) (lf 6125039690877872898070) (lf 8120967241) (lf 8120967241)) (lf 1720444884832141374)) (node (node (lf 122606352326799) (lf 119858445107246) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559963) (lf 1022407285701640218) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608413863) (lf 1153035864554209312) (lf 128108608413863) (lf 128108608413863)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3473717) (lf 548871) (lf 548871)) (node (lf 1297089471455674392) (lf 119858847760436) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107373) (lf 1022425977802244128) (lf 12685107373) (lf 12685107373)) (node (lf 108807751456828358694338600) (lf 1153030367398641702) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 14630469716) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 124809469526084) (lf 4899528773) (lf 4899528773)) (lf 8523735087)) (node (node (lf 5570207763) (lf 1035926877187244039) (lf 5570207763) (lf 5570207763)) (node (lf 7010555477762724118670) (lf 139646433427534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1153011674090078222) (lf 132505178579145) (lf 132505178579145)) (lf 8389566517)) (node (node (lf 14698111115) (lf 86867861733406) (lf 14698111115) (lf 14698111115)) (node (lf 9002857885867424645268) (lf 1022408384407977998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16913219788) (lf 999907978994302998) (lf 16913219788) (lf 16913219788)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1026919677798547508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 140752723410980) (lf 17114325179) (lf 17114325179)) (node (lf 892971) (lf 1153049059767681072) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 131956025983066) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044949476249747652) (lf 140753059471464) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 141303419363537)) (node (node (lf 10182981059645284720644) (lf 1106016) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11216124826914660876304) (lf 1080990361923141716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 1044957168870948878) (lf 14698569875) (lf 14698569875)) (lf 2089207)) (node (node (lf 12684894349) (lf 117659287601196) (lf 12684894349) (lf 12684894349)) (node (lf 1107989974287270054) (lf 1022407285298987028) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1876195) (lf 1153025968546758682) (lf 1876195) (lf 1876195)) (lf 3162383))) (node (node (node (lf 1171591) (lf 3440973) (lf 1171591) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 1022425978875985968) (lf 14161633475) (lf 14161633475)) (node (lf 1859787) (lf 1153035866433257532) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 139653412798566) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 999890386136907788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 117654187327495) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 1080990361923141728) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1153024868632461332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020088513050675347516)) (node (node (lf 34636696870927) (lf 963864886311043116) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638710399019) (lf 1022408384944848918) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003074085041039229124) (lf 1153022670414479392) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162395))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 126457528238156) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 1022424880169648188) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16980517101)) (node (node (lf 5436088337) (lf 8926167047) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 8855464088253328293964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551622) (lf 6124994650483552600078) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2007219)) (node (node (lf 12416458905) (lf 102265185058846) (lf 12416458905) (lf 12416458905)) (node (lf 101716973740197) (lf 1022418279878557708) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449786056728) (lf 1153009475603660822) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 141304358887615)) (node (node (lf 122606218076311) (lf 138550143057966) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029082) (lf 1022420479841370138) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 8560081973902582349860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3227961) (lf 286739) (lf 286739)) (node (lf 10805829777) (lf 131953475846196) (lf 10805829777) (lf 10805829777)) (node (lf 139100905971885) (lf 140752723378208) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506789404873) (lf 8560118009296671146032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033271307) (lf 3359079) (lf 5033271307) (lf 5033271307)) (node (lf 11745468587) (lf 16107044948) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 124809469542470) (lf 5436416069) (lf 5436416069)) (lf 16175194287)) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 1026938369496236116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 1153012773601722382) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16980549861)) (node (node (lf 120409073901723) (lf 963857189729648670) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308695) (lf 846754801915494414) (lf 12819308695) (lf 12819308695)) (node (lf 140202699579551) (lf 140752387751958) (lf 140202699579551) (lf 140202699579551)) (lf 3178761))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 1144013269855109172) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819226783) (lf 1022420480646676518) (lf 12819226783) (lf 12819226783)) (node (lf 909355) (lf 1153025970560024632) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 15301640288) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 999877191997177868) (lf 6107553867) (lf 6107553867)) (lf 132507057856689)) (node (node (lf 1237015) (lf 983045) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 138546787582036) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 999881590580625428) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121032761)) (node (node (lf 1548437) (lf 126455380754476) (lf 1548437) (lf 1548437)) (node (lf 1107989973884518550) (lf 846758100450377748) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1876069) (lf 8560226083593100328986) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 102260219166778) (lf 15503532199) (lf 15503532199)) (node (lf 55531042086981) (lf 140752723509296) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023323630321834) (lf 1153035866567475262) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 16912449656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1153022669072302092) (lf 112713566560397) (lf 112713566560397)) (lf 958515)) (node (node (lf 204823) (lf 8053850119) (lf 204823) (lf 204823)) (node (lf 1466531) (lf 1035953266674679908) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 8560226080294565445652) (lf 6510272597) (lf 6510272597)) (lf 1711436585663037500)) (node (node (lf 88521357615255) (lf 1135001672419835948) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576115739) (lf 1022424877619511318) (lf 34638576115739) (lf 34638576115739)) (node (lf 1892455) (lf 1153025968949411872) (lf 1892455) (lf 1892455)) (lf 3408159))) (node (node (node (lf 1646727) (lf 3391835) (lf 1646727) (lf 1646727)) (node (lf 7046897705) (lf 139651667968076) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 122058407960636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676941)) (node (node (lf 11879456911) (lf 918828887084204039) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510351) (lf 1080976068808933452) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1153003977508569102) (lf 1712209) (lf 1712209)) (lf 2056419)) (node (node (lf 10404224882845061103626) (lf 112160789856286) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916265447573) (lf 1022424876948422668) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547387064346) (lf 1153012774138593302) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 9445881521099733975230)) (node (node (lf 105014031999119) (lf 1035923578652573742) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1022431474957811738) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 1153029267752779812) (lf 62129454243941) (lf 62129454243941)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 9371864822732938641460) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 846766896543399972) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461608) (lf 999903582692556848) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476770955) (lf 3506535) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 119861129461846) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 1044959922079203408) (lf 7047094345) (lf 7047094345)) (lf 1974385)) (node (node (lf 14161207443) (lf 688135) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 1144031961552699476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1153022669206519822) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 1319067) (lf 98967589650476) (lf 1319067) (lf 1319067)) (node (lf 16577405079) (lf 1022425976594284558) (lf 16577405079) (lf 16577405079)) (node (lf 139652943790238) (lf 1153009475872096282) (lf 139652943790238) (lf 139652943790238)) (lf 3293449))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 8855473082258443518004) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196232862) (lf 1022431475763118118) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 109412288176133264657432618) (lf 1153049060304551992) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11611021453) (lf 3473779) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 16912449632) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1153002877862707212) (lf 14698504387) (lf 14698504387)) (lf 141303419314353)) (node (node (lf 10256777031044749778950) (lf 1026932871938015239) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8855234388183685070992) (lf 1035945570093285462) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 999887088138846228) (lf 122609976631495) (lf 122609976631495)) (lf 1007707)) (node (node (lf 18144022454295) (lf 7896125292435443646508) (lf 18144022454295) (lf 18144022454295)) (node (lf 1405154423310975000) (lf 1022425976996937748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076773038304280612) (lf 6789149504627947126816) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461))) (node (node (node (lf 598023) (lf 3244369) (lf 598023) (lf 598023)) (node (lf 15503581351) (lf 1144016568389894202) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943860034904068) (lf 1022420481854636088) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584194605) (lf 1153035866970128452) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 963882476215369804) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 999906878811570188) (lf 15906513101) (lf 15906513101)) (lf 1007667)) (node (node (lf 3825475609) (lf 1080990361923141639) (lf 3825475609) (lf 3825475609)) (node (lf 1482805) (lf 1022395190134030348) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 7010456384819777716246) (lf 6510272537) (lf 6510272537)) (lf 9445872513900345131196)) (node (node (lf 88521357582479) (lf 112161863598126) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550600218) (lf 138003608682518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563297027211302) (lf 1153029267484344352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244321))) (node (node (node (lf 1646725) (lf 3539291) (lf 1646725) (lf 1646725)) (node (lf 15637749927) (lf 786510) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 140752723607612) (lf 127008023060679) (lf 127008023060679)) (lf 7584211047)) (node (node (lf 14026940557) (lf 94566053412871) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155279) (lf 8053751886) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 999883789201260558) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056518695862450)) (node (node (lf 10404369013426299748362) (lf 10603986974) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 134702591025301) (lf 1044959917515800588) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070923) (lf 1153022669743390742) (lf 14967070923) (lf 14967070923)) (lf 141304291885296)) (node (node (lf 7010483411371519295630) (lf 1026916380605972526) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 1022407286104293408) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 6789194543922755797030) (lf 66528037642343) (lf 66528037642343)) (lf 3457325))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 53328528793617) (lf 12080234548) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399665325) (lf 1022420480244023328) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500738633) (lf 999902482509824038) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 15637815465) (lf 16912449614) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575462789254) (lf 1044959920871243838) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449927759)) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 125352379449422) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 7674566188674247294990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121131061)) (node (node (lf 12550627475) (lf 139648580960286) (lf 12550627475) (lf 12550627475)) (node (lf 9002857885867424759956) (lf 1022401787338113038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794253) (lf 1153025968278323222) (lf 1794253) (lf 1794253)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3244349) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 1144013269854961716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1432213954964701214) (lf 1022431475628900388) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 909421) (lf 999913478297354288) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3457387) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 14630518874) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 127558584352872) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510992432)) (node (node (lf 10182836929063844724740) (lf 786437) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 91882494582086001678942224) (lf 1035953265466703956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 1153029266276384782) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 16577454231) (lf 140754333843470) (lf 16577454231) (lf 16577454231)) (node (lf 843875) (lf 999902481704517658) (lf 843875) (lf 843875)) (lf 3260685))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 12482936890) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 846773493613166640) (lf 14161584323) (lf 14161584323)) (node (lf 1958115) (lf 1153030368875036732) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 3408249) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 139653278580836) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 999887087601975308) (lf 59928551661581) (lf 59928551661581)) (lf 8892402629997261095088)) (node (node (lf 14429642899) (lf 117653516222469) (lf 14429642899) (lf 14429642899)) (node (lf 3959857203) (lf 9372081016405773746266) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1153018271562596372) (lf 135804116066455) (lf 135804116066455)) (lf 2056379)) (node (node (lf 34636831121423) (lf 963864884029325356) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 1022401787874983958) (lf 12416622745) (lf 12416622745)) (node (lf 134705812644005) (lf 1153018272367902752) (lf 134705812644005) (lf 134705812644005)) (lf 3277079))) (node (node (node (lf 335897) (lf 3490135) (lf 335897) (lf 335897)) (node (lf 3825541159) (lf 119860458373196) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 140752723574840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389500973) (lf 140753059430504) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 34637770743823) (lf 1035940071327137868) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 1153002877996924942) (lf 44535523106831) (lf 44535523106831)) (lf 2023669)) (node (node (lf 12416393367) (lf 783713202218582046) (lf 12416393367) (lf 12416393367)) (node (lf 33538661720085) (lf 1022407284762116108) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 7010483406417541988374) (lf 8120967193) (lf 8120967193)) (lf 1720444884832075838)) (node (node (lf 122608365609119) (lf 11677728814) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015911276699) (lf 1022408385213284378) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 1044957170078908448) (lf 131407143297191) (lf 131407143297191)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 10625756950164884619280) (lf 12080382004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 1022431475360464928) (lf 139100906021037) (lf 139100906021037)) (node (lf 108807751488355205487591464) (lf 999913477626265638) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 786516) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1044959921273897028) (lf 5436416071) (lf 5436416071)) (lf 7449731119)) (node (node (lf 1812127763) (lf 98964099989511) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1144052852273938510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 6936723447322287325198) (lf 132505178579089) (lf 132505178579089)) (lf 7852564565)) (node (node (lf 14698373275) (lf 86869472346142) (lf 14698373275) (lf 14698373275)) (node (lf 12819308723) (lf 792711606386950158) (lf 12819308723) (lf 12819308723)) (node (lf 140202699612375) (lf 999913476552523798) (lf 140202699612375) (lf 140202699612375)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 98964100251700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 1022413883576811558) (lf 105015911243935) (lf 105015911243935)) (node (lf 909411) (lf 999902483717783608) (lf 909411) (lf 909411))) (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 14630715482) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 5903597691702104670220) (lf 1663051) (lf 1663051)) (lf 141303419363505)) (node (node (lf 12147925139) (lf 15301927012) (lf 12147925139) (lf 12147925139)) (node (lf 97318524526761) (lf 126451891093588) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380672499858) (lf 140752387686414) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577781975)) (node (node (lf 1319053) (lf 119858310889516) (lf 1319053) (lf 1319053)) (node (lf 1107989974287270038) (lf 1022408384810631188) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1892579) (lf 1153029267081691162) (lf 1892579) (lf 1892579)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3457357) (lf 1237127) (lf 1237127)) (node (lf 10847144904496058220550) (lf 12483231802) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8338874188302428700867) (lf 1022431476434206768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 140752388063292) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884109) (lf 16107110512) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 1153012773467504652) (lf 114912724082885) (lf 114912724082885)) (lf 974965)) (node (node (lf 1677910037) (lf 125351037239303) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 126451891093600) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 999903580813508628) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756220)) (node (node (lf 34636696838159) (lf 9298122878036193493036) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638710399003) (lf 1022413882503069718) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003074085041039229092) (lf 999902482107170848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195163))) (node (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 7046766629) (lf 131955086458956) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 891816086956720188) (lf 1630279) (lf 1630279)) (lf 16175177933)) (node (node (lf 5436219409) (lf 117656670355463) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 1026932873280389196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322785372643846045710) (lf 7010438366023221690382) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 2023651)) (node (node (lf 828750302635278484) (lf 7527109338470707314718) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973740181) (lf 846753702403866636) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449651839000) (lf 999889287296352278) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 141304358756543)) (node (node (lf 105014032031887) (lf 139649654702126) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 1022421579353014298) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8781695141208057757862) (lf 1153018272636338212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 88521290481808) (lf 12080578612) (lf 88521290481808) (lf 88521290481808)) (node (lf 16980091061) (lf 1022408385884373028) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404841) (lf 1153022671488221232) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812062219) (lf 3408231) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 983124) (lf 11611234467) (lf 11611234467)) (node (lf 598085) (lf 1044959921408114758) (lf 598085) (lf 598085)) (lf 17114718439)) (node (node (lf 14161191059) (lf 1105998) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1035945568885194836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757008) (lf 999895883829346318) (lf 131955422757008) (lf 131955422757008)) (lf 16980549813)) (node (node (lf 8043618172539877081226) (lf 981871588239163422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16577454265) (lf 1022420479036063758) (lf 16577454265) (lf 16577454265)) (node (lf 139652943790294) (lf 7010483408616565243930) (lf 139652943790294) (lf 139652943790294)) (lf 3211529))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 1022421580158320678) (lf 17114325167) (lf 17114325167)) (node (lf 811083) (lf 999913478834225208) (lf 811083) (lf 811083))) (node (node (lf 9887797121270128132100) (lf 3359091) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307651620) (lf 15435874400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1152999579327774732) (lf 13758980291) (lf 13758980291)) (lf 141303419347153)) (node (node (lf 10256524826167014998022) (lf 1089656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 139646433427540) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1153003977911222292) (lf 1761367) (lf 1761367)) (lf 13872496543863466164280)) (node (node (lf 1548429) (lf 11543707692) (lf 1548429) (lf 1548429)) (node (lf 1515577) (lf 1022420479438716948) (lf 1515577) (lf 1515577)) (node (lf 59930430971941) (lf 1153035864151556122) (lf 59930430971941) (lf 59930430971941)) (lf 3195157))) (node (node (node (lf 139271) (lf 3440975) (lf 139271) (lf 139271)) (node (lf 11745419427) (lf 963872580610719802) (lf 11745419427) (lf 11745419427)) (node (lf 97926090784102505085681668) (lf 140749300523056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 1044957172092174398) (lf 7584194661) (lf 7584194661))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707709976289488486540) (lf 17046683768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432133) (lf 999902480764993548) (lf 14027432133) (lf 14027432133)) (lf 974947)) (node (node (lf 2214797333) (lf 1035953267547095140) (lf 2214797333) (lf 2214797333)) (node (lf 1466515) (lf 1080989262948466788) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 1153035863748902932) (lf 8120885333) (lf 8120885333)) (lf 17249050869)) (node (node (lf 88521357615247) (lf 98967723868206) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576050203) (lf 1022425977131155478) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 7674728328156437577760) (lf 57731273252903) (lf 57731273252903)) (lf 3522847))) (node (node (node (lf 1187973) (lf 3440987) (lf 1187973) (lf 1187973)) (node (lf 11342766245) (lf 688206) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 124809469460540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676909)) (node (node (lf 14026940559) (lf 1026915279751708679) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155303) (lf 9372081008709192351820) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523156041) (lf 5903651735997144842254) (lf 44535523156041) (lf 44535523156041)) (lf 1859795)) (node (node (lf 10404368998033136959498) (lf 10603839518) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 134702859493557) (lf 1022425976460066828) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547386998810) (lf 999895884366217238) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 9445881521099197104318)) (node (node (lf 122606218043535) (lf 95665565319214) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 124809469181978) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755045) (lf 1153035864822644772) (lf 66527500755045) (lf 66527500755045)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 1026919677798498356) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 1022420480512458788) (lf 34638576082975) (lf 34638576082975)) (node (lf 8855486620552901755048) (lf 1153025970023153712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 14362083414) (lf 12550791339) (lf 12550791339)) (node (lf 860233) (lf 140751447810128) (lf 860233) (lf 860233)) (lf 62129856913489)) (node (node (lf 12013756563) (lf 1106004) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 119853210615892) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167571) (lf 999902480899211278) (lf 5839167571) (lf 5839167571)) (lf 8523817079)) (node (node (lf 10403094669) (lf 7527082324569524437036) (lf 10403094669) (lf 10403094669)) (node (lf 12819259543) (lf 1022431474152505358) (lf 12819259543) (lf 12819259543)) (node (lf 139652943757470) (lf 1153011674895384602) (lf 139652943757470) (lf 139652943757470)) (lf 3326217))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1035926878395613236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 124809469280294) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 1153025970828460092) (lf 1958125) (lf 1958125))) (node (node (lf 13758734477) (lf 3506547) (lf 13758734477) (lf 13758734477)) (node (lf 95119232770189) (lf 17046683744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 999881590043754508) (lf 14698504331) (lf 14698504331)) (lf 132506789224625)) (node (node (lf 10671562903) (lf 1080976068271767559) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328720) (lf 1135024762164019286) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631447) (lf 1153009475469443092) (lf 122609976631447) (lf 122609976631447)) (lf 1007675)) (node (node (lf 18144022454287) (lf 918828890037256236) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511308765289616048152) (lf 1022431474555158548) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076771388835266596) (lf 999890387479085088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326229))) (node (node (node (lf 335877) (lf 3342673) (lf 335877) (lf 335877)) (node (lf 8486285992611741450374) (lf 963872582892437562) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571876035) (lf 1022424879901212728) (lf 125907571876035) (lf 125907571876035)) (node (lf 8389501029) (lf 140752388128836) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 26941189349391) (lf 112156629172300) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432077) (lf 1153029266142167052) (lf 14027432077) (lf 14027432077)) (lf 811091)) (node (node (lf 270361) (lf 1144046255204073479) (lf 270361) (lf 270361)) (node (lf 33538661834773) (lf 1022398488668962828) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510256201) (lf 7231817313704694988822) (lf 6510256201) (lf 6510256201)) (lf 2089087)) (node (node (lf 105014166282391) (lf 11677581358) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178115550791936065562) (lf 1044959918186889238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407277777095) (lf 7674737335355692335136) (lf 131407277777095) (lf 131407277777095)) (lf 3277089))) (node (node (node (lf 1253521) (lf 3318163) (lf 1253521) (lf 1253521)) (node (lf 11879653541) (lf 15301640270) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 140750105829436) (lf 127008023044291) (lf 127008023044291)) (lf 8523751535)) (node (node (lf 11879587985) (lf 1135001672419213319) (lf 11879587985) (lf 11879587985)) (node (lf 131404458762415) (lf 117654187327566) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 1153006176531857422) (lf 62128917192783) (lf 62128917192783)) (lf 2007157)) (node (node (lf 10671579283) (lf 125354929586206) (lf 10671579283) (lf 10671579283)) (node (lf 103915996881045) (lf 140752723214348) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 7010609507207108591638) (lf 14967070875) (lf 14967070875)) (lf 17249059068)) (node (node (lf 8191075032088930599054) (lf 1144009971320422446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1423171021246464044) (lf 1022408385615937568) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243913) (lf 8560081975002093977638) (lf 62129454243913) (lf 62129454243913)) (lf 3522861))))) (node (node (node (node (node (lf 155655) (lf 3260721) (lf 155655) (lf 155655)) (node (lf 1297054836638023696) (lf 12080283700) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12685107381) (lf 1022421579755667488) (lf 12685107381) (lf 12685107381)) (node (lf 66527500738601) (lf 1153024869840420902) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 15637881001) (lf 17046683726) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575395639430) (lf 1022425980218163268) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449927727)) (node (node (lf 1543675923) (lf 98961684070407) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 126451891093582) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 999887087736193038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8389566565)) (node (node (lf 14698111123) (lf 86867861684254) (lf 14698111123) (lf 14698111123)) (node (lf 9002839869819446395028) (lf 1022405085873045518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072795) (lf 999906879482658838) (lf 2072795) (lf 2072795)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3277117) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 963869282075836468) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 124809469263908) (lf 12819325103) (lf 12819325103)) (node (lf 893027) (lf 1153035865627951152) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3506539) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 17181728990) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510795824)) (node (node (lf 10182981044251920580612) (lf 1089632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914795126800) (lf 1080989262411497556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1153030365788028942) (lf 14430134419) (lf 14430134419)) (lf 17114783975)) (node (node (lf 10805747853) (lf 11543363628) (lf 10805747853) (lf 10805747853)) (node (lf 16577257623) (lf 1022401787740766228) (lf 16577257623) (lf 16577257623)) (node (lf 811075) (lf 1153024869035114522) (lf 811075) (lf 811075)) (lf 3293453))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1022420481317765168) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 999913479102660668) (lf 1958091) (lf 1958091))) (node (node (lf 81605370651179753903570950) (lf 3424633) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 131956831289446) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 1153009474932572172) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9445818464107209818288)) (node (node (lf 14429708439) (lf 6443139079) (lf 14429708439) (lf 14429708439)) (node (lf 3959840787) (lf 1035953265466703968) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951430) (lf 1153022669609173012) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072701)) (node (node (lf 17044242358287) (lf 94566053740588) (lf 17044242358287) (lf 17044242358287)) (node (lf 101716906541208) (lf 1022405086409916438) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108474179749) (lf 999900283083882528) (lf 128108474179749) (lf 128108474179749)) (lf 3293463))) (node (node (node (lf 598041) (lf 3178841) (lf 598041) (lf 598041)) (node (lf 7046766631) (lf 13690994764) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 855787289937690684) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315497005)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 112158239883340) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 5682272792713718054926) (lf 43435743043599) (lf 43435743043599)) (lf 2007267)) (node (node (lf 10805780629) (lf 6862999530218191224862) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 1022408384273760268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792315561036808216) (lf 7231844335302459260950) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 141304358953183)) (node (node (lf 87421577519247) (lf 125356003328046) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911211163) (lf 1022413882771505178) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805189808295) (lf 140752387833888) (lf 135805189808295) (lf 135805189808295)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3178809) (lf 286731) (lf 286731)) (node (lf 1297089471455625232) (lf 125356405981236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 124809469231136) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205353373736) (lf 140752387883046) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812045835) (lf 3506533) (lf 1812045835) (lf 1812045835)) (node (lf 3959791659) (lf 15301640276) (lf 3959791659) (lf 3959791659)) (node (lf 598087) (lf 140752723673156) (lf 598087) (lf 598087)) (lf 16175194343)) (node (node (lf 10134659219) (lf 13690830853) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 981902372551442516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 7305658328797149446158) (lf 131955422757064) (lf 131955422757064)) (lf 7852564533)) (node (node (lf 102815008776339) (lf 8043744273325080887326) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606359) (lf 1022413881966198798) (lf 12416606359) (lf 12416606359)) (node (lf 122610245099679) (lf 1153035863883120662) (lf 122610245099679) (lf 122610245099679)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063587) (lf 1144013269855010868) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866543) (lf 1022418281623388198) (lf 140200551866543) (lf 140200551866543)) (node (lf 1007727) (lf 1153024871048380472) (lf 1007727) (lf 1007727))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350157) (lf 138553095848026) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 6936615359831718608908) (lf 5302231115) (lf 5302231115)) (lf 132507191877809)) (node (node (lf 12147957909) (lf 15436144742) (lf 12147957909) (lf 12147957909)) (node (lf 97318524526737) (lf 1144040757645852756) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 1153049057485979662) (lf 46734814781461) (lf 46734814781461)) (lf 2023655)) (node (node (lf 1548449) (lf 11543511084) (lf 1548449) (lf 1548449)) (node (lf 1107986675349635222) (lf 1022413882368851988) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859779) (lf 1153030366593335322) (lf 1859779) (lf 1859779)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3490125) (lf 1368199) (lf 1368199)) (node (lf 10847144907794660253702) (lf 138550948364346) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 1044959919931719728) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 1153049060572987452) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 138554572243056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432139) (lf 1153018271025725452) (lf 14027432139) (lf 14027432139)) (lf 958563)) (node (node (lf 2214797335) (lf 126450683084807) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 1135033558256894048) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553853078) (lf 1153025968144105492) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1711436586065690684)) (node (node (lf 10551816850933027127310) (lf 8855473077860397006892) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33539064487963) (lf 846759199962005526) (lf 33539064487963) (lf 33539064487963)) (node (lf 8707908163813707907236) (lf 1153024869437767712) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244315))) (node (node (node (lf 1253511) (lf 3342681) (lf 1253511) (lf 1253511)) (node (lf 3825606697) (lf 13691191372) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 936852083230507068) (lf 56630687899719) (lf 56630687899719)) (lf 16175177901)) (node (node (lf 9731956877) (lf 8926461959) (lf 9731956877) (lf 9731956877)) (node (lf 97318524510375) (lf 8855473095452583051340) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551566) (lf 7231799294908138962958) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023635)) (node (node (lf 1269787) (lf 837756397747126302) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 1022420478901846028) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1153011674626949142) (lf 1794139) (lf 1794139)) (lf 9445881521099734106334)) (node (node (lf 122606218076303) (lf 95663149400110) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224218816401005428890) (lf 1022424877887946778) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 8560118002699601379364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3309881) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (node (lf 16980091053) (lf 1022413883442593828) (lf 16980091053) (lf 16980091053)) (node (lf 132506789388489) (lf 999902483180912688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 16912449620) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 140752723689542) (lf 7047028805) (lf 7047028805)) (lf 16040911023)) (node (node (lf 10403111059) (lf 688133) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 117655797940308) (lf 1450033) (lf 1450033)) (node (lf 131955422724240) (lf 1153018271159943182) (lf 131955422724240) (lf 131955422724240)) (lf 16443547829)) (node (node (lf 10805797013) (lf 1026907584512950302) (lf 10805797013) (lf 10805797013)) (node (lf 12416508055) (lf 1022421578547707918) (lf 12416508055) (lf 12416508055)) (node (lf 122610177982622) (lf 7231844337501482516506) (lf 122610177982622) (lf 122610177982622)) (lf 3227913))) (node (node (node (lf 565253) (lf 3260741) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 8855464075059188760628) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1022424878693253158) (lf 17114325151) (lf 17114325151)) (node (lf 811051) (lf 1153035866164822072) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238057828838834188) (lf 16107044960) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 7231790286609372577804) (lf 14698520779) (lf 14698520779)) (lf 132507057660081)) (node (node (lf 84023517438318590189256710) (lf 983047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 981902374564741206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839052823) (lf 1153006176934510612) (lf 5839052823) (lf 5839052823)) (lf 1024123)) (node (node (lf 846764701211852940) (lf 138550008840236) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 66524279119913) (lf 1022421578950361108) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731139018789) (lf 140752387784730) (lf 57731139018789) (lf 57731139018789)) (lf 3227925))) (node (node (node (lf 204807) (lf 3457359) (lf 204807) (lf 204807)) (node (lf 127005338427555) (lf 102261024522298) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 140754334122032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389533805) (lf 140752388079678) (lf 8389533805) (lf 8389533805))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 139654889193596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 1153024868095590412) (lf 130306155323589) (lf 130306155323589)) (lf 974931)) (node (node (lf 3825410069) (lf 1080989262411497479) (lf 3825410069) (lf 3825410069)) (node (lf 12550824099) (lf 9372081028500401651824) (lf 12550824099) (lf 12550824099)) (node (lf 6510272585) (lf 140752387735572) (lf 6510272585) (lf 6510272585)) (lf 17249050813)) (node (node (lf 105014166282395) (lf 102266258800686) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665770) (lf 1022431474689376278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798918) (lf 999906880153747488) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178785))) (node (node (node (lf 1253509) (lf 3473755) (lf 1253509) (lf 1253509)) (node (lf 11879653543) (lf 14362001486) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 1044938474623098940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484269)) (node (node (lf 10805715085) (lf 1035922479140667399) (lf 10805715085) (lf 10805715085)) (node (lf 97318524477583) (lf 117653516222542) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 7010456380421731205134) (lf 53331750412365) (lf 53331750412365)) (lf 1859763)) (node (node (lf 10404369013426501148690) (lf 10603888670) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 101716973625493) (lf 1022431474018287628) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 1153018271696814102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9408965512754617893054)) (node (node (lf 122608365592727) (lf 963865983540953134) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570860085) (lf 1044959918455324698) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273498697) (lf 140752387866660) (lf 57731273498697) (lf 57731273498697)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 1035926877187457076) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1022421580024102948) (lf 69823216705583) (lf 69823216705583)) (node (lf 1049465172316979368) (lf 999906881227489328) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 131955757547606) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 140752723771472) (lf 13490512069) (lf 13490512069)) (lf 62129722695761)) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688721) (lf 125351037239380) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107603027) (lf 1153024868229808142) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 1269909) (lf 810742496161595436) (lf 1269909) (lf 1269909)) (node (lf 12013854871) (lf 124809469083662) (lf 12013854871) (lf 12013854871)) (node (lf 6510223393) (lf 1153012774407028762) (lf 6510223393) (lf 6510223393)) (lf 3178765))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 1080962874669400116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 1044959919260631078) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 999906882032795708) (lf 1941731) (lf 1941731))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 126459138850916) (lf 103915728511141) (lf 103915728511141)) (node (lf 981896882577490058) (lf 1153003977374351372) (lf 981896882577490058) (lf 981896882577490058)) (lf 141303419117745)) (node (node (lf 118208171548823) (lf 126452897726542) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026295952) (lf 1144031961552978006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 7231862348601457147924) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 34636831121435) (lf 963864884029276204) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405189058262794264) (lf 124809469132820) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 130307766132933) (lf 8560036935707285307424) (lf 130307766132933) (lf 130307766132933)) (lf 3162391))) (node (node (node (lf 204817) (lf 3375445) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 13690847308) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 1022425979412856888) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 140752388145222) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 112158239785036) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 999913475881435148) (lf 15906480325) (lf 15906480325)) (lf 811059)) (node (node (lf 466969) (lf 1144052852273938439) (lf 466969) (lf 466969)) (node (lf 33538930286629) (lf 1022399588180606988) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967253) (lf 999883789738131478) (lf 8120967253) (lf 8120967253)) (lf 1720444884832141422)) (node (node (lf 122606352326807) (lf 11677630510) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124557991190806554) (lf 140754333909014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407277777063) (lf 1153030366995988512) (lf 131407277777063) (lf 131407277777063)) (lf 3293473))) (node (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 12416524453) (lf 15435874382) (lf 12416524453) (lf 12416524453)) (node (lf 963880284776317062) (lf 140754334220348) (lf 963880284776317062) (lf 963880284776317062)) (lf 7584211023)) (node (node (lf 14027071633) (lf 1144008871808172039) (lf 14027071633) (lf 14027071633)) (node (lf 131403519221903) (lf 117655797940302) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 6125039686479826386958) (lf 62128917192781) (lf 62128917192781)) (lf 8389599349)) (node (node (lf 10671579275) (lf 126454441230366) (lf 10671579275) (lf 10671579275)) (node (lf 134702322458773) (lf 140754333827084) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 999902481436082198) (lf 14698569883) (lf 14698569883)) (lf 141304291885296)) (node (node (lf 8191210140627843104910) (lf 102266661453876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1423205656064114732) (lf 1022413883174158368) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66527500754985) (lf 1153018272770555942) (lf 66527500754985) (lf 66527500754985)) (lf 3408175))))) (node (node (node (node (node (lf 286727) (lf 3309873) (lf 286727) (lf 286727)) (node (lf 10625756950164884619280) (lf 117659824472116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021045) (lf 1022424878290599968) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807456308923179341512744) (lf 1153025969352065062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 14362001492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1022431477776384068) (lf 1646665) (lf 1646665)) (lf 8523735119)) (node (node (lf 1812111379) (lf 1026919677798285319) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 138546787582030) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 1153009475066789902) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389566549)) (node (node (lf 12550627467) (lf 963857187447930910) (lf 12550627467) (lf 12550627467)) (node (lf 9002857884217955877012) (lf 1022407284896333838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072781) (lf 1153029266813255702) (lf 2072781) (lf 2072781)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 98962489638964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 1044959919126413348) (lf 12819325087) (lf 12819325087)) (node (lf 893003) (lf 140752387964976) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 126458467762266) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 17181925598) (lf 15638077641) (lf 15638077641)) (lf 132507192074417)) (node (node (lf 83418980840614172431630340) (lf 786439) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795094032) (lf 125352379449428) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 1153035863346249742) (lf 14698569923) (lf 14698569923)) (lf 17114783959)) (node (node (lf 1319061) (lf 11543412780) (lf 1319061) (lf 1319061)) (node (lf 855785096216887446) (lf 1022405086275698708) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 811043) (lf 999903581216161818) (lf 811043) (lf 811043)) (lf 3326221))) (node (node (node (lf 581639) (lf 3391821) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 12483035194) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161600707) (lf 1022424879364341808) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 8560226102284798001212) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 15436021862) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531386380) (lf 1153011673955860492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 9445818464106941382832)) (node (node (lf 7895918115861830975622) (lf 8053751815) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1080989262411497568) (lf 1482931) (lf 1482931)) (node (lf 999917328870719638) (lf 999902481301864468) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711436586065756268)) (node (node (lf 34636696870935) (lf 1144008871808499756) (lf 34636696870935) (lf 34636696870935)) (node (lf 1531963) (lf 1022407285433204758) (lf 1531963) (lf 1531963)) (node (lf 134705543946405) (lf 8560118000500578123808) (lf 134705543946405) (lf 134705543946405)) (lf 3326231))) (node (node (node (lf 598057) (lf 3211609) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 125358016593996) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878448541828) (lf 882808887701962812) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177957)) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 8486529206778466173004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 5903633721598635327502) (lf 61028197523471) (lf 61028197523471)) (lf 2007251)) (node (node (lf 12416393365) (lf 98966650126366) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025196665124454420) (lf 1022413881831981068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900401952093700120) (lf 999887088273063958) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 141304358953151)) (node (node (lf 105014032031895) (lf 11677925422) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029098) (lf 846761398985261082) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394310) (lf 6789194542823244169252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3211577) (lf 548875) (lf 548875)) (node (lf 10805829785) (lf 126455917625396) (lf 10805829785) (lf 10805829785)) (node (lf 12685058221) (lf 1044959918857977888) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404901) (lf 999900284157624368) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2885787659) (lf 3539301) (lf 2885787659) (lf 2885787659)) (node (lf 3959808043) (lf 15435874388) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 1022431477910601798) (lf 7047028807) (lf 7047028807)) (lf 17114734831)) (node (node (lf 10403094675) (lf 13690830855) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 117654187327572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912656949392) (lf 999890386271125518) (lf 114912656949392) (lf 114912656949392)) (lf 7852433461)) (node (node (lf 102815008776331) (lf 8412679154799943008286) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819308711) (lf 1022418280012775438) (lf 12819308711) (lf 12819308711)) (node (lf 140202699612319) (lf 1044957169407819798) (lf 140202699612319) (lf 140202699612319)) (lf 3383707))) (node (node (node (lf 106501) (lf 3178821) (lf 106501) (lf 106501)) (node (lf 99517413499043) (lf 963869284357554228) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 846767996055027750) (lf 140200551866527) (lf 140200551866527)) (node (lf 909387) (lf 999903583229427768) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416781) (lf 139652607492186) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107537483) (lf 7674485122781442850828) (lf 6107537483) (lf 6107537483)) (lf 132507057856721)) (node (node (lf 810731505810817156) (lf 16107044871) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849709) (lf 131949449314388) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704818709) (lf 5903633724897170210836) (lf 5704818709) (lf 5704818709)) (lf 2023639)) (node (node (lf 1220749) (lf 125355869110316) (lf 1220749) (lf 1220749)) (node (lf 1107989974287171734) (lf 1022418280415428628) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859747) (lf 999913476820959258) (lf 1859747) (lf 1859747)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3359055) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 139650460008506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 140749300326448) (lf 55531042054213) (lf 55531042054213)) (node (lf 1663147) (lf 999913479236878398) (lf 1663147) (lf 1663147))) (node (node (lf 711647915559436422) (lf 3391869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486564) (lf 139654083887216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980293) (lf 999900281741705228) (lf 13758980293) (lf 13758980293)) (lf 958547)) (node (node (lf 3825410071) (lf 131948912312327) (lf 3825410071) (lf 3825410071)) (node (lf 1532083) (lf 139646433427552) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 999913476418306068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 10551816850382935736334) (lf 1035922480349102124) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 33539064422427) (lf 1022420479572934678) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074083391570215076) (lf 999903581618815008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277083))) (node (node (node (lf 1384583) (lf 3359067) (lf 1384583) (lf 1384583)) (node (lf 7046832169) (lf 138552156323916) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 1022431477239513148) (lf 56630687948871) (lf 56630687948871)) (lf 16980484325)) (node (node (lf 10805715087) (lf 810742494416699399) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155307) (lf 1035940072535146572) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920480632667160590) (lf 999881590177972238) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2023603)) (node (node (lf 50031738740763) (lf 8412553054010376405022) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 1022421578413490188) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547387064394) (lf 999890386807996438) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 9445881521099734106302)) (node (node (lf 122608365592731) (lf 1026916379263615022) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227823600260169882) (lf 1022425977399590938) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 1153024869706203172) (lf 1908841) (lf 1908841)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 1022418281489170468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1080992019110461640) (lf 1153024870511509552) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3457383) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 17046683732) (lf 11611234443) (lf 11611234443)) (node (lf 663625) (lf 124809469624400) (lf 663625) (lf 663625)) (lf 17114718383)) (node (node (lf 12013723795) (lf 1089620) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 1135024762163740756) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080978823225868432) (lf 999900281875922958) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 138554908639412)) (node (node (lf 10805797005) (lf 95669054717996) (lf 10805797005) (lf 10805797005)) (node (lf 16577405095) (lf 1022424877082640398) (lf 16577405095) (lf 16577405095)) (node (lf 1144036915530088606) (lf 999887088541499418) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260681))) (node (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 125905692598437) (lf 1026919679140855860) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551768223) (lf 1022425978204897318) (lf 140200551768223) (lf 140200551768223)) (node (lf 614443) (lf 140752388030520) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 3424627) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 983136) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 999880490532110348) (lf 13758980235) (lf 13758980235)) (lf 141303419314385)) (node (node (lf 10256777027746147745798) (lf 1106040) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026328744) (lf 1026938370838528086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419007622332438) (lf 6789122476433113088020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040507)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 1022424877485293588) (lf 66524279119897) (lf 66524279119897)) (node (lf 107598678076773038304280644) (lf 1153011675298037792) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077))) (node (node (node (lf 335879) (lf 3490127) (lf 335879) (lf 335879)) (node (lf 15503515811) (lf 102262635135034) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 846777891659677752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 1153030369411907652) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 112158239735884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1153025967607234572) (lf 114912724033677) (lf 114912724033677)) (lf 974899)) (node (node (lf 204821) (lf 125352379449351) (lf 204821) (lf 204821)) (node (lf 12550824083) (lf 138001326563388) (lf 12550824083) (lf 12550824083)) (node (lf 8120967255) (lf 5903651740395191353366) (lf 8120967255) (lf 8120967255)) (lf 16980549821)) (node (node (lf 122606352326811) (lf 837765196256067630) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 124809469149206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798886) (lf 8560172043696106668064) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211553))) (node (node (node (lf 1384581) (lf 3490139) (lf 1384581) (lf 1384581)) (node (lf 12416524455) (lf 14630469710) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 1044959920737026108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906480301)) (node (node (lf 11879456909) (lf 1080958476085460999) (lf 11879456909) (lf 11879456909)) (node (lf 131403519221927) (lf 6443139150) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 7231817309306648477710) (lf 62127843434573) (lf 62127843434573)) (lf 1728691)) (node (node (lf 10404369013426501148682) (lf 119857371365406) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 134702591025317) (lf 124809469067276) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 999900282412793878) (lf 14967070931) (lf 14967070931)) (lf 141304359002353)) (node (node (lf 122608365592719) (lf 95663954755630) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 140752723329050) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273498665) (lf 1153049058962374692) (lf 57731273498665) (lf 57731273498665)) (lf 3440941)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 98964100202548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 1022424878559035428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1080992019110232232) (lf 1153029268558086192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 14362280022) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 140751448006736) (lf 14027399367) (lf 14027399367)) (lf 62129454063665)) (node (node (lf 7748434236364146507923) (lf 14630469639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 126450683084884) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 999903580410855438) (lf 6107619411) (lf 6107619411)) (lf 8523800679)) (node (node (lf 12684845197) (lf 102266124582956) (lf 12684845197) (lf 12684845197)) (node (lf 12819161239) (lf 1044959917650018318) (lf 12819161239) (lf 12819161239)) (node (lf 193520556703776) (lf 1153018271965249562) (lf 193520556703776) (lf 193520556703776)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 112162668904506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 140752723427366) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 8560172059089269456956) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 131956697071716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1153006176397639692) (lf 1679437) (lf 1679437)) (lf 9445818464107210014928)) (node (node (lf 14429659287) (lf 131948912164871) (lf 14429659287) (lf 14429659287)) (node (lf 1080961228892078224) (lf 1035947767908532314) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 1153012774004375572) (lf 122609976533143) (lf 122609976533143)) (lf 2089211)) (node (node (lf 18144022421519) (lf 981879282807193644) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 1044959918052671508) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 130307766132901) (lf 1153012774809681952) (lf 130307766132901) (lf 130307766132901)) (lf 3211543))) (node (node (node (lf 335889) (lf 3424597) (lf 335889) (lf 335889)) (node (lf 2751782949) (lf 13690896460) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 1022431476971077688) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693613) (lf 1044957173300133968) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 963882478497087564) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 1153035863212032012) (lf 13758931085) (lf 13758931085)) (lf 679987)) (node (node (lf 10268893333) (lf 94568603549726) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286613) (lf 1022401787203895308) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510256153) (lf 1153006177068728342) (lf 6510256153) (lf 6510256153)) (lf 14093884496544902529086)) (node (node (lf 105014166282383) (lf 117659421818926) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559987) (lf 1022405086678351898) (lf 105016045559987) (lf 105016045559987)) (node (lf 135805324288167) (lf 8560226086891635212320) (lf 135805324288167) (lf 135805324288167)) (lf 3326241))) (node (node (node (lf 1646737) (lf 3473761) (lf 1646737) (lf 1646737)) (node (lf 15637749925) (lf 16107044942) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 1022424880303865918) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584210991)) (node (node (lf 14027202705) (lf 12080021509) (lf 14027202705) (lf 14027202705)) (node (lf 96218744414351) (lf 126450683084878) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 7010483402019495477262) (lf 53331750395921) (lf 53331750395921)) (lf 8121131109)) (node (node (lf 12550660251) (lf 10604183582) (lf 12550660251) (lf 12550660251)) (node (lf 6936804533563976614036) (lf 1022398488803180558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698504347) (lf 1153024868766679062) (lf 14698504347) (lf 14698504347)) (lf 17249059056)) (node (node (lf 1318945) (lf 837768491972378676) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227950124) (lf 1022418281220735008) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 66528037642341) (lf 8560118003799113007142) (lf 66528037642341) (lf 66528037642341)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p31755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b127dfc25f18793e7e7cf80689f7b01a47cf80b49f7701cc03b83349f731a3c3b748958d1a17a2429c895118e214a7dbc8b111153ed639f874305f210e23cac8bf0f2a01a27d9c961083a25a27c3c0691f0e089a7d8ced507593ebe44488c711a53eb60b180869f570bcc12d4fa990ca1ef646487bc9f1f05a47c748b591a222d4370499f9f52267c1fa89989f530fdc1fc89fc9f4f14bc3cbc79700d13e961038f939f261f027d1c8670f67232c3d94fa180d202b47cfcf910f253e763ec820c8f3f041409a417782ee1e7a7cdc04b009a0ec27ccc70d116f231c45b86e090d322fc4344f978faa1ea646487a89f2b081c4348f93917e1f627c8c8cb0f3d3e3e07d80869f1b03f40434f8b8f3e232c3df4f8980d208a47c3c7e30f251e5e3cb8125114e1eda76cc0691db221aa7c2c333010d3e0e02483128fcb22fc3f24f81865e3dfe348830e9efb39bc38386270e8d3dee0bf8e79881239e27bcc35706aa3c5a410c821105a21e27bbc73f0e4a1a4c3b74f5381f6084a781cf530edd227e31c86a11e06227a42bc88310ad3dd64168820912f22c444b48db91b620643afc7370ebe1b5c1ea4f739d3223327b8c6a3062a0c2a7b7c51f0add3db639d816f0ae53dae07f8517010a0cfa7b4c8d110f93d9e466884f91ba213a7b2c71f0d021d727b1c0f1019d175623785d49e1b1e3c7864f618c323d7e14083c49ebb14fc1d84f5b894a021a3e4c8c90f913d663ed8f579db201a2408c8bf1021228645088d110a1205643d88149eab178430e4f538dde0f9a7a8c67b0eb9228e45186388edb1a3c3b64f4f8e4e1db278cc7430dee0d541ab8f190b011e2e3c588ce9e9b13dc3524f4b869e3be2780c739095e19847804f49853619427a3cf170ca13cfe0bf8f3e9e8b1d0c14d842d0d2e0f9c37787749e8319dc7a04f43852a10247a0c0bb05a521be46e886e9e1b1ce42b985710c5e3c323b1c7370ec5220643e859e90e31a1c3b1478f8e6a236c46f878f0f1623344388f408f1b1e344404edb80d23b6c1df4f418ae615c431386cf0e8d3cfe3a1834f084e0fa279ac6631e6a1d7279ec743085e1dd219dc28306690cde19d807d066d3cee397814507611536437878f11521a922a3c54d0dda151a79cc7370e8e3bdc79bc7370e3e1a043af45d98b4617623a8c6610e0e1d4279acef70e993cce3bb876e9e6310cc3b74f2f84f209cc2e54f2d8b5616bc12d4f2b898e3ba442286db1e531e3c44f863885cf18e417388a111a21ff2793c66d1bae0b3c197825a90ef1e3443b4f258cc23c8e39b8f1f0e8e3c86466878f10de236c7464f1f89621a1c39b86cb0d9e1d74289856e9e3b23444384f1b89763c6625c802c9e2f12dc259802c9e2b1d74289c51310e13c4e37c8f11814a112408e802c9e1f3bcc4704f0d8daa1d72785c5ad0b5e00b2784c7210eb9212e458884a9e0f238c3ae4f05919e23444554f0391ba22a2780c8df0f1621c446d878f119a1d1c367856e9dff1cdc3af4efd8b521c4433785ca9df716a43398eb89df31cbc0a283aa9def3b8c46d4ef58dee153a779c8c7112939c673886389de303dc19e4eef8c7221d445888a29ddb02ec16a4eeb8c5218dc35282db09d91d7639b875c9dd315bc2638ee790de23744224ee590de3b8e46e88cc8fff22c43ff4ee181aa034c010807b028d3b7e086812e9dbb0ef40348edb90263b6645387969daf0d4c37c81190755177621f847e85ef01342ee82f704b53b5601d8273043208fa1c4c03502ae14bc094437f86fe1ba41c4420982a6041c09182091da71ecc0bbc8cb0fad05d60bb800b02e93b4607082048223044c08886f880b7017c02d808d01593b3e1a483e69d9b1cbc0a34ecb868e0eaa734c72d1cd13b2624f85109bb7123424b8dda9d8f00e40b380869d8b16ac2f186509d87086411e823b0e2a0e0a760c21904793afe02682910526096a75eceb90ca21d040c94dd784ea09cc1674dd39ba6375c2488dde9d77111423e4dd3893212546e94eb98e860a543284001801e000429784529d6f013413b80869d6b09b41dc4eb3852219dc25a86509d63127c28a4eaf809e12840434ead85860cfa755cd3b0ed634e2754c4a70d6e187a36cc6dd0db21b5c31c85d71142234444947e391961f8a753c16904253a960078003000201a423887911077232441d474f8f1e23343a74ea38e6a206440f878f0f1a233443b85710ae61b3c313874e839b106c06081cc9d430a5416a81a107d93a7e39e866f0e221d6274ec4a7010d3a6e42686390f1a229274cc8dd1031144e3c588de8a1b143403f85129d2f13d425684c69cd739ac2c04e9589ea167a73fc5a10e1a197c73f4e938152088416a45c98b521722748c7c1117e1eb2747c72f0df13a3639b868709621d7436a856e9d1705bc1ee4e898e9a18a41ea4e878e12198c1fc87489d0b1cdc3b087630d96188c3a44e8391be206e468881a9d030d0c1ea4e7f844a16ea73ec4a50c3d39ee39b886f10e21e3c3c588cd11be1d1c311875c9cf30a541f54e7782de0a3c2b886df07b939d639b876111be1e2c43884af0cca39d436d856e9ceb1cdc344828b0ebe39ce31c88df1ce323444504e6f8e7214742b743d98e7205bc1ec4e6d91ba236a735c5270a5200b2734c5ab0d2a09642f64e67888a1212732c7290ee9186603d8081067d185e30b80850c31) (ReplayFast.packedGroup 6 0x237c81850338e8e188c3ae50318c5e1d72817c5ef08d6179a816c8770ae140ae77b8748a053087411d43d787ea0f5a813c43f08f90f5e3a48f7307ad409634987250bda179c13c8620a04737846ee84e31a0d40862978d54a03f3c742b7501d8e0e3ef280dc453105601a280cc83f1181117e338845f0b91405e45a88dea02b0ecc1c04ff58cde3fd2809c09d019940463c588c2a01f0a1430d48998dfe17cc3994863852a0fb242bc40507d914de258851f1126226478e885710c615d427781c50a6d40363c987f3048d402e4038792a01309943ca500785360f9a802c09d01a9400e3c98807064d3c0e32e8f02a00308e41c04fff91be3c747374ffd9dca1d227fdc6630e91237678e878b11b93fe60828ff7826e1ef43c44ff58e2217227f6c09d1ec53f5e04e80ce9f7b19843a34fab9dca1d2a7c7cee50e8d3df607980d29edf06ec2cf4f39895e15ba79ac2830c353cce258856e9e6312bc2b94f2b8f26201c1944f278cc23ce2781c4510b6d3bb614783dc9dd703c40694ee98516228a737c4af1cdd3b8639c8f2a9d8700bc7de4ead8d163baa750c7391dd13a2e3a18ea09cef106c73b4e898e6a3a22740c0491fd9381e2d48e069cd71cd479a48dd8e6a3df246dc04d1e4d23463a08e6a919700ec76145d58e461752464c73f1e05231e39d8e8a918b168c7eb48bf8e7e236a45ec73f1e6122ee39d8e808f3f010c3cf48b9809a3eaa459c2811f1d22c639c8f6e915f012c77048a78cee3bb2448c73f1e6500062498000910f03dc75645b78b4216da091c031024508a60198228845700cc11542278066089a22ac03508a9114e01a845288af00d422b40b1805e02c2059c02f016502b601780ac815f00bc05740b5805e02d209bc043026d04d602181348273010c09c4133808604ca093c031024d030e02080c2818f010406340c580820312064c041019109260228248849701141254247808a091a127c045049d04a6018812888b300d422c424d808a0932092c031024911ce023847288eb011c23a4471808e11c223bc04708ed1d8639b87608baf168c2eb484791a2211a441c8d1110d1e6646e8798907f23744484017914e005a41ac8a710691fc645387f08fcf229c3f347a3914e1e8a402c8a710091ebe45387ae907b229c41f4787917e1e1a419c8bf10651fbe45f87ee8f8322fc3e047b5917e1ed2416c8bf1079202e416880a8ff720b43fd47d3905a1f4a431c88310c521864418860909b220c42648a39162228a44ec8b1115d222646388c490bf231c42f4839918e2222415c82b1071226e415889c90db20ac436485b9056216a421c82b108521ee43d889a904f21ec413480790f6201a3f9c87b0fe51fa643d87e88f0b232c3c24831919620c23e5c8cb0f951e0e46487829053232441447eb91921faa370c8bd0dc1229645d86e08f3722e4370479991661b8231cc8a50c7101a63cd80688f271e6403447918f2601a23c4c79100d1005e3c480168f0f1e1c00b47858f0a005a7f9c4510cba1c2c26480a905aa08842dd48718e6e21c21eac73b07a90f7639d83dc87af1cec1eb43db8e760f6a3a3c7350e8d1d3639a874c8ae71ce42b9456f8e7215ba2b8c7390ae115d639c85748b7316842dc45bb8b4216ea7e9c04f1fa53f460248fd09f731cfc7dc4f6380923d8a44ac5ab11293d0e33b8f429cf31d0c73c4f7b8e863dea7c0c2911f011db639f876c9e9f1cfc7a74ecd80963b3217bc27505ed3cbe2d48f2e9dbf00e476f45dd809e17727f8c6871e113b3e3a18ece9d77013c75d4ec184e63b02754c2851d51096e026825a8903013c2404485809e121223fc04f08fd11f6027847c8907013c2414e67809e399a3b8c73f0ee11dbe39f876e8ee71cfc3b947758e7e1dd2732c73f1cc908f601d823c87df1d0c1f745818e82160210fc5af043d112e2d6844a81a3012406840d5809203522f6c5ab0bd9051e025814681a7012406940cd80920332067c049019d02f601b80bc825f00e409745cb8b52172a2f5c5ab0bd517a62d585e88bcf16ac2f3423b807608ea121c03b048508fe01d823e848300ec1204463807a118a230c03d08c1119e01e846688cb00f42324469807a11a21f3c74307cd0fa63a183e887d71d0c1f543ed8e860fb2743c7351d0d17362d485cc8b9f16a42e747598e7a1d627eac0491fa92d0e39a8b42803b00ec00e4f2d809a3cb2450c8a10c713fbe15682a9198d1e0e3c180169fdb033404f8feb814219427f4c06902461ecc3c94dbf9b3a36fc0dd8d109fcf2b344f4831913693f9624085ad088e1be27f1c6f9023e3f6a7f0c64b05420a7c37c8fdf8a4614940164fdd9b9a16747244fdb8c9619240538f0a9fb3112425e80210a553f5e34085d69fab03cc7e84fd3888a11fa7e8c0a1019d3f3e17782ed07513f3632f822505653f2e1a784271e752d0e39c87371685381e2d7864b047e0b426cac4ad09ea13b26b2cd2105be381a00ec06f003a08fa680cd011aca07146ca474f8e6a1d3a7b4c28f083a3f2a467cf69119d3f2e34488558e6a21527e4c7050cb61d2639a874890130d9415988090ff322c43fc4fc79bde35241b08e2c9f8b12c47374ee38f9205c23a5c7350e953a061478e8091b710a47dc48558e923b8c46d4819916221523a7c74f10313f0e1b2888b911622c440447f79112231c3fb4fc18c8e)) (q (ReplayFast.packedGroup 6 0x16de37f85b6a38b03dc07f84e0a3871ad435686509e331bdc78c51c18c9e0a7c15088d0a37f10a473251bd850a05a41e251978eee465a8ddc27d048546e6013823ea36f07bc2cc51b58cd2101c78951b38e42147c81b51b1a0561d72364c51f23591b1e364863b0d8d17562d185d4a35f05840a351ad8e8e3b9479951ab8e5242b27b7c4fb096219f432a874711aa233446b881910de1e342768f6f0ae517ee13585faa353162c3ba483f907e23328d3c8d5113a1a8278cc58109763c627cec7951f39469625684e8a043408472d50ad8e8642b28d1c7770eb1468613d8334a33f038c19080ad1f2220028cec733111222b28cdc34f07cd466626284f10d7d465e3478f4ea32b228c3cd51939f6e21d28c8c84d1119463e13f8242a31b1294234518b8e7e1ca489d51898cf6195c27e86a0a30f0a341ea51858bde0c5435151838e5a1be280ac8e311c23edc44485b90e66088480a5179a2f2238a8c0c2390ce60b3a441c8831155230e2ff85b911861cca2dbc5ff0b6d230e44188c2a1533edc854517f81fa084a8bec34d02560e0a8bdc2d705a608bc14b802ca2f3227435151779cda1d728bac70922e70fd43a450698ce641a283ec74320f945c63838746a2df10d40a3516d85ca091a08bc119022e1be28b5d15f0f1145a631d864509c1459e1aa829f07d9459609183b922c720543dc5161891210f4092914b08a509262e98248a2bf1ef43f58133048e06dc16c80cca2bb00bc0728788a2b70dd409751598e2a173a8abc8430f8d3626297843d08a51f8602380431b111806349877486471e4c40383228bf7011401982170bf609243f587e10f121804114515588a6454e41587a6a2a303fc28b514f81f21452863c081218d45361328ec29393128424147738d2e10dc3b949c5938a15742ab89c2938b27142a889c8a29720ac3dd45fb806617ec2f88f88a293123c3ca5147810a0cf277ac72f028a3bd479d51458e5a1a5412c85e8a28718fc32782ce875f09a40198043029e3d5a1d3c3af0dde0e9a8a0c157020a14d409b50fd81da43f289fc5c508c9046e08d86f8a27b0414092513b868e1be210ec21d047d019e2e1823e80cb01940308067044e1fa43dc87a52273048c00580aca25f0194030800d002244ba89bc399071a1be289ac39d0df144ce3f487a4a2631e84056512f815a4324092512d820e0492895c53f08f944a62698460a24f1ecc0925125801602ba891c22b2243092c3f587e0a227022c889511f9f221eaa88ec12321aa04d288dc07b0a1d446621f8460a22f0d4c01651158116031a878d0f10f59444e06287ab1f2202ba888c08d015a05cc3e4879ca21f025407680cea21b1bd437583ac8ebf1cec88688a3103a238c3af510d8da61b74885ceff22133a0c1ea510784f608fa882c27d0479440e0f1910181f63a9a7adc03d1eb543fe2e28468949b267c50a89b507e6293287ec095017943ee2908548a1f31c2c38686ff145543de36b83d4a1eb042c09950f381260312878c7c1026534f60188035006634f2877c261049943b639685eca1d71a241478854a1d3125c64c50e78f2621ec30650e59fbe1522871c6f70a91438610b8226a1bf0afc11e50dd977e0d8c61350db85f203c419a50d98e860d3c74750c5869e431286bc0ef01a543563d987be99ff071467f50d38b0a2aa2868c26b1ead433e37e874aa19b1c1c7fd50cb869e10a41f450858cba4212864c7a30f6d431e03d833ca18b109414d83eea187111c29550c1895e132285ecf57217942fe38d87608ed310b43b450bd90d6159a85dcfe107cd41e61a7842520f142e612c83b0a16f04540a35079853641e480350b5852a10241f350b391ca235c3b187610c461b2c3a350b18c8e0fba1ecc28f07b142be33a8758a15b0d3c37c50ab8e3641ca851c87910ee3dd447290a2a15308842dc50a7844a1c342dc50a588421d82851c41f0ec61d8431886d707b9427e210909ea1430fd445d509f8d121d8a84ec7070e953c4e389875891933c4c4648758a137157454848bd8e521a5c45e50998e3a22da84bc35104b5231e20d828f118d425620d828f10f23dd44635061a0c20f6a849c29105a54246148830ea11f1c5437c508d85221942845c16f07b542265488ab50aba2b2a837c429069e1ca4837876ea10f14742b8508588a216ea841c239070d42062028ecea0ff1014832507d86923f84767507b89621a2c277507983460fba83bc4af1ed941d62898572a0031c5480050738e8e3bdc3b050718e2a1722319c6330add41be323906d87de068c1f3506b812a00b2786c6630e8d39ee73d8f0ca0d308e42e55067833a0fb2832c34907d1418e3c78760a0c318dc2b94ee98d163ba2174c0c10d160ba282fc6250e8d417641187b502453d667ac8204a0b73b947b6505981821a2c6ca50578dfa3ef282ac64f05a5414e25880c10d1613b2464c63b0c822322789c6e30dd21dbc32383e68ed31a5c14d88c88ecf1da43b38f131d714146315875ca09f0d241c148638812218a823c68710e213d48238d94a09b1ecc3c8504b847219cc2e750498e0e3ef47728e6ea08f070c2cf504586921be2821c87711ca1d82820c65b0e0a1d1a81fc09f01a940f614a8ecea07708bc16750318a3a40c281cc44308c140de73d856f0c4e18bc3a38ef70eb940d638788b6a0631c1c46e8e7b0ade) (ReplayFast.packedGroup 6 0x119c5db86e50dea0e1c0368baf246e47e2036c6f30dea0a041e2806d02c6047c78547e98dca1bd420a83bf057e19d40d78387034216ac2d48759179e161c32585af054a0cc435e88db0fd205240ac8153078a2eba3f4c5a90b5a119c4848fbf243e1fa45d48bbf176e2eac7c48bba8fd316a42d6846712123efc7d386e50dea0e1c92987e9008a241c1b18c12921348b464584911931241e2d485ab008a242c48389090be630f27dfd2311f7e309a929c5a90b5a119c0748c23190e0d8c8fc47e9a43e1e4c7ab87e90f6e494c1b181230022089a929cbe1225a14bc60f524f86c643827d3d21f18ee306c5d98c69186231bc918922d02a63e262da8045042e03a47c44bcf8d72185a1dfc5a90cea1b9420a85870b5a119c32592490c861bcc37a85ab054a1d1416982cf034202e405b81af243e48d41df861723c209fc34c83590706187403884871e16040c08f839102820c2c066921702b62f3c6228bb31862039c1308fe8979f493c5d58bad04c247a21dfc3bf179e484c0ad8fa718c22efc13e924e9f4f487c7d38baf176e2eac5d691cf092a0114073835924a31e5441184009f4f487c927806f04fa3c2c6208c5b185a040c7d3524f8b5216bc11f8359249e417408381051785493e0258f0b02064172926c7b92473209c20052358c96492437986f50b521b940268ed51e160e0c1ca811e979f487c63b8c4518b22fa45d98c6904de039c8e78153020e12541ac81230f6e3d5c022804318620e545e743bfa43e1bd42d485af0dca0ecc0ac8383047e007476a808504ba3c2c08183bf18ee31145d98c6918623e9e0738495008a3e9a1dfc159243e49341df835f246a2eb4022849b01ce3cac34c914f24710efe200882310221cc41df524d82b2487c6268c8b177e30f4073835f02460114249904ca49703b404a80cca49300ec01b82d4a48f054c91b905da0ba1002922cf570e62204c1df524398ee1bd42d485af0dca0d641c0840121be20945bc87a32483038491fc08d015948f62d485af220d48ee07580dd173548e690f85ab0b52185c0ae9235008a48e45dd8bbf175a1264075869f1e5548e62d585a90c2e0d7c63b8c690e6214bc9014a3d83c20c4a51dca3d147548de91b8bb306ba2ea291bc35f06c2306a91acc3106be2eaa919c59d18dd48c61358265182548be01a8033183d48b624c8495190d3e1e10b8f86a447488c3c8522b81c203a45ba514d808a4532913d21f1776321c5ba8c3902a612540709226a453054c913c04504ca48963ca87910f4244e63d99138a4471ecc094522189be119a90fc031006a2eda90ec0f105f20cf27f4c0311fd1486e1ba91cea433167464c5217808a01045c45215812a0342191c69f0645484e9098c4d04c230f2909c26f04ca30aa4a5c045129630f2606cc0d2423167464b520f8b3a2eea906c6bb201d482e451881d07b5482603e807b0789481e0418085078948165da852f18fd480e2d485ab165e2cae59385f11655480609a8fa90ac947fe2f88ac6a3fb16a42d58a93151a17cc5474a3d8be228f28fdc0d91ead47e65028a0d08a228028fbc0e1011a06e40568177040d47d62d485ab050a187404183c4a39f16a42d791ce96932d1c5a285ff16912d1e2f985f9168d47ce2608b7aa3e3317c62d84c116d147be2da8c06a3db053409a51eb906a1f0a5e9c04700862f4a8f4c0e71e552c462d485ab162617cc58851e78dd61bcc2d585ad08fe152a8f2cca90e62318a8f1c76b0efd47862d485af04fe08fa8efc52f191947762978c06a3b7147c2b851d98b5216b42324e0780e601f407c80ff1c0d475e43d879286470b7c19151d5993a167460851d389a6128c2314ed986620a14360494f80723b624a6cc170b6a316a4a5c5a90b56252c4a685f1129d25463ca8950a017402c19051d181f2143a8e7c27d047d44d65ff8bf906c22e9a834cc910a6a2f5a7aac32f0d813b6608780971e151db63bb876c9a33129c35d80ff0a2906160c4818500592e8e33d871b1dfd255e38a9068926b128449a437d80860df467849479db21592476c793102a3ad240bc6091136205c1de48e99daa47342f2c6730b910df60228d11008e34942f283951a3223a438a88ed09421274696837d1a4523b638a80451a22011c69288eb1a4624d4696837d8e6223b44a38d090a5e0df467148e99dbe338c0228d11072a34642f280471a4a255c2978d23093a23a24abc0451a2224141b08d091daa170c6968731128d23a676f8ce30bca011c692843f11d617044748d2c926b09e47aa48ed8e6216d44ab48eb887e1192435c83510d523a62f280451a220e5468c8731128e242c29783611a4634242e384648bcb011468885e504ee09e449a8d188bcb011468885e5072a34622f2c0451a22011c6928ba31742179403f83a5073a150c37c844708f917962f28d0702c2011468880471a4a012c5d18ba1073a150c89a808711d623b42a988e8a26b011c69284a1126b24d469645438a7a150c37c45e5808a34440238d2517462e842f2853d0a8644d249ac731126925263eb87b3024517962f2894892a31f641054949929225142a989508bcb011468880471a4a2e8c5d0859d1a4e34ac24f912b0a7e120c22385e522693b3676691349dbf057c76f51cd843208ea1f3c355053e0f9a8e5c5cf04fe17228e4c67108ba173a8e3c67705a9))) (q (q (ReplayFast.packedGroup 6 0x44fe252913ea4bb0b9406151cd84e6473292dc4e3018943ce0e290f28f2f00c43cb525983d6404a17ec44308cd0bc617882fd0ca1495e0f490b6a26714d409a40b3816644cc8705255820e0d840915253855602c2928c4a10bc23f4a923c5c31da9490e3c98815077148e63f9824aa46f01fc03e8465246300ac11f522d80660544021849b21a148a60a6810b03723e940994fa3824a3e8c2b252278a7604640a3521f84d20ee2901c25f042e08aa8fec28504fa172a8f8c09f05e203428a6c2071da60492813c49d204d3a7607f8e9ca2530bd412d802301a1440e01a84931ead417625191289fd3024c0614fa78e261c4411f4f898a6a2f6a6ebcdd711720eaa5a9c59d16e92d1e2ce8c80968b02747854af1a1ba31da577c59d17e10e26325838895db167462f4911a46e305c62c8363175d240e06d8b9a8f4b121c8a789088987041c82e438985aa48f4169406d8d3e302a01fc157174d004e33a86e5082a1d6432585a90b5a0a942c38467002600fc0368c07071206bc1698b61077e302c35e850c8713004c20a806d180600fc33a86e50b0a161c3ac8ba709860e241ac836306be2fe48e78bfe898716a42d68467180e192c2d582a502da06841698b61062a2f3c60783bf18161af448184c323ba2c94200c5f916450efe26080e501690e26009806d174e16a433a86e5082a161c2d68467180e1d6432585ab17be06d408380b70712303c30b86b7179e302c1678bfd092248d40758bfb008a09840ab8fe8871301b400985a90b0e16b42338ba723ba47f2036c6750dca10542c3864b24921d6437586430de61bd42d485ab0b5e0a943a2873d033206ac0d382d505a609ec5e7923d01f60d641c18ea7036e2bbc12d852d0a9a0e448818fe300da208c3da87c107122e944a68bc2871316a42d6846707121e948fe891108a224aa036c5a90b5a119c03683bf0f7e1ecc1c4840119110e266458389177d0efe2d485ad08ce1e942008bbf077e2f6a3d2cbb717a20efe083814b026501b62d485ad08ce2fd42008bec807f004c33a86e5082a161c32592490eb21bac32186f30dea16a42d582a50e8a1cf43d2882700da2bc416a82d304f62f3c91e8359007e06640d380fb17ea0efc5768ea6807f0d6401f4af1834206ac5ef406d8f421ed40098675082a1d1457881ab016e06bc6018ba7020e01b45ff83ff86be0554091406d82da192c92483ff239e01b416743ff974e041c60187a5104e1e843da82a506b20ffc09183cb029630141c88bc495e32bc40b687a5104e004c33a86e5082a161c32592490eb21bac32186f30dea16a42d582a50e7a0b541698b61077e09ec91e8bcf034e05a407d835916f2084c576caef15d92bc60b687a5104e19d437284150b0e192c92487590dd6190c37986f50b5216ac2d782a50e7a02a416a82d304f648f45e78359077e0dd40da816901f6084c577825b15da14b42a6910319452bbe19784310efe3e6c3ba81dd03c23f8a576c0fb02d2084c0db87a5104e1e843e085a90b5a119c2d585af0e8a096c296854d083210045768bb7129b052c3f4c1050265100620091fd0a5e2eca2a6c6eb0dea0ec47cd81411fb514b637586f503be07641d843bf8cea192c20a82d305aa48f41ac86e50dea004c15287450706069c01fc4011805004e2d486750dca10542c385ad08ce161432592490eb216ac2d782a50e8a0efc5e787e905aa09ec91e8013033a0dd4095852d18ee2fa46348b6d18b200d424a80e12482056413887a10f2a011401f8c311fb60bd412d452d8cea105432587e905aa0efc91e87450dca1d642c3858504f6004c0ce83590b5216b423382a50a5a2fb45b880e1011a100405687a3104914b63a282a5082a0efc2d585a90cea1b943ac8bcf0c961fa416a827b247a161c2c28013033a0dd429683590b5a119c57786bd0802208c41288110f4615345af8bf101c2130405a454d8a9a056413883b88a9b2da48f880e1011a02c2296d24317e9004e1ac85ab0b522f3c0ff85ad08ce0a940da816d0a5a004c2a6894d16e22bbe48185a90b562bba4a6c5a90b5a119c2d5894d176e240c577cac1157e28ce2fc8abc929b25345194aed98fe28d61c88bd09467054c07080ad001641722a6cb79191603844a680b50982143464c40138b5616a45e785af054a1af4197890904b6004c5bc8c8b193203842608a328027487c91380e90a9a004c61a9229176d004e074854d0982004a2a6cb5b16ca054c2a6401381d2004c5ad8a33816a253691c87a4802716ac0a9801316ca1536022826524a1004e05a87a10f6a20cc091800500263b0c22a86050bee2bba296c5ab0b522f3c2d684670b5e0a9463b8bb318d22db424a815301c214b435e832f18de096c260914d186114b62d485ad08ce31a418a85ab1206130c2968b450aba2c8a296c5a90b5a119c63489030bf22d1c2ae8b248987240c2d485ab24062d445a08aeb16a614b433c84af0aea1304261854c920716ac481920308a22bc4483c5f115dd240e2ff85f315da114459447e98b5616a433a86e5082a1d641df8bcf0b0e16b4233864b24921bd41528745034202dc0d782bf070e1fa4483806d129a48dc4818c7718d2242c2da8c1a921716a42d5890a920748dc37286f5070e491c08189031e1525362d485ab18b2318460b894d06c6242e5198a370bf228d2483c5a90b5a) (ReplayFast.packedGroup 6 0x8ec2e5537582fe0faa9b9d19b0c8e399280cc71d0cf217e42eb90190e653cbe7978e7d8b9639f42e7537186264dbe078833ea6db05fc9b3536b8b9e472c11d536982fe43129b3c34f084e0fba9b2c29b08560fba80fcf090a3e407c46f51799e5222a2854c5ff0dfe194c8bc8ba3062a238c85482cea6c70a142508620a6c319b4362503b852640ea9afc2590e5a45141d485ef07661cca8c2c695061646142f4535d85363b3a9add00501aa027c1f65359821a051a9abc691065e19b436082cf0bde088478dc65b0e0a16e21a6c6f7069a3c6c2c0535584ae087a9a9c22f043d4d460bf934f8692218a9a6c28f0d0a482a9a5c66911221b8c3ac520b8e76482a8e4c2850c4145e633d8653174617fc8bc4f718d2a451412c85ef1ee140ae81588cd0c6247229a4c29523354d1e148866d0ca14d16734928522894d0e7438ef7213d471e1a783eca20f19dc8e3910705a54d0639b8689051e1074451881d10ea0f7436f8574a33b4674351502ba0563bfa850d1751ee642828c3c34307e6461a200c5ff08014c761a7931ca1771d0c85d4ee1895e3b8299dc7372675219e0ab8866a4c7122493140b384be02ca1b5c16706d548d631e9234a29b054c8a6516582aa45927f0c7431fc13f960278fe49d4312bc7504e778e7639da789c40f1e2521ae246886aa2a712448a943bd82ba0ef2984c49b26110c460e283109f4b042c7d252ad81be4ab2893cf2d224d47ae24691eaa5af1c6c96b420980620822465c27311954c6e0a8931a9f1b012c7c6525582aa495292dc0df24b5494e0719252a11f16a4847513382a244ca927c25f249d47de0a691f6a25303c48944ed98cda3b6299fc1530249444e06c91129b1312346c4424984ca092244cc71d11314c9e3929326a61709fc985406784fe019a92fc4a524bd438612f90e09c0f18f470345b78ca616da1c4c63d0711456e0b3915a8bab1a0c2ea512b893e44aa88ac0d92229437e13d90de918b1c7c462479f82961e7a45cc275117122463478890910f0a0444348bf8e5222fa8f8c0f123e10df6020837c91d71274475521581da4852300c7250c01412e38a904aa67b127c7e945dd893a1772760c03b1d814cee2d18e731e6d4ce6214919aa5eb0d3497a53379e2e3de40c183eca66b1ddc74f4fa382ae3e8a999c32f21254cc67ba88d90e954cbe108820f010d472674c83d49e271c5411c88a723920a5c149802d069a04ac1c3441188223c4a996d2810bcd4cae41083daa653188c314910aa64f16443004f5d9cd209647ae532584f608ea991c4a70d764c86141862090d7054421e853508ae21ac2b3531f892e03ac3c4531d884a218c19a4483893e120a8a9c0e5098211648a980b4a63714d40858136a63307947eb43bd8e620ef298bc08500fe0afc86f802301794c560f98f7ca627010c0a88794a0e308ec838823c8453085c1145311801e031a7f5c29d060a3faa987c0f3261b07b47eb50ff894a43fa985c5c5047d4c26138930782ba1e52982c66d0d854c0e01a88330f2a0024229530181e2404a97fc1771da144be8978064a5fb06ec7f452fb847a00ac89f52f98c76191c16752c781f24b1a74ec2831d39028e05280a30ca14bde07e8516a5eb0d2c01652f3805608f282ec43f20b94bc6079850ea5df19ac32852ed8cc212bc2624f8d82c23e32975c7271f7141163a19044a5d3061c0c18f0aa5cf0bc4972c0f11d014b8e25684c4a5c33c1435250f38b5a16ac37986eb0a8a43c624f847e862343cc08590f086130c443238308a5bf109c83f48e791ce1d8a96ec231043d4b6e46a8fb70b754b661a79006a5af1bf48d852d58d1a179a969c17325a31f243d847e9820a1fa289ec14b22794b3e29f8146a59b3e4493e52cb8cce172a964c02908f94b1e26b80bca58b020403e8212a5871eb47f452c18f8604ca08dc11d02354afe04580d9015d4af61a9811ea5770aec3284471887a11c295cc217048d4ade03e808509b6143a95ac03509223d5a959c4d30a1d496e049925aa56300bc0749269829a49a2957c4bf24f94ab60e4925aa55714fc81352a98946135c8e852a783e6443a952c1e1221d4a8e25f80aea5431a64286529f81e6033a94ec76b0b314a6e046927ea5331e8405784bf08c1487e04680e51f3e49fa16bc361243d0b36166864105ad4a5e26d91d0a52b04dc8ab8474a52700a489f52918e5a1872105c59d04154a3e8788fe8a3d714bc21e914123d6115a8c1c1a1023d449e013825b06a6460a433c567224e219a946c20d22721f5a4a4c59d12920832945c49f08f911962528464a51303bc0675287835e0b4a2f2c23b0bca08fa942c4a108f949b69368122a5071b8c1cc8382a11f0d1c8475281887e1274230527f81ca1304057527d811a02ba238c48b08e13e960a681b91f4a04d293dc285010d49e60a7827102660ef493bc8150f891fa60a581250f621ef43f441d183a242da93ac08b01b20312939c1b7042549c608b8146a4df0494936c7b324d71f5c102439b87360e8c37c43938fae08321c5c39307161be28a4c28507890dde02391488037006400d808686d30ddc1b486f8a2733e4489c516382aa0d7c75a9163025149a602181b91eb1499e07e850ea4cb11042315263808e10f480d4379850a18721b5c12f06d60de437c526182a644b204cc0990136194292fc5c508c5)) (q (ReplayFast.packedGroup 6 0x2ae44f18b3f1176282a59fcab91f7210cc4f1828f086a25e420c87290e7e14848478ab12082235453c87ff0e0203043458b3f05d617bc2ff85f3048a2ad444a8ab2967f3edc7818b3ea22f3b7c0da50cd91264d047dc4fab9f7a2cfe2c18a64930b0fdc86648938e521cfc38093ab112610642198a47124a24a455c8aa313c622ec50593b3130922ee1fa88ba930b2ae455891172081224e7dc88930e02261459f944d0e02224c4c28faa87b305bc75183d89f57291c55c8aa3156a1e04505897914f22acc32a88bd07ea0d0c0b784b10b464d344f149858a661a3c5238ab91546282c4c283f51f55514677290869127224c7dc53eb8e524d627dcc5531535224e9d58fb9289a224a59fc7290b224d62449c89315712bfe32988a291274eac7dc8729068e1c0455a86551546237459f874711260ecc46683a910de091457f4fb98a661ca41a38f9b0d1e19b47dc8a4715722a8c9f8898527d62ac257fd3d715fd513e74c908aa89b1e047bb4b3f8caa1c043a388d3119a222443793d1167e2bfe7e28afea25309d4894544b84ea0ce2a24cee910e926168438fc502de26129d5ca47135a2ae455183f7219a445e466886f21073f1453c43d988360f62800c18b10c5187e3978521028a16342a445cf8b164ea222dc351222d007e2078347275e400482589570ce64eac38a85cf0e5a0f041e1845b0c3e007c043833321054d5e1489356a88f19b49d4843305220cbc7c0858f221e0b4aa22ce4d0e6238b2924c64f097212ec924802ca8871c9c37c42338b9e08caa20c1a30b014d663b893590ee950fe290858b0b0150f62149340a84700ec01c8386a3531c9c8d453598d1e1e029a0d4230b161e043478e64a65b057c9ac52879ffe1d822e4c68d0b913c5678a8e6e879b1cdc147868926821d7c1e691948b93183c99685c8872f0d1c3898669072e0cbc1489287070550ee0b790a30ae10e5e00986690e7a10c41978691211a0a44848830b1fd60e5c25e84490df1466632e8451095e1a3c3348e6f10ea3edc42591991e0546368c6846909461afa8ccc5ef233150e643b8e6ea86f06449b24633916e3c743195435881a3cfaa19c43126bd50c63968894a85f09cc12d4eb38e821a447595331880a4b6245dd33111753d263488f48a85b39042978d48a5bf05fc96f53478d224d1aa15c5490a8e148c23f542984ea0cd2a13c29d271150962c79414a8471c9c2c58770a28f01fc8a34f8f9f1e3f127a7c58b1e9d508639484351f714e4e2c7842f03224e4aa0fc7270b223cf2a0ec18b085241faa0dc40f2831501e410908695f70d242029406930b2614a088afaa8330cbca0bc2911e81505621a8e64a827128c2345411886a503e2c88e64a693102c9a4535d83f21dac0fd4407880e4d72a06c40d25b1502e2069409852a4ce2a03c42d200d50161a3812d07860e0a8acc6930bcd423633a801321193a6e3458e9b25c510de39386970b2210da2e7c03d0076173a119c23322b14d76216935ca80710bc9f754018e4e15129ffc44d26d54ff62178f7aa7f71a5c21bc4370ee94fe616681af06fd4fde2d186830962228a9fac1430a4a047a84cc5a321313f863978fe0a7e7058c7af53f192ae1ae484153ef82fe41fa9f6d2810b914fae7729040869b0d349f4c6490df10d361a5834ca7734bd437c51858a364ee212ac25523094f9e2da845490af0d2442b536783224d9a1f5c42b07d54f2622893c8a7cb12b445153e38d16228a9f0c08504b54f7e25784c6a7bb062c9a753db869e0fba9ecc21904b54f5e33c85f90e3a175a280c50101c21a9431784c69f2f3e5c10353d5820e048a9e9c031006a14c242cc859106611529e8c5f90e3a1cca858c34f085242c48df537388524dca9e7c4190c014f360b79394a773168c9dc53cb89ee4b8a9e4c5312182048405481b4a78f10c485c53c5a32243028fec5210df1420e20787152096255c11c9083200247f425282cd01723b1a9e1c02b08ba4daa9e0c67d27794efe12c83a8a6c745149b18e68918703a47d246d78cb208942ff88c30b721b5c7e153bd89ee1a82441c8830d414cae9959390a77709dc18453b98e4622da9dbc24507660ea29a9c34b26a5175628e867f051e1cec32b9391273a1b4c36e85d4a76b1a4c39285e8a03309141d990188bab1cec4398879116e3dd431a83dc8a6f11bc29b85d4a71f3c4c9c753b39e264eba9cec4af27394d4e1499352a763110c9d5538f8b5219cc825938f27554ea634b84331cc945668ac93a90b954ebe8258957211e4eb622193a8a757412c4ab93a9894a11829d3c02903254e9608d8192a1071c5484153a382c645229d0c08100f60cd29cfc0f701794e7677793908ffb0ba49ca8f1d0ff94e6e33288a2a7330a0419a4441888212f29cbcd7d037e346a81ec40320794e5628e84b10ae93d3633e8f4ca3830a6c1f54f19a3823c641f6539387de191c32787750dda16022ddc70b08a216ec9c8c51d27213fce7db884b1fe5230e32988c2a72312bc2ba45bba32616ea9c7c4410ca108ce119802ca5b3109496c538d888211829c5c06910b6140a9c4c04f08f600b29c3c27704b54e163228580a7073b04185831304f64dba85cc72d21714e0628e8574a6ff03fc19f537d889214aa9bdc30b1ec60c4a2efd1cd0bbe172a9bcc025019d472e8e5861f0b914dde9b58085094a) (q (ReplayFast.packedGroup 6 0x4bb6249849725d94f8e7cf9240a7a312bc45145e99dfa47342f453cd87ea285a491c33112451b762d486dc9e931d0c7a453c3892a4f9a9cec67127850ef613883bca55b024c95650858e1642122ecc71f0bb1423639e908c9e071c2c781535586a24d52853c65f214d4d2e3bb934aa2d701148b547678e861d9a80ac6ff20293f0e32f90a7044a3f0a9cdc1530f2d4e5632e935a8edb1b8c3b651598e4a456231ac87310f222dc7ba863507b54dd620c889085e70bcca14450181ce14029adc45125c713d497153418cfa13ec350533b8cf21a8274dc45109ea12b41478e9aa65311342f78ff4a64f28444e9831913314a1e137919ea23b041488e5201851e0f527a6c6571e992c6e89e8d48961b2c6c2ab8b0ca34b160c5004463887e118a58bc557162d28f60f18a3c9eab19b43488f54a32b1b6c79c518189f61a92885c4fd0cae1a92875c67b0d411d5e3438756a16b13d48d250a982a24802852c66127c942662d0865d0e761a2414788a2a1071cec1468659114541ee0738f589fff3ffc77f45eb8d1a17aa817c6ff0cba16e2208c67508210c2e1488691065e0c2a80cd04d024d3f36148830c9f7318fc32286c09f570adc16086508bcf1844395868d08f2179a7aec46b09d13c56060907a9e130a5419a42338e2a08ca76ccef720812e2e33686c08e9f1d3c1ea48938d1a224a559c293261526169c485ec925319543a346858b461a14777492785023b1a2efc6e30bbd17ae333860f0bd524968758ba2924709f497c8ed88bd74fb42f548b5895a1a8481784e8914b19a438885c884ab0a6412a48938cce42a2445c4a70a1d202e147902a8ffb0a448c047f985361fde20693748f371cec1468757895a4e6a380c1450e5e1b9c2a446e18cf63c22319c7390eba238431988de8dbb16ac36cc6171951180e3fb8fcc86cf0894853888b06cd0f463bb88be879b1074344828f22150e5e29090d886831a2478a401f872e007c1a0871b1126291c20692d9286a278c4bc90a511be3c7473788a4872f24a4449401f803e16144494365916e21cc2b7401f9546007c449841906821c6c2c3928714c9007e55183410e36224c00f867b0b0e3c54532401f95461474493892306821c6c4498701156a19a42c38a65095e007c1f8841508261d5c4d68a0b051a19941b2834315620e5c559872d0b910e5e39b83cc803f2a8c00f8fb914160d0c28e83410e361cdc38083971562168445b887321050e5e44983410e362ad4334858714ca1cbc38885c915661a0478a401f9f72224c55a86690e261c041a0871b1546161c53284af0a3a1cdc39e872f072e007c55885a1116a22dc46f88731d1a29e200fca650e6e007c2e489ad15660a3433283cd8b461a048ca43978e5e224c55a86690e261c041a0871b1546161c532898512f212bc28e873d0dba0f44558865d072e278c20e83cc872f299432e83471e7609140a28aa3095e0e5c85c89ad15660a3434085f30db10f4636e8a65095e1cdc00f85c9135a2acc14686650d024cec1e8939c86cb0d0c146871b0e6e168432f82250f361b847db87f910163dd48538fcd056a0d941ea86050c06038c1db841d2005189674c88848683224c55d892911261ca41a0843511222ad45c59435148e1ff44f1828f14f21c0428e84b11f7229e433e873b086a1ca40a293271566168c38e89250c4a46525c5c657114924961a38ecb20320ec23fec4371f71175638984130eb10d061a0843313c63eac4498929083225e4380816f0ffa175455a47fd82de0a3c34786690eee29e49e687fd10ea0c5440c86c509e2414a1a0c9790e52224c4488ab50682278c4928a47069e42d420689ad066e432c2c283190cb205b4551873913c625e453c935b018212c49ca8b8b289124964f18891156a25e43808925125316145514925883605bc2eac5d5114b161c53246258686282a1a0c893281a291c7dc873b0d2e4ea4394889311222ad438091a914f22a8c25893cd0a3a19f4494892510ea20641a0871d156609647348f5d08d611ec277845b017e0a74189434190ea227443b8873124a4ca41a0835106a6229484c8625156639a4a138f70a65321cc4448875112e4d7c55993d7276e4f42875c8df1036461a854c60f0d8140ae34584ad1e513eae2148a46967f12c49f1489391262ae209ccf930271261628e943a9127224c3808b3f268210644c284251576278c38d8faa930b4d0444989850e022aec38d902b0832291c4bc8a0b08620fd41a189e3265243aa815c71b0e02291c8158a0aa11f191c1694985a6822cfc449870115761c6c4c2841912f210c44f18fab8d123bfc46f878b1f5526162a981b711262cfc9a08abb0e36513446f878b0e023ef455d84190e82291c54d843914ca2614290872f135a423c207941b052219dc55890a9156951369d58a78a87b1bdc22d84b90b014d069a08fb8a69b11742255341a6822cfc30f934d069e062c800897920fe43144d68a0b2686278a0c4c189097616029d9c25326f54eae343875c918b17cc462534d967e187c9a0871b0e02291c4bc841f0b0629943309072a683224c55d50cd8cda0b4a2ecc6810bb140ae20f83f506864ca48159174967f224c5518abb0e3640c2449cab911262cfca1e8fb8967f224c214834f216a1c045518a79135a198c7c748ed84da23b2449c7011126433420c8433148e) (ReplayFast.packedGroup 6 0x2a5415a8afb2022168432d89dd20822354466886f14e61ce42588b3f112e15ca1b9c67d06e53bce250847e9d37168474d4ed98cba46447814b158cda4cca405c73b10150a8e10d82a28e2b06cc27042b58e2a0ad454b4b01919a21bc462cfc51509230607882f52851226600f8a5e86e717fc9de42b58e020dcc808871b056a1a1c46242b58e2a29ca159c2b501c60aca38ad4630e01144e37d86e928650dce1b985830e262ab454a87010e362a0c7e2851327550dce380871306e6518c54a430b84b20c2a1b9c3730e02404438a871b1132231434386891db1226637d90110e02226458a87150e361ba446084311602407446988cd111239b49af875d0d0e29f2580c4310dd229a412c8f3b0aa62982460c8990e02404432d871b0df62c044ec88c1147d2c06380871b203a2334736875d0d0e1a244ed48998e02404432d871b0df6290c44c89dd1183107483948998e2a1c0438d86fb0dd210c444c8a8f26be09644608f3b1cda2a1c7f88a7286e70dcc52f8a891e4a29ca1b9c3730e02404432d871b0df61ba458a903114c62a9c522901d20e6234c20c841d11124d7c4f043738e021c6c80883c706e62c548188a63154e407458088cd0d1245da1b9c7010e2a1c6c52f8a89084e3c0444c83730eba1a244ee4ed98dd250dc4ed4e9b8cbe3ba258aced91ec922667b2889911c12c06522946913c1231676c875c91332224779870120221ba437188c5276e226238ac7010e2a007c37d90110e02275c580865b0e3625d420f90729603290c3898a95160225d244bc28927c91c5638a889712fa275c580c7010e36404437d865b208241cc4668419084239b47b289dd06e71ba48038373151d225e38a9011112e237c3c5904112fa275e3898a9492fb157438048978e021c6c3b0841f0e4715745214715a0221c4c38a88df0f16260432d917112e91c56380871b1eca1d743b086230d12106438087130df61ba44be898112ea258444b91708e03275c9988a4b0e021c8c808947326ae3f244668e991cda43dc20f897e8e031c8c80894730cb62c0455587130e462adca39901126ae3f244eb87150d2223544258fb71d36196c37381810b063da42c0863f09561c0458a8ad708a23c0c26285ef09e21dec35f4b1591aa212c9ad8a6c8e031c8c808947326ae3f244668e6d15f23fc43808b149ed32334736858d1ed22be47f88b149ed3196c7b4855115f93da64668e6d11aa212c9ad8ff115bd275e9ab89d70e464044a398fc9119a39b48ac49d78e464044a3993571f922334736865b0df6275c7b489e693af4efc4eb89f302fe21c420c907ea77f1a243b18419277e05fc52553578e4651cc808865b28f22a4c8b888cd1cda4d5c4f38a4b27af1a249eb5357a8f2292c39190110cb62a4c8b888d51f6e0fc474d87150e260fdc3bd9357136551e654983f125be1c8c808865b28e645c44668e6d25b24562a3bcef70ec546468c8935aa8e73a6c56953d7883a1d8a87bc7630ec218c487b4e9b956e1c8c549947315024f5c808865b0e6a1684a3b85cf0b06279c74d8a6ca8e751cc55553d7949651cc55593d728ef2a4c55b94758aa22a7aa39ca810e46404432d86fb1f1e2a4aa38c28f167d4efe83f8a4aa6c701fc5a5c08304252cee471909e8c1714742288530899312bc28e865d08a21cdc2d094611cde21d44398fb71096228c42f8f0309921314340853104d6126407281570c151c5654987130e2a2b42424c55116751c568088acb0ca645c44248acb0cf62334736875d0e422a7c4248acb0cf62334736876316961c542c687008e2b25fc20c88491eca1c5484f89e726c62b1a5a5cb4b155545664f3909f12fd3d76390903096971c8c808865b10922c067918a8095cb19ec3b1484995024044391865b10921bec5498f8f28e11c8e3898ad08a6f1c8c29b48498e262b4454988490e261e02424cacb15a6404438a87131092162482088d510963edc32d850d15ca2b5c27d8e610aa2162c56f4ae588a213f4781935b1cb217bc2f888eb22b22c12424cacb2022196c5698ae508a22c049e5867d09ee12b442488451072213c78185ef0be22d2c7ae9158a6c74d8c9df54718b062aaaa37c51d0cb646b2a36c10724db054c93653c98a3a4f22808c71520222b02a35d4250b1e4e1273bc86f1d3239da808d4630e2a2a3244bd01126bd175e469888911aa225c38e86fb0dd21b8c2eb93b70e6551a621292d906e70dcc9df4621894209fc31054678caa45c29ebc58b27ad51969c88ee520394efe37486e3277d5146a289170a8c7157400f53d78dd21b9c202818b07da193c2c04ee39dc61ec280fc66b1e9120fe32a93d7107e1d1a597d3a11ea52cae258901e96532aac2ff8aa4964b2c9459785f3165110062008b2aa3af2a4454685ff1525182e8eb860aa8c339bc8c99084a1673c04859876110ee1b5479c53a581464e92a2fc0fb067d5176864913ca8b70454a2cc09d032549ee253927aa8af34ac0df8d90a03f1a1c80f53eb886a4faaa2ac71b0eb923763b188dd11bd514e3678746a89b1b0c36386690ef53e1e12f8f86a893022c0614f93840e3e4c4a654279a8614bc70f43eb88120faa9f6cdd90a5e34ea80cc157020e40629f3c7b7024d4f16781845127890fae14d817f07d53de633593650dea3de47a453e582da215a7d7c51f1e653c6e78d8faf2081))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac37280831fca450464254cf8dd61bd437885ab0dca01fc06b80f31fca533c3c854d3836e084c60381b9261a2fb2a68c1b729a22e5c07882f924b22fb40dc8ea7180d53460db81bf2202301aa66c281071e3cb41ca82f518fe2f445cb81cb129952fe02282650f2150a60228043186a0e545e8541d8b5216ac5e78c8c848b0914a1480fb07661bac37a941ca8530ecc0b0910ca45f039406c8c87172e012474e480d901a48bc0a48159029e301c5e8804b021a50a40ec8f52a45f0ecc122922f22194036022900ca45f52fc406803904c60114025810d1e160224a6694d1201b307c9178217201953462d485af21be2dc40178f9f2975533612286f50dd60ecc1d4880d02be035ca669357180d52fe2d485ab090e3234a5f8487121203fc35e8514901b0ecca65880ca99f321c2458c84a99b036c0708b9716e207c417c809501ae0332a65c6f50dca0af41c1923c901b2edc0aa8263183e085c1b082470fd620341dc54c982aa0ee2a63c48729262422a62c1a918d1530e0d58b70a9830ecc1228131221952fe14186b90c3552f60a98122a977523c15280aca97305f478554b7954a08944d545f5935e17c42fa8f2a971b036c0738b8ca85300e4a1454b584f24642a59c5f30be22b2a7c1d4b3037206ec5c04b47968e30120c6c18d009a190c325842b1f06063637a818ca9672f140e28b84a96300e42d785ad013a043c01654af811a467aa56c1f1023d4d6e06d94ab0185225e37a85a90b5e1b9444b83810706437c9ad54ab8f5252a63ea8204a7274e4c56754a5a94a323aa50d4a1181143a624d90e8a94f0aac76151d38b5216b48e954a59932174c61c54a38b5216b42c18466a9432fec2e98c0e992b325465452db8cb61c1496d9040a93f32142da8c20a93b0ab41588c14a6cb2dc42978b5a992b30fc2e98c94831b06349b2549b85024dfaa4cd1dd174d47be6548c8d0b6a30a20c7d1ef181d06360c6818f1e1550de32586f5286d48362d485ab094e4832a4bc1df1d4d18968538625230d52561429190a9270a0c77f54918c7a1b940d98758a91f16a42d79332a91b2ff41548c02a91703dc161819f082e43149cc548996da31a42608c6ea3bf477c5e0548796c22ff41558bf8a90b08f41b782d2a9070b7c5fd4bc397862e0c0df8bdea90309e412d547f97c22f941558b5ea8fb2fe45ff835d180551ee1f78416a8f3306c62282ab16d951ce134826d18295076a0e83a89f0b16a42d7803b04f63e1411e547181f64d5a609cc130b6a30d2a34c57b0b314ba697483eea86f4ba41f654338dd61bd42d585af075622e488651efa3de2fe2a14c1a5032a3f6aa11d233180550769ab83aca7d3192c31e82d1065e0cc479653e5991e32142608b72a7c72eb42978c46a77f01e403886eb0de61bd437886e5034e06647f153bd985231441558b7aa77330a463183611781075637586f30dea1bc437281db03aa3f8a779c5ab0b5a3bca9dbc19907d94e4e4f58319136d4e1634f8c50a6bf1bac37a82f905ea0ea29adc10d1fb54d5e0ed8212857b16a42d782bd266709ec11e406d981e01b45fe5311980e2dc45f680e102a64f8a8fecc21192616d46424b45822a2d128c8c4a71dfd41f615a942320f945de0708fcb82a608127a5cfcb1e953c3e32a8f228bb33d9478785d8a2b3007c55b510993c20c644d550439c4a37cc1558cdea06b00ac12b847e9f9705fc213834f028a4d941f481ad00e6006481a4f4b9f96109c7a582770e5e0d3c7cd814525be05fc903920926ca0fbc99782a1206b03440fc4e8f88b63a3a2a7c7270a42153a780c68728a9153e025804f0a9d06460c893930dde1bdc7804917922e246c043503182c6495a2b5c8690ad511ce034879510861eb4988847290ab1a2442a501190de1b6c79947f988561fe27f8c1bb1a3d3f2624f84808e9f0d0c384874e9f5f0ad43a0864909764ee27c3c74127d216021a6c2b50e8214842c58727069a50fa119c5270a5218fc1194f778a3a40d257fc5a115fd3da6078833c9dff16ac2d4861c90ab215477f86d122113bfe77f86cb10a93bb67bb825a86ab09fc11e429f86aa0a7c1f74e9b8966407a5a7cd7f037e347259ec72123612c4e2588572958b025c0164a51a08615ca4ebc74123f9214e34c877e89df176442984ee92fb518c5a785511679225e15a803b00720e1242bc17f10ad08ce25d84b50465202e2578e708f0f1ed43c3805502451c4e2ff85f315891c06133832110061f943ca85d7800e089a289c583148913e60228f86856b1c0415a801f12fa0ad615a87012022168438986fb0dc6225c4eb87350cb613e4405904111aa234c466888910de10d49ac859114a22c4c57a9471235a27d436a85130bad2c4e3808557151529465288faf14a5202e4ba89d7202213e482088cd10de225c5218f6d096229ca27cc6fb13ae2c4c74d8a8914e6233458984f913ae404432d85a11dda27744058a5e9ddb1c0454582b50b9e3bb2589c5831511175e58985f30d06175a780d3850ee93bb62ab8a869d373ef452f47d182de422c36f857089f3225c52143738b42202c45483728403106c0b784b1039a080440e88751dd9080610080c10d1612c420d828f0e7616843ff881928e23a6c17482eb20a6194c13084f923d107360b784b1039a1f4478e881b1ddb15d436f8eec912f0ad4a0e8a890e26) (ReplayFast.packedGroup 6 0x53045e840c99f761e82032c5a90b560974138826d1916311c35d84a70c35003600c8c5b02aa26c410280c918fe06dc01885ab0b5e16b42fa87a11006381c60f800d117230d440682d926022e5c0df8c8917a244ac642848d191a13e435e82a5066d003600c81210dea1b941c28c1f18b60554623900d001a06845b8400d80620aac056913911de00340328790a01b192c31e82d1033e0b3a703c019024216a42d794cb188e40341208ed5054a381c61a832105b20b7c8098b96a01b00640908c5b02aa00c437a85a90b5e1b941c183b922ca204c002800b1eae067c24d8b71191602b415283548beb00642fa8c5a9363006462d87d905ae307c7dd835913613eee00c8c5b0242532c623826d02aa00c42d485ab0b5e16b48f0823f1916021451ac37721dd26c600c8c5b02420b5c60f94cb188e09b43ec85f59022532216bc7d9102207ae0aa82d68193070c04bcc89261e2e5a00ccc8d0032025c603815303d6032401885ab1d52322c623826f01ce50a432585a90c7a16ac0d081a316e20b4c51a85f51361221e0d18c68864b09bc1bb41d385a2105a04bc19903d500660f580190f6616a42d781d316e200dc04b90df033e307c6348363032e301c0a9812302060414785804b17a1074e06480191f2240f40e98b9701160c9405641d3a07a221c064920d191607ac00c87b30092535404e8c1f04d6074c60381532272048c15281031e163eec24d88c105b2403461a503d83d6038406c8c07172e074e0b481d31ea5403e17c9258910f0d648e78c1f06c631a40d181ea864b0a9419241eb83d600645f681070f660b0a0f5c1eb180e0d648e78c1f06c606b463441eb97da07ac5b880c900323e4492082a5146a311c192c28101fe0cfc35e8c8c83d72fb40839429019200643d98325180e054c0918359239e307c91781eb04ce09ac623920d19150c960ab94c5020e00643d9812306b20d8c8e78c1e8587055c09141eb81922fb408380190f66301c0a9812306b2473c60f836318d207ac62388870d7a5244a4541eb980e054c5f6803101ce1e543d681eb172e4bf416f82e1186a0e3c63f41eb806e048437986f50b5e16b40248095005a047c9538c888193048401886f30dea16bc2d68c87064a032461a80451de60b0c6238261207a301c0a9910518fe403c16c82df172e01240f59311006e03b404a802d295a0332988c1eb207a032461a82c3188e0984022832500622dc451a931083d70b0c62380c9186a00c40228ef304c240f46038153190e0c948828c7f201e0b7c5cb82d903d64012807cc87201e0c94801510584c2011416e900f200540f61618c4700323bcc7c894c3146a48fca0e4a358b5216bc15282ab220a307a161c0190fc6032461a8ef31f2240f45cb82c316e2022c51a8c07015a0a94a4794cd183d28d681e8b9705862dc40458019019230d47798045064a321c7c8803102a652ec60f92bf04be1e543ec87ad299e070c51a8c7ea99f031427a8206946b534451a42c3a07a2e5c14080c9186a3bcc0228325006216a42d790df01ee307c12f94cf0586067c19a8bed05b2024c0d48c0702a606ec3ca87ad0185533e2d785a921be307c00c87b318d20d8c0d081ab17da301ca5ec107297940f600c8ef30f660124a6a8c1f299e301c0a9903d006e02547858103036631a4a6bc363024540f601880c9186a00643f18ef329aa307c12f8325008a533c603815316e240f463494d7054a068c98854d7983e097c0788281066a0b6480654d580920a0400c8f910b5216bc01d91cf047a437c1ac82a516e244e491f814b17da2d145e854cf80321f8c0648c35183e06ac5b894cd835a31a481ec2b1249d3bce64380e501d22dc40d58c0681930c9464382771e5a032407580df188e0bd45cb4325890e40f2064c0c9072a2f440a582771e5a0e3c63f94290062190c3258f570f865332064c2771e5a0b641c78c7f072a2f442d485af299e1f143e188070f5e0c9462382f5172e072ca2480c916e2138c86f8c85183e3bcc1358c8a864b09dc79682d90b5216ac2d7826704de307c645823d0c2e0a9434c8324a99b53344a6830f0382071c6448c0717da534e077930c80331efc00c94cf872a0e3c5e88c7f129a07040e38c07283b06645f642498492174c00a8474a45f16ac2d68487207a5254645848f21df11fc642503d8b5216ac1bc8908a01f16a42d586990d3e185c645446d83b2084a00ccc3508da00646444f8583ca404a00cc157072231fc3f680310b5216bc7c2900f0032322c24d94bf245e085c60f803b239e09f411e836f207a31a4a0e8b9701ba0364877541d809616ac2d68b4517da0f2c52485d3190a14fc242522fa2da091c5cb82d903e6034a00ccf85072231fc0b1804b008a1fb4142941d183e085c8b68247172e0b6416e81f3019a311c00c809500362dc4243922f0f21507614285a90b5e00ec0439191090e321c3c880e501d643be5b890df188d403e1308265188e50746454f8582c6012c2d485ab00fe43bc12f826104ca307c6238c8b1f0a403a877c0d700fe01142d485ab0f22126c1bc8c8a88db30d402287ed0f7e00c437586f50de216ac3728bd10762052c082894d026e14cca688c4704c23224a6a94d300fe035ca678fe50f222e5c64282df08da43baa69c1b729a6084c5cb81bf180d53560a58105026e14cc37586f50de2)) (q (ReplayFast.packedGroup 6 0x2d840728ba7181e12640648bf904d600cc024803d0c86192c31e806d0d86521c16888f7143e2d145e2814b0b5216b47618a3b897e119a50fc8f716c22e9c5ef923f0f42055c3ca4a1d97f217d45fd8217020602540768ba70de61bd45e2811f033e457c60187b129ad286e2d685a9244127fe5ff8c0f0e6227fa064cc0f01922ffc13891d3181612642d485af0b5a057439889ff21be523c5b082a508ce23ac07284bf1812011c76149ff8c8618f403686c31595032660791d3181616a42d785ad04fa473c90d823d06b20dbc5d38157244200c415284990c9618f45b082d301ca44e4a5f80c917f527c61428ec682f7012437986f5042605ec0ec811e93df16ac51d890a8be3076499644738c8616a431e85ab0c2e524c362417d801a11cc2f8800d23b2128c2d585dd02fa020c03f8071017e069c006803d0dd61bcc37a86f10dca084c0bd81dd03563f8a49ec40f047921a60a5911c82f705ec10945f18b56177460484e313fd11ce00684730be2074460445f1801a474c2f8417b82f652e22f8c00d137e06ac0e88c930b5216b423385050932037c43445058b5223ac6474473801a14144ff81a7137e474c64c848f08d6190c05f864b0b562eec49e8c8108e617c4a528c3906260b944f845f1872a2f548a087bf1f222f42239cc81177600c464c848f0c8602fc020864b0b52317c13881551436312c187923b05c211cc80185f113dd286e62f8bbb19321bd42d485ab0dca532c611838506c2287450d85f3143d24f65dd80bf0dea16ac2d786e517da22e4a52893d18be532c611838506c2287249ec5ab127a03ec01e81ab03aa3a9a5f6c0311932010405f8c4b247609bc0ab87950f422f462d485ad08ce12fc26f92bf16e92ede07e81c9038a2dbc5ae8b7182c24d5a4cec5a90b562672510c48d260d27fe8e98c0a933b1aec79a4505801a122c4ce89bf09e2037c2d485ad23b2119c25f84df16c2022c057879d0f4e1ea442d80c70a0a0b6434c914700d926fe2d485ad08c926764ce800c93430fdc3a4499d8916037c2d485ad0356119c434c6f5017e066432581ad07da528c0d385a90b5e16b425f858723b2119403f8083010a4efc4ce823d10d22e945ad8bb31752444c15889bf02de26824cec4bf0c963d047a981b703ba444c5bb4869806201042d485af047a21a45f48b6d18ee306c04980af02ae09ac7cf48698dca1bd41c3864b07da21a41b18b6324e6444a434c9ff14420fdc4ce480d99524e1464e41d18b5223aa0becc9709c63242032c16103a100e602581151019007688f80ac801b00345db85ab191200e4299817d0a7e3214023848d033a06c40d381af17da31a46038b7102b600bc070801d24821e844348795003216746438c8d00ca316c90d83951d523efa5cbc6eb0de62d26025804f0a9526c60858134910f200c55b4039801a2edc01c932d02fb2f440068bb7033a069c5f68c07110e26c201ccc89001a2edc01c86490c9605f4025815f021a495c0f98f0b035e029a0becbd102fa2d245f6417d991200345db80390dd61bd4087817d03de3e6c7854b49801a2edc0d381b71362301a562c04920d528d63de94a8936305340068bb7036206bc6348b7101c200749208f9124d5221e0068bb7037206fc5f68245172d200e2d485ab169115960868f0a86471bac37985990b2607cc2a542c78d6e185a122c0492961089e2d585ad1f91007615282b1055a307ca478c4680331594a318568801b003400c8c5b024209b41348c472996307a006c00d0032316c0aa801d17a204141228b71058e048c7798226858f006462d85a90b5e0d641b0835f183e31a41638240848b00745e88105001a321c00c8c5b02aa16a4072822702460d641b08c1f1daa4432113c1050086321c00c8c5b02aa00c42d585ad0f621edc3de8f57090e122c64284810a6604da00ec00d190e006462d81550062012c24b801d0f6e09144018b9700821e443f18323183e0d8492a812317da040c0088227101a2dc41588886901b16bc2d6803715890c8e0068c87048a125c00c8c5b02aa200c5cb801d0f6e048437a86e506460d641c18123020e068c5f6432380320484a658c470082316c0aa80310b5216bc76a91e1048230d464582a50645200e0068c87048a00743db84970096006462d8155006216a42d78803188e203460f803b168a2fb4083812306b20d7c76a91e1048231a461a8c8b054a0b1ca5f8b711f22025a406c01d0f6e200c623800d190e091424b804b0032316c0aa803106c249540918bed000a00445a28791006e1f8c5b882ab044d200e00c8c5b0242532c60f925517da07949af9300848b006462d80d701d6037c07280e9188e2e5c5b88c07048a02540ec8c3505ea033200ec00d1de600722fac27501930bd4796401d8062003464384970032316c0aa8f57008a30d4002801918b616a400e8ed5183e0d84480401d86b24592006c00d17da041c00c8c5b003a0d64064401d803200345f6810718b60074064c06522c9025e04680e3015900760068bed0032316c0328155024200c42d485ab0b5e16b41b0835f183e31a4a65823f23c209041638c47010a322c1528b7101c648fc51a87a0801b00340cc8c06801b003406d8096801b006462d80650b5216bc006835906c20d7c60f8c69007600741208ed5058e0a9461a8b71019202b40448f0b022a) (ReplayFast.packedGroup 6 0x974137827104d61f9462042c78b5216ac163437181c2498419fd0c924f9074608381bb229901b62478f56807b04a43d98392801b00344df800d0b5216b4910803d06e2099419f81d1001a474c03685fb187216741bb45fb80da0cfc01e837104d6074412e826f0fca017c00691d303fe16a42d585af04b60e542fd91d50b3a308c11e82bd00262c543c047e58c9616a431e85af182a52148e745fb8b5616bc12d82d9071e01b42fa85fb17522d8c60e8bc7170e0704a248e91129917ee2d485af047a0af458a888686ef0ddc031805f04ba16a42d78bab24262d947df8bc9239e08f41ac82a5227247dc3eb8be3040e06fc0e08b890a0a30ca1bbc06300be09742d485af072a2eac5b28fbf239e08f41ac82a525190dc619f803d00c6017c12e81d1001a474c03685a90b5e48645df8371239e08f41ac82a506ee4a345bc450581e2403a1b8c06300be01b47df838f072a320c5ed81c11f250cfe01e81d1001a474c03685a9243623ac7df819d072a0cfc90c88c2867f486c7df839500be09ac61a8c21178e2f842ce8fa4807b00348e9806d0b5216b401e9221245500f6036833f03a200348e990e90a0a286c3f2815b0b5216b42fd80310f223e44233800d23a61414036859d2422056c01e86eb0de612fc26f8b7506e24afc2bd8b9b00922d140f6854b0b2917ee036833f0b3a074400691d321d2141450d815b076616a42d6922108ce2ce45e88b75097e141e9668790867f00342d485ad147600348e9850500da16ac19f80e901ce240c9158c4b09be17d4a528ae2867f00348e990e903a21f942828bd3143601b40ad83b3169a0ddc5e888030f2201a47c8885b24fa0cfc5dc819d17dd0cfe8e98ba52436476459c819d00fe021428384e317c22e0c34c869f17ca0cfc2fa833d054a2f8c16c85fa974b2eec5d2850709c61a7c5bf8bbd175a03c49864803943601b40ad83b317a201a442d886d1136200a5a6c00d23a643a40e88505143601b40ad80310f2a1f6461b480380da056c00691d30b562dd45b9850709c61a6434f8b5916ce03c4140833f0bea0cf400c8803054a004c5b282d908de17ec30492db169930de106806c97a7286c036815b076600348e9803d0b5216b48ec846700e2137c9158bd10f2201a47c8885b0a06323c5ba927d17e202bc95f8ea5173614d45a28bd497a300c4019802f186e2d6a50dcb9d072a2f4a3f2c00d0b5223ac036800d23a63264074921902b643a42d485ad1926011c1bb8b79005e1e443ca8f910fb2081c0db91d908ce01fc25f80af257e02240678b9e86ef286c00641d1801a16a42d6837703a21f949108b78912f041c3cb47e5801a0ddc0e8806d23a616a42d6846709be2dd45b487310b3a2ada1bbc6eb0c961bd42d4863d0b5616bc12e87e504de09c413582651882305c616823f047a0af4a65804d0bea0ddc6eb47e584ba16a42d78c6104da098c1348c4d187a309c02685f5047e0af4a65943306ef067444b41d186ee01b40ad800d23a643a40e8806d01c200bc00685a911d62f4464941d1801a474c3f2837700da0384017815b21d2074462e8bd1808e3e7259ccbbb033a2fc23f2c3770e622ada1bbc06d001a474c90c8c5b241e4844070802f0dd6056c874803d0de616ac2ce8c5f0e6209c41b8857b0a0a323c02383770f2201a43d087b310da31a42a88bd123b22e6c0388085168a1f942a594a5167131a689e856717aa14cc0f485948a0b0744006437180da00348e980e115de1414046802f0b5216b41bb87a106e1316e03680e1005e056c00691d30b5216b423388eb097e0674577808d015e1e8462d83770b3a323a62dc59d1869311e137826704da309c90d8c6098770a147ad4c21a4363efc6108535072a2f1a61bcb6324362da261ac27104d6317c90d8c228acb012c2b243678e1a0d9a60fc1bb24b5301e023848d1f392fb607380e116cd2e760238045186d28e68ac8a8a944f09747968fbe93ff06ec7cb92fc920703a448149ef963e17cc58e490b956e007c51348c397ea32645ed817d11851f9637586f50b5616bc12d8303075505f67c48c9282f71af43c040b384da4592036c06d001a474c0be80b30356069c8ec8083010a12740bd42458b56242c4f794b30bfe28e20bdd0e901de012401e85af0b5a05ec109802d03b207840658bd320d23cb461d8b77192e2f5c6518bbd04ca00bc07281571ff105f6036817d001a06ac8ec807f01064efc10981dd1739032608590a8816726fc006406d801a05f45c285a90b5a11948e98c0f01922fe41358033009200f4605849900da02cc5fe89ff01d609143f29313178a04347858095290e0e545fd90e1143f0d6476f4245848a2f7c3d085a90b5a48842338b61097e023492940b3981616a42d680b301ca48845b040b381922fe42fa8bfb042e03c40368245181e302c24c826b0066012401e85af0b5a02cc5b08095005a040c0868bc502a245aa059cbfb008a2f7c6078c0b09322fe413580330b5216b404680b30f223e441b8d2a308cd02ce5ef808d17f605740a88bff178a287c25f8edf06b20dc405982b11805287e2d485ad08cd01b66078c0b09322e9c50d8b6101ca01b40ab80c917f217d45fd8217008a303c1358033007a16a42d687911f22287c5ef8a3b24f9287e2fa8bfb01e201242d785ad013a2d140168bc5020645aa036cc0b1436))) (q (q (ReplayFast.packedGroup 6 0x1446c78059093e014c6c581411275016606886730cda19dc0208cef0fc2118c6c280591b1603cc28840598fc201146b780d10cda19cc0288d8f0cee015465d8141098224ea02ac00500824854677405184f212842f0861a800b001402c8cba800b01541528051008233bc0228d6f05ea35cc0028057055635ac8e6835906de0dec6bb91651a6101660d9805080ab0144068804119de0bfc65d80ed012a0b2c19080bc80a7127c24e8d8b09823612028c0451ade010467782f51ae60b6400180571afa0c14028919f197501461818d67008a35bc0208cef05ea35cc18282d901a20144029805500b20c8487e82c9034a35ac69883630e010c860228d6f04b24ea406880470cee23f42ec88f4860701146b7804119de0bd46b98303060b03440208cef008a35bc15282a9055a35ac65d8ec10ce243f2181c04119de01146b783031b020bd46b982d90006014c02a80570642201c3ee919f040a32ec0de81a11ab90bfe0208cef008a35bc17a8d7305b2000c02b919e844f36140cfc49d08c503460208cef008a35bc3f08bd917ae034403f819f05fe0c141138650833f010467780d101e6362c078807d00fe01146b787e1206a096c2f185e108f2363a068c04119de01146b787e117b2067c068400780a2002400380050006014c1b18787226105060a0869f1ae511e66b986c30d3e24ba068c0d1004a008c04f80a11d8a4f8423f419f808233bc0228d6f0fc22f645eb82ff05ea0c147f58d730ca2033c9288d8f033e11e43619145267911e63f08445095624fc1138479268a399a23cc041008a011c23c843712b2256c34184ee844f49448a28fd2833f1f8434c869f1d62362a0a0c699008a35bc0208cef05ea09d47b440cd805e01048fd40ab83923fa202ec9eb006f107c4ea40118072004401b81ab178900ee006844d23bd00de00881af002200ec01b80ab035600e402e800d174e2e145ef852f020a037c7c1812518161ec41c982270f7a44cc60440ab8b5e16a486f800d089a1b9401c86f5032e067c5d38bf9170a300c1c3852f06c6037c5148c0b0fca063a01bc5af002216a486f803900ba017c37986f5006e047c0cb8a1c80771bcc00880390dea00ec5fe80dd170a460c01b403b8356004201bc0370b5e16b4562401180720174006844d0c9618f401d80e3019a0e4c113801118922ff45e58535034e06b45d693e305a604148b080ab13850046a19803b01b200e406b800d002217d45c28b811d4e06dc03081a716fd018629787e8802350cc06687e50726089c01d80d900720174030805f01ae00340a0856517f65284604843d0a6a11d494a8841002248e22b2cea70aca14b45d045659d4e0a0437586430c961af4a4d833d002628f49fd877c828350cc01d80d90072035c37586f5178a05045c043938dd61bcc1c9854a819b00ec07280e3189603645cd85f50072302c06b86eb0dea03340a0d4970761033601d80e501c650cc625403b80762dcc01c8b61019a05040f08b5901be2dd41138393893e479a0a0c03b16e61bac37985490281082615282d9066905062d585ad0909033601c8b61034e00ec5b985ab0b5a1214006844d00762dcc9b28b5b16ba14cc082803916c2017489e87b10f7a04d4066819916bd033606b81c7038a2dbc5ac880316ea034c07582f916cd00ee01c8b6116ee03345ac81e100762dd40758b67028205a4a19414180722d8406b8212807703345ac803b00ba01840a084bf16ba2d6c082800d089a4d948b0414196ba2d6c082846b001a113437586f325e2129c9b2854b16f214d45888866819b00ec5ae853500722d8406f8b7501ba2d9c5ad805d033206b45af8b6d176e44741ac8363247a2d8a01dc039034e2d8201cc061001a038406d8393007248ac5ac87e50bea2de45b2880316e610f42e9803b16ba03345af810b0372050423a915723d90506401853516e503369878b768077038401c839324561f945bc80db16b217d45b2880316e6174c01d8049168a033201dc00d0b5216ac01d820912a5033601c80e10726036c5ac85f516ca48ac3f28b7910062dcc2e9864b0dea16ac5af814116da0fb452483cb019a2dba104c5b516c5050601c80e10726036c5ac85f516ca48ac3f28b7910062dcc2e9800d0b5216ac15e8b630b6a2af2066c2f9262a2dda01cc39301d2035c32586f50b5216bc372803721be00e448181b31846025463781a117e20fb40a08565019a0e1c5dd8c8106c60f2c0de820912ca07cc90841418072240c0248037012a17ec78540398b5e0e4c2d490df01b600342d587e502822e7c5c385b5110e2e643bc804d11722e544758039072a2e0c5c788c3037a1cc4581899508de051459b48eb972a2e640ff800d0dd61bcc2d48b810a9614d48f581c116fe263c4a781f88ef3036c0a08887173200341c987e5173e16bc2d490df170e16d406b8b890ba6230c14086430c962e8435e949b067a004c18984330ef1230e5cf85a90b562e3c3988b50910f0e4c06d8141093e453c35e8ba0828306840a0485b801a1134a4f85d3182505060248037012a3c2c1c98f63028217ea401c5ab0b5a43c2066c1f105f203322fdc6f30dea17ea3f2c4a713390e4e07380e90de61bd45c68bed1896012404a80371e160e4c09881a10bf706bc08f439397964a9c01c86f50dca1bac3798f8709b643f4009858886ef) (ReplayFast.packedGroup 6 0x4dec04e8312802b00541254d73998a37642608de0964f195c27e933a85970d0c1654a37a1f228dc3878b2686bb0aa41ae89989adf0a4c96e4d6b811a05c26b1c28104fa0b32698c6690d1e1ddc35f4cff820a0ffa64bc0d9247d324601780e31ead15a60a885691f521aba647c0e524f918be0e4801c87ab0fd41ea462ba8c627721b2c62f0c560d92646d27f09824552645c10b038a05ca582d02d09912c0ea1c84c895af0d1c1c049418062054c0738788914b0774996476181b23e5c5a8471984f60e02311c49f25e1132626488e5217e21c457c44c991ca42fc46b862310e22c1c28e88e50ec21b2c3b1862f0ade21cc42f93d30c621c644388c8b15ca42fc5828587114a2b5c581894109912c1685f8f371609322e4728ae510e229fa311c8dd0c4645c2644c19f05fa15124c4d1591311321e13993d88c27026405e425184a2184ca184517894e145a28ac73927a1117e07f8d1908be1452288c4a30a2132163a586d11d11320682b8f6720b131fe51f83f5140131be08581c702e131a61708b5c98bf038c1308f9f012d063692783630fce1edc2fd407380e606320eac07303a931760399436869b01cc1a64c5b80e63eba625c073265d31260398e8e987301cc7bc498580e6261261bc0731e31116e039845a986b01cca1e4c3380e63f82610c07327113076039938e982701cc7c64c0980e64cda5fdc0731e252fbe03992f4830b01cc0c24bed80e63a722a6c0730a992f96039917a97c701cc8724be180e642ea5ecc0731fbd1d9e039876697af01cc7f14bd380e63f6a5e8c0731e2122ce03988b2979701cc78b4bc780e63c2a468c07311a12f160398eb6977701cc757402d80e600b2043c073010d2ee6039866d22f52ede66a82ab1bdd029605284bc975b1cfca214bab8c5218c4a3b8746974b1a5c349825a974322f47764b9f9f4e1d625c7c14f02652b8e3858ae28a03195c2804b8d8e723dda4a9c16912a528860238a2097130d2483e474f87ea1d3a0e6c41b039913e601984f8970f1c2ca374b818e0e3e3a1b3c65f06cd23f602388fc806f108401b40d1851a03424d0c66313412dfe07794968c171c2c30545378d0614da5bac65d278920fe37e883e8b7719742dd45fb829617ea5b7c10707fd001e158800696cb097c95c40758b1601d22b2c7770ac92d7606d92fc96b316b474d4191885e06425a8c0d928912d361a993f4968b0ad4a024b3f856a413a59cc2b520892cde15a917c96230ad48c54381856a0e021c3c2b5070d0e0e15a83828e2f0ad438b4005808600122a7c58b0a9d019e15a8066961b0ad480a4ae38eee4662562c66727e11b5e38186d694b7518c5864a498e6a42923abc7370ead28f63868fc291771c2445d4a3b8c7e492250ec739167d172633385c893ff00d493149c38cae4f2a2fdc1050245003e26093030f4202bc001800f0bf511962218464937f26444cec5e11fc926569138ecc93230ad4923498f89821f824c5cde51caa070c69543d58f16206c1a191750c520f524c3c0730c964ba24b2c16f21463db24adc6e30dce152a4acce6f23263c0a4aad4671dee1b821c2c2b50709254e9048212929f3e5400c49499292518c55b8551132125264c489870aae262a4a3c2b51dbd24fe0778ea69277058c9139136926701cc76b8f46925f0ab404b49179faa034c06785150a1e027c34892ee920701cc93d48fd891e1c02283c02f0a0d23ce0dc813483a3036c0e848f181b627fa475c15505ae3b42461c43d0912115a45ac27d06ea46e48ad4887892200d407481590f21215601780d90f11201e39785450a9605142cc47e9874e425c1d547e181c249f23eec67d113a206427b88b48f0f057407589468ef3124c22947018066434236ac15701d22522358d46322b2154452d46af82a204d2351c675059a0b4c10d823e8d3f0eac45c83ac8ce701cc0258fac8c371c1c7fe93808c0700bc07092688bf700d426084912035178e32784e08bb3385c66682b11bd50dce32983728b7b4e547738fc48acb19a434786c089df12c47778fc489ab0fd420e828f10a911e67a88ef71251118e69c859d1a9d0f5e33d86a286f71c147de432180863fda182c6d51ea10c0e27e91a685ff1a1c8d842cb8b423e62113c6550e9905067b686370fa101e60e28d6680ef364c67f8d6280eb1c9c87d4073926601cc00f855d00e701e403a807700e6245a00ec08b01b20074a2440d1a14e0fcc301405986861c3c33083d680ab1cbc15a834713ad014e2288e7e80a30134024864f0c8a0c4a002c04500821f846b78cef01a2001402a8cbb00b2014c33586711d8201446b58d8f044e35cc15588f711e605042da8d8b09aa3612113c0f12895014e06887e100a6199c11382cb1b1601146b7805901a2014c3338ec11ad6015465d84c111e224e415585b51ae61ac46c742cb808a35bc02c80d100a6199c7608d6b00aa32ec3f0849f0d6a1abc2318d731b1e361415585b511e5014e0208cef0fc2014c6c580f31d91014e02a8cbb0fc20b2c6c781411276014c17f42cb8596016402a8cbb000a03440208cef008a35bc13c85bd0b7e36146b584c111e20aac6b980f106710bfe02a8cbb0fc224ec26091191b090b2e02c8055197601146b787e11d8201446b58d8f0282255449d85b500a6118c6c2405980aa32ec06880451ade1f8433b866d0ce6)) (q (ReplayFast.packedGroup 6 0x62461a4eeda8ae3792007c0e5001d07560ef81d49d534e5c6e54de782c2379a03cc16d00f1355e39c93f691e705344794c098caa4d0242ac04110a907960f2945a826f052c09b4ba584fe3bb2114c25f045112ce259934c930f1bd44c3454f82c251c21a6c54f069924ce1398ba48323163c0c847679d5224ca32ec65d27910f8e1f18766930b00c480c450781c2141a395c72b130901763278c08806f017401b841b149d2b9e6aa8ae71c6d23a64748d569917024c64550299a0e444c6624ae786c237d219fc0e5067d220e44185b8920f2b9c483432da39a40a41d4432b865a0cac0434d1381ce036c6894cad81b60384656434b8696090a575caeb1bc9404e079901295d736d40dc8d90920f241c57550bb89b614326f1c0df01d63452694cd291bc542a607180e51c4942961af8eeea147054c0a68d32969f2d3c6e650978ad21942847cd750382386a83ec0db01c232ca83ac57b0b2905de10281770fc141a68348e289f071b9437a86f317ad2f0e7c18bc2a0d7520c5c250699bfa174c71050558f9605ca827c9ad07f2282a680c1bb1a4133b61368f58839734040e581bb037233b247ec8fd209e33ec0df8d5ea09f06ec0dc8cf09fbf3f7c6cf4fc39f86297427d8a649b1f00c47ce4d299b1e34a22f1c6410bc541162bd858886ff06bc7b440a7896e029a1a5c38306960dfa08fc6f50de6047a81ecbef070538460068ded922247e26f3c1dd1ea52e9610c8ba49aaf355c6f68de704d6384281ac28319c9320e64181bd17e93b6e0ac8edaa05b18f432582d4858b0ae41628650a03718fc82a50158c76423a573c5ff0bf22b9a7e9cfd3136526d61fc89a2933f267c1f989b485930b2495d4ffd940613ec5054ed382a63d6216dc2a705b600726f4cfcb1da649826adca030182274a44bc153112d3436023804500823432679c27d078933a60118cf2996b19bc9b545e5806200d40178cb4843b179410e8ffc946733a45198ac0939f17fc4e74d579bda37a267bc2f928664b92657c025274d30560c79487135d2d9e00682cd16ce31146268e8f182901de657807699e7009c0c94bc781263e6a08fc11f178d33a62ff91fe99cf010c67441cb99ee06fc6ad407780ee339c67981cb1aad403e0dc81c11b4d3eb651a91ec8273053409c82049e6b12542da8f351f5937b6137826704da23a46f64de991d237a2806c0a300593ff62d786f891d309744748df89bd309a41388de89ff3061c0164ff790aa1ea488a4ce9808a01046744fef8fc608aa7f5c04d04ea021a7f1cd151b3e07146ba4f359e6a1e827f0cdc31a2a06fc6ba4fdf9b8606e46ba4fdb8f5249d279ac83308b13ade01892229b7b09c47ca4db99b7236f2660ccc11bf9340e1a3838699d7341c662808b1e6933960248eb6931f367c666898f1c3d330624c94be995f339c67581c303823392655ccaf1982039406f8caa9983330406c8d02995f038407480db195d0926247824891fb366468381c51ad1006e251801a825304a447e87b69e6b331469d8f351ad1006e07c801a9fa70c644f34fc99b6637840dc8d8c9f8713f427b8a789f770ab405a4faf83da51627d6c2ab01693ea61378f58826f041409b4fa785c200726ffc2e11bfd363e0df8d8e9f3f06fc65d4f9ba956031200dc01b258d3e662da82ab135d01b6023806c9f2f26b418c89e2807b054c01e4f9589364912001cf91000602b27c9c7b3110d11b60b080ef08d93e3e0a99261112e1edc004883508a53e363cf90d522793e2601a901a9ef3124490f4c8d892210f46464f778ed61dea7b4c63d0c921382700c2f91dd537fe156801c86db0ad41b686f88b8f171c2344dfb857e4e7a6fccdfb1bf209bc1308dfe9bf337ec6fc82651c2137ee131827104da37ea6e3ce0104c2384a6dcc26504e236e26decdbd04c6371a7a3d14b11851ee69ea83cb0f72209c1fd4d938296253493b83b898670d3c6194b058a3a2c126acc72b0a9533d683a945499df39a49a2902700564daa675cd591b2606fc67a4ce799d607240de81c719cd33ae03b81bb037233aa03ccf3700f206e46774f379b2e01e46824f35a8ba02b2796c1550f2d3c6668a84e31c412ede134826d1bd5003e248800e8bb317647f78bb69b170a3c6c54f1786ca18ca789c66305161cd4258868b1e26228c43a88d51e661b3c7864f138db61b348d64f118c2e12842ee91ca92cb12bc4b24f0b8cae227442584c526521a82781c2b50b561cb489d4ef38e7213f425786a511563c748ca8e708ad3086c11d40c98216125c06494630ad134de0ab815b02ba34da295c5890a564df40d7844309c13bbe01892249ddb1714979925e90b303bc0f0937908f91e9e02784a113e109263f5883b0491140e24888590a051aee42187a68a2f03fc35d85169797086417b804d094a17147608fab17964992773c117235d3b2629a810510cd01e60dd80789d8f16746d94ec58b3a354a75bc0f1010d3abe6e4859d1c693aa6025804d074d3a960b7940721153a760268279010d3a6e72094131c913a462ce8e609c7b38f42978d469d1f0ac42da89ae9d1335740df8cf886030c047ea86509cff0d541c04e078c4e1b3c2b7434b869608f25c6cb8d10e537662908bac9baf09b47ce4c5b8972316a467c59f119e1d32584c0c11611362e33f8f289b0b21342624d778d2a0a6c2128259218a) (q (ReplayFast.packedGroup 6 0xd5291dc493001948e637586f1009a17d41ca8f82807f056c01f51a38dd61bc41c8921d1f054686006844d2931460e3aa8d649cff1bd42d485af00261d5473f516597f2300c5b08e8f181d2ffe0ae815b17fd3106a398c40979301140218bc89dff0afc8d049ef956e007c4f74ecb8cd2468a4e8c92b126e17cc49649cb9d962b5c1d3872d285d27068f793bd135d26f63898ca89377190c31e89bb0d8101be038806f1dfd26eea4a86c4937307d499648cf9376155c4dc89cb119e26f24ddc9d11382233c4dd4fb9896a3ee2882c97f28c625d2758c59d1ca1371e33591050ca12bd68a08fc095bb2b7457a4b17962e371a590d183038606f467d4b1da2ca0eaa56dc0fd1d61295624f929693ef48e44c44373956e007c56d89f715ee29545908373163948e655b801f13ee106c52a5127a24e3b32918c59525d61662917c68f0b312ace1668ab305a548ae132806ca44b1b9c40352239d3e1a8a6fbc26904e237da910c0e92569487e36e93b904892be683e8af9198941ae8358bfc85bb0b7470d8dfd05ca3452908c08b24b94836042807d0a1d3f063208fc09f7344944458fb89a23364c6888d429caf12342498e56a4071784a4044d189a211028ffc73124f138fe24d84931c7d34be0ad8d2e9fa73f4c5654be38a8e013c5f14d2f82ae05446974ef98e5e3be28fdc45d22d13be60a290e31df1342e02280411a15406e009901aa3ef09fc11d518f8b3a032284bc803109127de55b801f13ed406e14a8675202a406c3284671a31e09fc33890968ee7163c3c08772987330e47e24add8aa22b728f6ce450b3a372a5c6cb8d1f8933d62588cf491cf1074473920088f31c6c37e8478a21344245544d119a22384a441c653110547ae28f851d150d479e18c89dca3b30ec41d592071789474e0158480a3971bf44944ee98cc63ba28d3c6611345405e18c89de9e0318ac4f34c3990ee2394780475f8b46405a31ac28f083a1d7a2bacf011dee433a222c7070e122812215c445014901ce31a857480a301cc215901f00a230e28b2d38707611f7632b87dca09b222c7aa46358e7618d27fbc68d0e5a1844982849f25a93c2614d8f089f2f133488e4f698d220cbc9b04f2d9f2e2ad26c0c0411fed35766c08d5d1b9d2bf604582df234d2bd657a855d15f90c4606c8310966300c48268b6e962f098c1368dfc95f341f406c8d0695bf00bc13682ad22c9037613680dd1e592126006844d1ed10da656f855d10910d2e1a5836904851c4e5198abf0e262b2a56fcb1716612b7657c855715e92b6613e823a94af1bd4a478386945f2b745174a5394ae155c5294a2f95b2157456f4a2b97be07245c24a25944a15742a88a2e944b28942ab8a2aa297452c54a495f92be26041fc8966a07b2cfc657903ca373358c16691b186ea0f1266ec73d20364054009908d1d0124be7118daf1c8a33746a7892f1c653b1e7638d98a35f33142ce8cdea2cb03ac8b284fd1e55469e136919ea3333a446f24d1f806e347a10dc21b266543be8778de4a32b128c9c65193811a024c65950c99faa1ad435692e68167041c059492f96de4324497517d812a492c129802ca2cb03ac1368ec29b4f03f475340a7853a029a6c0cd5d22c9347e68f8da7038a3602807c34707053fc694f80252515343e02280411a1d02ce1af80b299f333e40de8ff099f3369c0e18cf89abb45f48078d5ca317041c96993d49bf737ec15f802326492b762ab855115b9460e6cc8d07039237428bec1bd037236025e3c1bb178d184e07b82c50c2545ee4b3898107ea25a27cfce5503823642658ccc31f3e32c2586cd1f1b0206fc6e744698bfe2c32233c46908ce0214918516b86be51b28b2cd97038e359a8afc14d0409117e22f850c8123024404788a2a2770ad489d4f9b81b63e6a6dec15d1b7928a638387050e1228a2225c4a3093e112a855c6fd21550c36320830c8e671bfc3994ab195622a2c2288a649633269c4d7845113450b2e39d82ca92df4554543896d8aba2a7a4b5c96d12de11444b5497d92fa2c64599c5570aa22cca8aac5570aa22a4a8a7c78b2039452e4d383f71485072e22881caa283142c2848086a237020c88d5139852600b25e3c0db178d3c7e78f91b2a2632ae452383f514154476354911ca24b18fc32286c4a23f00342268c29187e4ee48f7920293370d84155899a88e7190c31e84730d7d3a0e20f91871d0642fa78bc51d1e2d245e0798916a23b1acc328500d99d232bc08a900c9927003424a848919251dbe37586430c7a1dbc17c86c09177106c45d48e79eea239a88cc68f283d444e1988333010d3ffe0c0834c919f198427a88ce9c0f1a0438f8ffe8e971d34703874a94d33d9453450178e6e1c7c80b8f64a20b133436250fb94e63c8678f8f210e9538d67b28aa69be7107c5814c9982da43125edc00d089a24246078c9916f22fd49588bda85e33f4417848eb99be37846a98e3511d637ca87cd2bf223e2d42877c1bd1ca91dc6393877085df0bbc17d8650844f195497082269acb1c542c44d1186c237aa16ecd6505ba0b846884d939c2635d46c98d429133226455b50e9887a122423a4f3781c24342744c135197101e603c8e891e6d4396760840f1da943863eb9176a1ab081409ac7d50fae1ef47c89125026943460a68fad82163eb2479c10b11e540661ac8868986b) (ReplayFast.packedGroup 6 0x30e321863d0f022ed46d386c280d7087400686f50b5216bc03580130b0e308c035821d0bae030c37a801324a60e1c2c39209240e143a061c21d0dea01ac00988cf0bae494c1c38587007e31748e7863d0c861b0c91d9253001a00d432585a90b5616bc90486dd23c6068487e80bd061e02249c38a27242e1e243d48373168e2e140e980c324ba0b8461545d780262ed2035c21d18ba192c37a85a90c7a16bc03583830c320684169824112222662035c5d7043a192c31e86190342460c169925300d6244a30cc5d7043a317446781b50c86192c31e8f770ef61e0436184db0b1246a42c7910f1efe25bc30c45d7807e233c10e800d089a1bd4163923b239e460c3f3838323c2244460b8b251216175c919885b18362bbc154810727c624143cb47e7919e087462e85a90b56185c163800d089a1bcc325863d1eee1dec5da91f517ae3d041678359034202dc2c4946b246a511c887861918362d1c3f391dd03a641ac4b1461993ee18620e8cc0324660742467c6430c7a301410e83ef98ba16ac2d486171376190c31e86c5232209fc48886f507061b943ac800d1332136c8fc421d97f2233c6228803036606b40d187550dd6192c37a85a91eee1e041f7821d0b1212fc284850b0252310487283a883a728ac0de81c3170504a6038803f001a113432585a90c7a0dbc0e982d1182a0d64094825d0786021a10ec77b1eee190c2c191a90b1e3144620920d0439310632586f50c7a0b446204c518c96003422685a90c7a0dbc1688c1512de16a42d589ef19062622622c7550c8618f43618780919f2fe43aa864b0dea18f41638bf10af606cc0d6924505a2233c620c385184b192c37a8f7728f5233e92282c7001a1134324863d0e2a0fc432191f51eee1dec1ac91a924a22d1c3f3864b0c7a0b44a4388ce9837483c5d34bf98c8618f45fc8c058d8210025fcc6430b5218f42d586170d8a200c0d981ad00e216ac2d48617007e190c31e86c5232209fc12e94b50d32003401a923b173a31449de8f2a97d71bd41c2921e8db31c4c36c4939801a113437586f50b5e16b490d816705023d7c816812b005a2f4c2fa80f121b633947df83b1273212a406592cf16ee244c006844d0b5252249238c3d1272459236ec63d0c861b0c32582d30b5216ac5b3890716321c4c1568b788803003422691df08021b725ebc64b0c7a0b4c37a85a90b5e2f5c1c1824117d329344cd4bd78c9618f41698643176a1b0c9298c41120d2ed637a85a90b5e0d541c391f497670a0437586f30dea1bc4372839121b62f5a5cac6bf243d2c9637a8385226a2fe2200c5a90b5610045924b93a4a60e0a0e8c00d18062ecc5f48b930a5e074230cc00d089a48146028bb517d607445ca411f870e30c437a85a90b5e437c1c3800d016e047c9f98dec88e7020c239861896f7003422691df16f52ba69cc833700fe11ca483c849001a11342d485ab291230f463b890715d12c962d485ab16492dee0068c9d16f64924007480d8c8616a431e85ab0d8a185c40691e515952db65bb8c7293371bd41c18389109200342268c451766306c5b69489133631625bbc00d0b52328c5bb8e8f1849496e37586f103c207747c14c3d801a306c2da8c76985b30f41388265185930f663082631879496676f9432a2cb003463b8b6d17d212542834f9984d23ada7c9cc5d14993cd690d81af18f340b4614c00d0b5231e46548b7b1d1e30a25e0cc7917820d8c6144c31949a31e258cc00d0b522c62611c383048237b25fecb67149a14da49ec2a9055a2d8a0c2c5af0b5a16240c281b4843b003422686eb0de61bc42d485af0dca24f410e4baf82a605645d74bf7801a304464e8c2917822fdc63182691f2649524e0c64b0c7a0b44006844d0b5227025eacc111782225c5fb49998c9618f41678c4128f22662576cb990bea2e72301d23b15de180c76f859d17a91f9e01c920f15de041c0de926c8baf48ec00680350072483c577885b020e048c3db87b30fce175c1348aec8baf175c3c84bf9974e2f7c8d089051309257e5fc818f291a26ba496c2810d7a4dfa495c00d006a2fa49238b6d1836311461884930556011462f4921a4323a3c42d4913a05a00342d4916490b71674611436f801a113437586f30de216a4372827d06de087229bc00d0b522db460d8f9918ed01ae0d085a916ce192c31e82d3007216ac03584bf1226200c6208c5d0a6e24ac496804d10b501ae2d785ad0b1201ac0c24913801a2ecc5b68c1b18ee14bc79a45378dea0e1c2d58c41031605fc62e892112be2e5c48e89130a6e24b25f9c8070b252ef601c800d006a113450d923b0f223b0c3d9936516b649845af4b73801a2ef45f9925916ed04a60068035143648ec3c88f91025202d4283947e825300342268b6326ca2d6c5b9812916f101c601c8bfd01c62d82035c07100d6143a92cc52f06e10e4e37586f107263e0c0fb859aa30741140d0884897e3003422686490c7a460a5cdc00d247e0efc5f84b5396a62d825c2cb850b3a2e6a929c00d089a18f42d7827d20e149462d48ab10019473e01c8c0b01d62ff20e9c64b0c7a473c0e9524f801a00d43c88f9d1f22302c5ef929b16c14926614825f187d491e0ad8c0289f330a427c8c3e98831bd41c3864b0c7a0b3c5264c17988251cc1338c169733011c0208b98a48b16a42d791e1081e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd42d4863d0b5e0b1c0c78c5d07120b4c4248355070e0e4c37a85af0b52192c31e82d306aa0e1c1b94389831e01ac37586f30c961bd42d485af0dca06847c3838906aa0ea60098f410b110e260c785a9001a1bd41c383890b0e0e4e2eb8dec8713063c37a83870c9618f4167806b18ba0dce5268c72831f030c163806b0c921bcca208bf0820346fc20b40c3994a01ae03581010186069c0d681990356496c1919101299640b43f28c288187030c03581010fca1bd431e86e50646063c0d781b1033a479462e875906e6523c1c08c3086e71f944018c9315da0e241ac8b3717a617d4616800d006a304463180391db50c8e35e817b0026161c7b5418f818601ac08087e51006324c57694cb17d61a648f28bff001a00d42268c1118c632a48f780391bee439a061c06b02021f940c7811f02f63cd4061411f8c7a1b941b940c380d604040c782810fca05ec08f8185018610041e19140818748f4061411f80d604040bd818f18ba1bd42d485af21be068426d811e831f040403581b10366068c19187550826063a191d239057a1f94401800d089a16a42d5817b23de477c64a8b22831f48e414087e50dd61bd437893f307623e0c8d183930ede07dc7be4101820206b40d581a700d6066492d9101299640b44248c5d01f61bac37885ab0b5a379c10992c528be3e0c04184730d72436c38a847f11221614191410180d6063c009948f0dea0ea4080838124b201ac0c78013291e1bd41d48101070207462d485871c2104060c78585002601ac37585af0b5a0a0408081af033a059c7af812b005a2f4c07890db26de0cd444880cb0b3104061d4863d0dca063c3ac806b0026523c14085ab0b522f3c2c2858718ba003452b920927e63d8419a877703a2244c080925083a300342d481a121fa07445e1848503f226244b587a707962d1a242c4310b310dfe63b8c0f18c2309c5df8bf500722ebc1348b30831f12141d48c5d00d6003422694c70e261b743c0877b031e06bc0ce837f0e2a48f4a478b37162a0ccc2c48bd30b1e034a38ac00d089a1bd42d48381205a293461e948914cd063e006844d0dea16a42d594cb070624444808a0b142628545078a0d0aba063c2f98f1b00722ebc6308f99177d1c4e006844d0b5216ac5e791d50e2606bc1bf889923e63272389c6f529960e0c488890a890b01ac1d48c5d090a00342268713035e06741bf89388e2716a42d7871321be460c0da4713890a1b747bb87810dd6192c37a85ab0b5e0e1c9f983b12306236c2fa8a4d03a11b7632185a90c7a16ac35f89bc890b16a42d58bcf23aa28e21d4c00d089a192431e871507521d548ea9250875301ac24281b1057a06cc0d186d90dea0e1437586dd184a1e047bb93e907511b7637a83850c8618f45ca46d98b5216ac5e791d522b225145fb4485834606cc03582bd036248e436c8359081e2ecc36e8fbf0e2612143bd47e796c22d7c5ad8039112d1216006844d0c9218f438a81a3036606c401a85ab0b5a00fc6b2856d0b1649442428b53168e306c57687a71ef202348c581bd18151e9e5778bde8e270a04321864b0c7a1afc9b88ae88dbb48e415e85a90b562f3c01f8b7a8db348e414086eb0c861bd4378863d23ea4fcc7c183b11eee1afc90e4373802624b43ac4101a84624845a940c3871230a2035c06b0186004c0d781b1033a161c2c281a702020dcc401923b0db22ffc36e850d0aca0c8a36ec071001a00d422685a90b5e1b945e98b990256043412088e917863d6418746d9802616a490d8b670a6e24f458c43738c7a1b943ac801306e5186631e86430d861bd42d48b67120e0e0460b893d1dbe08745ed4603a4361b72080c06b0362030c31e86e50eb2069c0d785850b0e0674009800d0b5216ac2d7861706aa0b1c76581011cfe305c8fc8ab128fa180c5a941018b5216ac1bc810109420c8a1b9c63d0c861b0c32585a90b56478c1b993830e26313460792191e590dce31e86430d8616a42d5830f0e26313463b9219184e0aa44d6410182021bcc3d38bf2818701ac0d380c2843b16a42d589af2966273c4e640c380d606bc038821d0c9618f4169819d18ba003401a85a90b5e16b41b98619100648ec36c8bff01861e0434c87e7048208f476083590256021412e8b9d005a2f4c3c8808925e23e4425f80af16f236f45b447e78c9618f4169800d006a11342d48b67182e14dc49e89af1e56011c8fe46d980d608740d78c5d033a0dcc30c8803247601c4325863d05a6003401a85a92436286c1878b67188e14dc49e89c10f021a640ad8f2a8c33190c31e86c30c321e0440646198c7a190c361864b05a616a490d830f16ce241c623893d0db2056c30c46d98b56011447b88fb11ea20fc47c43738c9618f40d782d3033a1bd42d485af06aa0dcca4a86c1a96a0e04526892a86e7190c2d585a90c2e18f4362800d089a0dfc1b94619a47601c400680350f22493c7c8942316a652745cd43738b52067400686490ef61624558943f12dd0c3e325863d059e003422685a912bd08760d8806a83a71bd42d485af17260902061c6430b5218f42d586c10db101ae006864b0dea16a431e85af043a233c62e806b033206ac169925b0186161c61186f50bae254c92983868187192c31e82d30dea16a42d780c3070609045fe85af0c9618f416985a90dea0e0c12082c717d1) (ReplayFast.packedGroup 6 0xbbe00182ee8b53000c93842c980060b22180c003060115360018ee68a87000c6ec453780062f2a296c003132914ae001893a89f3000c3b344d18006407a265c0031f5512e60018916890b000c89b447380062eb202ac00300a911be0018c48889f000c4eb444d80064e92209c0031e910e5e00183968803000c75940a38006028a1f7c003268d0f8e0018b388133000c04c411b8006046a1c5c00307150dae001836a8753000c8e1439b8006150a08bc003022d0e4e0018ecc8713000c856438580062c421bfc00321b10dde00183e286e7000c7404111800604421b7c0031dad0d960018eb88653000c75e432380061942187c0030df10bc677b8ae485a310f423a42c7800646aa15ec6cb12510aa632086470d7d0916012802b09722342120c42113cd08760b383751ebd086e77581d5800603c417841d3873e3f3421c41d1a02e26a20c7cf05278106160c28cf91b2e0724682418599f2373a0bec003073504ae20f8a4282531064590411f8d1218d2089c68911cd0406024917c81871bdc61a400d878e003204dc09b09a101c6265919480df0adc10d406b8e161972027cfb519ed012e0ae8f94807f195c779403b822614aa01cc02f18bd007e0ad894e802718cc3168364802312844df400d86b2267a003c48d1d91000e0018b9700de013c02585a90b5624744e8817c800716a431e85ab0dca01ac0018007035e06c400680130eb2523c5e7801316d900360358007001a05ec652400d800606bc00f40078006069c0038013000601ac006844d0c7a16bc0088587035e06c40ce803b00724834838403b80e2003422686430b5218f42d786c31212180c30c90711d8209746068bff1296493a008c007000601ac31e86e503621d641638c0d1471001e00181a70022030c00180070c9618f40d882d3003e01ac375800d089a190c2d485af0ef61dd401c921b20e209047608081025643cc8b7910c8073192c31e82d316d90046003801f058e004200fc6f50dca1bcc03586eb000606747c388490b110046003864b0c7a000c0d882d30b5e16a41aa85ab0c2e31740ce86430dea26ec36086c4800f06bc001c06b0b5218f42d586e50006001c0088013291e06ac0d68759179e2db2008c0070006004400f81ad0332317401d94cb007e00e201dd10124720754296854c803f0044003800300d61bac37986f50dca1f9442481990551001e001806b0b52001c00f80130356063c0e98b6716ee14da00fc0070c961bd42d4863d00220b4c00f81d316ce0e1c7c98536803f001c325863d00220b4c00186f50b5216bc1aa8387003e0b1c8de8f931335007e00383ee802306ac0014007835a000e0358003000e007c008803b0026523c52b81d10026295ca4785a90b56047c60689ef15e2242a01fc17b10921c5201dc06b0006001c0088ca502f621240c24039a99631e2008c06b00221d54652401180d6000c15e86f500760e140088007003e190c2d585af082e261c45c8039237e1dea01cc00d006a30446548c3f223e00e45d784950fc652fa01dc01100060af40358007003e1bac37a81a3176648e47df803b08264fcc1d8403b8dd6190c3ba800d0ef630446548c3f00721254022803b17a9007e006844d0dd61bcc2d587e52926303442484a1156e007c58f88990a8a4f94587846f15ed004600182bd000e00341528011034600fc080832317d64fa46088ca9277200e45d7849509f10406009864900d61bcca20800d089a18f46b2403f8fca1b62008c013054a000c15e800700d61bac32486f30dea1bc42d586e5020251040d1840f24724fcc9038fbf007e00442a48bc90b123f9425f8c931d862ef45b04101881e47d2003c00300d61bac37986f50c7a1b940d981a11f0e040409480070d7a136c3ac8588800f01ac00181b30b5216bc86f80070b5630344f78ca2825316a42d790df000e1bd41c381291222091465141298b5216bc86f86f5070e3d82080c6f50dca1bcc03586eb03423e1c00185a90b5e437c0d9864b0026229c2c440078dea0e1c2d485ab179e1f946068bc11215000e00680350c9616a431e818f020204a4169807103a60c3c5b38537127a26bc003849506ee08742da869916c62ea419481531002000c8f44007927a00346138bbf16f24374133800702a63bbc227912e825304040c7806b0dd61bcc32586f50dca04a40e9801303423d04154cf870b1104a60c781290dea04041c186430c7a24440d082a90d86136c00685a923f10aa6488864b0c7a0b3c37a8383001a11343d28245189a31dc613837f055223ba094c101031e01ac37586f30c961bd437281a11f0e04a41d481d2825318f40808643031e04a436186f5070e481c94b4129a176030c03587810b0e30349284101820216bc16885a904820d640c790e5242606cc03881a30c9201ac379944101861d542c484bf212e324c5ce8b7317be2e9c8d089848203030c3aa877b05a204a403586430dea0e1408042d1825206cc0d1864900d61bcca20863d031e030c3aa800d089a192c2d486e5054a103c1688ed511d201c4006844d0b1212fc5ff909719262e7476193650fcd04a603580c30eaa1bac3bd935907221bac03586f30c7a190c0c780c30eaa1e0436181a303661bc47c1880301e6192c1b782d10ef60dcc20286492882162425f850902510dce3218100831f030c035800d0c96)) (q (ReplayFast.packedGroup 6 0x15ec02481b7099e4c3c7128497013a033c0dc804302b6314c62783bf1c521b1c1d78f9d0f2a3d5c9cd87a10f6e17ec1b18deb04fa0d6484484fd0d361a7476180af01220a941fc88750486421c74f8aac877f00846ba81ff1fbe3f84713819d1a8604140d18e17261e38941df94270daa0d641b18deb085b44fc015930a877f07fc0108fe11fbe35d4713930f1c4a06dc04e80cf02b644f43d987d70b3a08321d7c265071e37f2024ce13036e07fc0108fdf1fc2133c6ba8e27261e389424b809d019e0124021815b085a33340ce857b0346350c81e8e1719fe1edc3d183af1eae37ac58b827104324734714930b054a0efc70f44cf806200bc6a1819b199900860108e26828f068466640218cee051c29f8e21091a011c0ad84cf1b3e06746a180210b3a38949878d150386386c1c881a31c26385c1af84e100623adc2ae8eda8043051c29f8e21099e367c0ce8d43006219dc246804702b600847ce467781c2036c66692a71a2900860db81470a76008462a86771c262c5c1388bb71c52264409f83928cef06dc62a81630a560e5415a8dfd04ca452471444cf828e14fc710853b0a6631540de8e1b072213842678d43128e05f2267c1bb1a2a123402381b718aa048426782030b3a19dc44b44cf891a041c090815b18aa3e8c2678677a84e132471244e1873e2c5a267c0e90062301a264c4a30971051e01081b718aa051c04184c91c4a12e42648e25099e06dc9968021028e058c7098d430062056c1be8d1501b606ec0e18d9f1c360e7c58b924306be068c70b44cf8926123470f8e21087e44aa264c1b70042051c03d84c91c3606f40e18d9f26323452264c4970b3a06dc010814702c64cb40ad839f1bfa2c5c02280e91b1e350a010c1151b3e06ec68a810d004206dc06a8b4d117a166a067c0d7019d10b60db910e86af492c7ea83ef21f90ca608283af06c24f9a118c285177505261af82631d6d012e2ce8e0b1cbe353c131835f009502ee776897880bb017401182950812459c0bf82ef0cee0d5c194858307ce02ec255841902da229c1189409029225dc2b988770992260a0a4c587168604c420c816d081205242168aaf15122a945048aad10e21a1c38785a10cb6238c5d588a2885b15cc43c88770fa6235c26481cf15aa2a5c060946713d650645674149950a29cc5828a76817710242c1805d052a229c10c83e722ce05fc33b80231e863d8c1ab82ef0652233c26680bb033232ac267858711b6339c25f82a511ce052421684e1253a1ae46618dd3100113862048f4300ba459c0bf867700463d8c1ab80bb052a0bbc19484e1099a066465584cf11b60a949f68cea885b431c21685990efa3bb2473c40900ba459c7a188cf0332161c4749113081201748b3817f07ce160c21485990efa239a474c4090b06017414a88a704320f9c8b3817f0cee008c7a18f6306ae0bbc19484e1119e133405d81991956236c67384bf054a121c21484250b32451c66188e71a721ae40ab88019a523b0c1328d61100233f2467c40900ba459c0bf8295114e160c1188587119d236e204858300ba0d5c011829522ce05fc1778677065207fc26688db11de25e4474919891df102402e81ff22ce05fc2c188e711d350242cc48e79e86102402e916702fe008c7b18eec91b710242c394090ef5233e4bd898112e625dc5c38974917316648cc44e1881206748b3445f84c6099471c4357881201748b3817f1e860f9c14a88a7046209ec2c180bb06ae45a40cc923708be0bec347833c88bf0bec2cc833d0d5611768cc8a3886af3d0c17d8409052a229c13d80ff0d5a0cf202ec05d05df0d5c0c1886280bb1f9405d8409052a441c02e8efb114e3d0c13d86770e86061c45c802d28320bbc22e900709c21ba422f48b98306061c45c802d0d5a47ea45cc05d218e0cf409780fb238a06d422e8ff88ec7285c45c876313fa0a549b347638d121074147876311c6237c3c5858314023ef43668a489173282c50b8967213e238c40c90592349227e3308899970228123b6c76d1d95216e33487770ba91d263308a290e911a9e35382c4909303dc77f483f879631ba406c52f001d0b9e04580e11f363b449ad87d70fb21a2c7c88811257e02b41dc84ad0516199413182e69007070c170935a8bbb1a542ee4801837e36ea2e5c11122b6172a3f3c7351dd1102e34791be86ef102c33a8295056a0d24840934f08220ddc1178e8a8fcb0d3c43147a789da206459d47a58cae4f023b7c60f112a4734965476781b603a4276475994c21d5652f87158aa629b2389c40d0e171dfc74f44698e3611a45d146f9851a0d0c1f98ea48bd31a3430785e88deb107c70346f38b4217fc44f46f18caa1b22375c6ab06451b9633e8f288dbb0a5c89c46d9948a0fdc4d546c18cc6469a338d32d036919768778db48ca30a5420488630c97068486641cb93262b840e58b408c930bbc36243658cda0d921a0c71f0681190e1f78fd51f0118f620e89e08c6f4dcc0d190b08c6b24a43838a888c6700b45f1810d1699186e0b7870706860fd43a4861b119a18dca2745c99fb20c8a183c7110e5a1722180cf7d060e0c02316c0f31fad000e0018dc68c33000c893461380063e5a301c0030ce117d600186128697000c1a545d7800643221b6c00306d90b1600182c48b5f000c88e45ad800644ea2d5c0032019) (ReplayFast.packedGroup 6 0x5c6e18b5d0f521f5406d80cd836e0e547098159040903266fe80171b862d743d487d501b606dc10281b7002e370c5ae87ad0f8201346ba87ef16ca37ac0a981591a86384c1ba8ede809b053487a4017836e03d46ba8e2703c2075c6cf81e31c36005c0268dfd1a2a0b9429981510a6a43d471087c50f861fcc3d78fe900be378c1268e250ba2120a026c04d019a312c06482d9002e03d46ba8e2703ae367c08581e11a2a06dc0a885351c42127c7128de3251d04ce3d5856d20a9032671381d71b3e03d46ba810b036e054496080170a6603d46ba85351c42031471481511c4e075c6cf810b03c6078468a80cd036e032424f8e251bc648b46f582190265032608581e3036e0324099cba1026604e63df87cb0b2615b464540c98056095c24040c58942480c2f091d2802f389c0eb8d9f036e03d46ba810b0d5e1efc00b8e250192078468a87c30f5e024c6f180c509ea053a00bc1b701ea35d471381d71b3e042c35787c3107a1ebc0f08d150126010c0668139090e129c251849f1c3e388401a843d05a2005c2e89069042a096c16c8b51075d04e671380fd036e03d46ba81d71b3e042c35787bf0a1e12fc0a740cd8272350c0668d9f031a0ecc12e81b71c4e07a46ba8d11020a09fc8ff8e2882731384066c0cd097e063412e815d027235d407a8dc303be06a466641df81ea370c0db92ff0fc106a625f84db09be06bc7128e1f284e350c07484971f1d04e60c6815d019a12fc12e804303be370c0d48f910fc233340f881390f8507c60c6810b08e106a60c6810b036e06a20efc10b036e053c0d4c7bf171d053e7c887cb0356333495f8d1503be053a09cc4db09be38949108e1e819b389c0f881a9199a03346e1813904ba188c0f98e251aea125c95841f1819a370c0d48ccd01c200bc0c6815904ba06dc1be8f591a2a370c03e80851da22f1c3eb8f910a1e085c3f041a9819a370c0c683b304ba06dc0d781f10366350c70b835f1b2503360c681b701ea01246ba80cd1a2a077c5c787bf0f661f2c0a78ccd0352069470b8b6f1a85053e70d80f51aea023412140cd831a03d46ba814f0092097403e8085036e06ac6668b8f06221efc3e18f91019a143c95f821789e6389209cc2171b860ebc09c8d9f011a00bc0c68e21042e370c07a8d75021612443e187bf0f96053c2e380d91a2a077c70d8243907e090a2e3c04704ba12347ab449181ea35d4238c1b7171d085e0db825d031a388410b8ccd008e1234070802f02b23d6210bc4711aea063409c8d9f042e07c60ac81b7036606bc70b8d4306be51b406d86771a2a0a940f887b91c3511c6710818d036e06cc0d78e171a860d7c29a88688273091c71081a1027211c46e14139999a35d407085351aea06dc09c424783d2389a10bce21008e063412e81b7042e333401782471b8603d46ba814f09223894854848b1eae11c43e18d9f092b042c5c74491831a091c6e180f51aea12fc71081b709a6387c244843d08e2367c0858b8f0f7e20c422981a7284d11c60eb8e26848f085c666802f097e3884023818d04ba06dc0ac80e1048e38942698e1f0912141c6cf819d1da6350a123ce21008e06dc245850722ba367c3d4824724ea09ce30c8d14848f186478c4217897e3884023818d04ba136c26f8e251c3e124401a82471b860564074821708e21e246f58f190fd609fc13992151bfa41a416c824c848f38840c680f51aea053c24a8471048e378a24acf19048f078471342179c4210f401a8491008e063412e808100fa02140ac80e9110e1e2441887eb278638a474e8dfd042e11c478c921505b2091a238c047092200d412e8789107627fc23885512715091e12e8246831b384c14285c7092a09f46f5803300fa02140408bc51bfa01140c68dc30daa3894074825d02b606dc2ce89508dab4adc2e344998336367a24ace290932125471292a91c3d171e70982851c52171c24c8495091e389470f905d1c41171e0db825d1c2601f40428081178a37f4022827d1bd600cc0c68dc3199a03842e38f591b8605341c88d748b8f06346e18ccd04fa37ac03e808501022f146fe821704ba06dc70d85c71a2a1b546ba879583e6389a36ac1b704ba01f40428081178a0a1413e8deb1bfa085c0c68dc3199a386c2e38d1501c238a40a6922d0f8643d434ecd9f0c3307b471345c781c237f4045925d0f5a1fbc8b6418d835a03d46ba827d1bd601f40428081178a37f470b81a71a8606340d585d8809303d46ba810b020a01246cf415590ce17cc16840f581ea06646cf40f582c211b436a81db16e201fc8bf8e250f2a069c6a18c55258a0e4470981551a2a03d4666808b01ae00c40838e27244e200488a82d90d3a1e84647927f192e12fc70f82a5035a385c2ec83ff174a171c3d98e290c32330234ec1a71a861a7436a4801834e350c36a87ad0d3b1ed434e82428f2b3c6471392cf0a7e4b2236ac46d1a2a066470d8d9f03921e5436a834f035a0fa23cacd9f1c360f2c12146d592d20774713456b894e3a721dac7d9076a15aa34ecb6f0d370e44709467781c2036c66690fd1a2913860ce8d9e899f350c08280e900423e948a685330a6a509c1dfd0271c410ebe0d58ccc848706b470b4147810a097423e843b1f1101260ca8d42804307fc0108fdf028e00846ba81ff1fbe3f84713819d1a86041484781a31c2e))) (q (q (ReplayFast.packedGroup 6 0x426447190be90031ddca1047ff82c245fa3e9c77711791ee625784fd1e151e9e0a293c68f370a442804795884e3dea3b2c337002d0efe323864101e60dca08bc11707250b8e1df82e2829f0efc0a7405d877e01721bbc3bf06ed1b761df86dc8c670efc3194245877e09123b1c3bf15e91d761df903c8dab0efc49346cb877e45022d5c3bf0b551ac61df911286570efc19540c3877e030a34ec3bf18751a6e1df8bb88cef0efc4814619877e27c2307c3bf18b508ce1df82328bb70efc61b445b877e116a2e3c3bf1475163e1df8c328abf0efc5624501877e3072279c3bf17f513961df8bec89c30efc5f244cf877e3d6a24cc3bf17c112461df8bd889170efc5e84481877e22ca205c3bf11a100b61df802c810f0efc04343e3917e102c3b5876507c615dc24094030b2912061df8405171111c62ce8e3288df167472744659d8a3aaa211cd690b3a363220dd1db0ae612bc53044018d1e0c8a1dfc9371472157448d43af89ca45e21b6c5850b310d163438cf4864319f48c04311866e4e4c00b43058c1e4ed2175c0f901790ba63588a5285cf4ec482542e3856a2fbc18742738cfe442a12ac70f230907360e68a9528c62b42126c58f27d507360e683f5148607341fa8247a8c6292a121c67d095a13dc27640c18d0e03043d342178cc21a1c39a8fbd11aa233446b884b103239b43c68e971b2a21c4823875d003a0b8c369902a839f19b41978fcd04320b3a0e6d131039a28248d281cf042e285c3478a03039a282450a8a4d07e2198425684f51426415c46a884b1032131c0548b1513a64164a12917a842f280c0e781cd14121d0450a8a4d07e21d6c34391310ec6274c20083ef162a31fc25580a90cc213d42638845109639b446a875d0d963ef2105c991061d073e8988a03140a285450889fd039e4f3433d8655039a282447f8901149a0a948b887630b06235446b855b0abe31fc425889d0f1a4f048858e9504de140480541cfa262284450a8655039a282452683f1140a45c446a884b113a280c2c18ffd0cfa154463f86a5140e3a5c18a80a9202a1e047a741cd9406085c501917b13fa285452683f10962082c0e7889f140250647b689d310ea21e43ff88190fa63dd40e6421793fa285452683f1042e4f347878f250d0e2844500941913a6107446e8a04842f082c503859127d5073e50a81cf1421082e89885571425073e32a8898839b05bc147841b039a1a2c82980c105d23c5446380e709160bac0e7834504c2053447f832083fb21d447183050add005624785d3002a11d20fdc15901ce375a0f8c72f169211ba0efceb11ba106a66e88d011b5106362d186811eca12bc3328e7282eb3f4c00b417390ea238c746414f8e5e3dc412c8e690d2a095414e847b0e56116c0a190b882731714232836c81eb3f9c00b40cf9e8e0492024c045201100864a381b4802f033c00b80211b8604e407a80491fc603bc0b28212827300846e181ad1a8600846e180f50092033c7f18d751b3e071c70d8b7f1c26385c67f87b10f7a04dc29980211b8603d46ba8049019e367c7138fe301de005c10980832636216471040cf804206646e140498042370c0d58ccd0332367c04680f51aea04e429a8e210a66389c0678d430092054400b8595204e15b4a13817325a2049209cc0cf1a8600846e1804901ea35d43cf88690f7e06647c887b30f9606b40d58d9f1c2e33340468b6f107e35ac7098e1b07e62dfc64b8d14819f00840d38dc28043033c010801712fd033ea318017004225d2064c0e1199a005c06d8d15012a033a026c5db1391005e0648d150d3a032468a81751c4a005c6e1814f199a03840268f91027235d40a681b702161f8425f86231c4228d48994175829e01347c881391aea005c6e181b7031a367c4c7918f0a6614d41df414f802e370c0a78e250b3a05d20a7c0c91a2a053c09c8d750a6a388426d862282eb032468a81391aea389c0f68d9f002e370c0d784ce829f005c6e181391aea05340db81750f7a1f540a780c91a2a06a487e80ed242a413485d41a9802e370c09c8d75036e06346cf918f09b638920c6c0c904e505d609c8d75002e370c0db879f11e612646a1404d8f7e01320a7ce2501d2082a026c0171b8604e46ba80c91a2a06dc026869c827303243ca8d14819303246cf8139048e35d209cc0171b8606dc0a680db040a1f543de80c91b3e06744a68d42819b28d43cf40c9802e370c06480cd1aea05b405f81fb029e06dc21a81390099053e00b80cd1aea370c0a680db036e14cc7d640cd8192005c6e180cd02b21a6a066c0c90722053c0d78ccd1dbe0d640648419002e370c0db8c53189e0b9c70940c9836e005c6e180db02da02fc0fe81f90192386c1728dfd019a1f5441487c9031a05d42b681450b261d6c211418d829e386c1e581b11c2d033600b80cd1b85053e00b8dc301b606dc6a1814f0f661f5c7e5414f9a86005c6e18153178e005c6e18d4301b606dc7e580c90d16350c00b8dc324c205b40a78d75020e024c05f81b7189e1f543eb87c91f2205c40b9851d031a10640fe81a91e323894a1392a91e66333443a87e10f3649020d4c53f204e509a0c6c14f1aea386c0fa8e26829f005c6e181b7029e1f543de804c829f350c00b8dc301b606dc7e540c9836e005c6e18b5d019235d40a687a90faa036c10240c98192) (ReplayFast.packedGroup 6 0x16142c3924b00ee16646b38d39029201842a392811ba90016002807183421f92002c5870eee19d4033800500e21b0c1978849006e3bf42c2816b92d225c44b08983105225da038c06703fe161c3bb86bd00e20a4c15d873d0c8610540d7819304b6340c0b541938e5a295496a416b874e481c8e840718e7a190c01b84150cea0c8c16780711fea05ac1a8821903260ec20b5c4150cea0b3c39e8643017208fc2c28347168a021c7fb816b1639019e2c38777082a19d439e84390522423419782cf289a0d5c03881cf1f9a3fd411f838f00cd00162c285870eee1cf42cc815b08de001472981af03421af41ab86430936352c68f8e191a2600c47d4416b8e5e165c4a481a11ab9012e025872f12dd05266e780371291012e844830b004e1ddc0258149082a1d4c2c285870cea1cf40b581b5089a0d941c48449014905ae2e58167116a46e4088836b0d620b5435e82fd0dba111c2544149a202369ca26404b8eee105458a87530b0a161c33a873d009610e41d380b30e5a0c1c96a8257089a0dbc0338675082a02cc21c86a31daa3bac16a829718420b22059cebf190e0b52025c777082a2c543a985850b0e19d4152873d26920d3c3f283652036061c7458199033a0ccc35e8eeb02d6021c24380b30e5e0e842cb91ed08820ae46738cab1a5e17940a4804b1b72429469c40b3869e0e241d68219091500e6397873d036a16143a980a3089a12441bf4027a112009c35c830b082a19d439e8039168a40ec05982511166050c129c523092202dc34d4251868e0ad499692830b5102ce35c8675068e19442af8415207608d45a285850b0e0ad43bb873d00ce02cc1c38253162a10e4128844d03321cb439783790b2e01fc66e835a84a32c5421c83470abe08d40da8ea7127e01fc30e82510593165c68f894884a7194405c80b7034206ac16480870c22094c1d58419071614642488949145e25f4174889f28762a221d5cfd11f01094e21c924b163a01dc0c9c72f129102ce0d791b880cf403c0d78b150872272a01cd0890616009c3bb86b9007202cc0c980670d721ddc20a86750e7a16143a981a1089a2c5486682cd0e5a10e413f8ebf074d064e4b787e5082a1cbc0c980850c2a1284351854b016e1bdc24883ad0756094c21c41938b0a166439785470a92161c37b83ad032624d2059c6b90eee105433a873d12a6481c90486190b0a02cc0da8587016e16644b7872f0a8e15245f1844706e70a4c25e832283270c1c397942a8167105432586750e7a028c4a992090b0a0a541488caf032610e41b9811d01661c440f8859706b7252401b8b0c8293336465b8cb100c232ea059c285082a06843514039a746161476f9089004e1ae435b87770616105433a82a50e7a019c2d580b3258a11b40b081d32122084c06b80b90b0e1a8c8668ab30b620c1c75f8599007238bc7078d17199e00dc7d34039925e343c0ae84970292368c7018cd3007238520a4c49702922b7c70e8d410a5e454a0a4ccd9199232dc297814881670c2c39e8675004e3b7c03385ab21121ae435b8777082a16648f682b9016634e41af8a131b82518c8b140b38b3a36bc71180b31a9d0ae62388dc480cf422435c834f0ca1009e1859089082a19d420890af0b0a23440338083010a481c25386110942084c3629199004e0ae420a90af128e1cf433a8f6911a2020c1098fdd0822481c2c282a50b563b1c1ad843903be00dc1e5896886b73b1c7ee8eaf0e8a4d2c232835f249a2dba013d1991fba3abc7b486e90dc61a7c3f4895b004e166c097846506be2892033c4150b0a3a7c20886a712a622e4991919900ce0ae61e8859880cf10443538953082a3a7c14288d10c3219cc45c932323323f7439e8675215e1b9c2c285870bde0a943a282b9036a05b46748caf0146019c01682d502060a248cc84231a5e1664918859508ca106429981370f8a1efc41387b3024a048c1ad83fd07ba207c43b908711d10ae61bc80b7057206846fd9355257a48c42ca838f0e5522e646888ce8d4f234445c86a691a3104420a807d066602e491148b9882a42bc37485851d3e0f443f2865103324c8c45c46a78cea1cf43538323095610542c285871d3e463485784110bde222c3628f690d6223440548dfb035e34f446e88e71232236a473c8e711d3298c5528ed914ed239e28e856f10ea20644738a5d13b2243c5338201147d239e5ba89e520b229ea46ec97112f625dc5ba897491a31ba437182d511a23ec2353c415215e1ba437386e30b0a19d474f873d0c9e0a5414888cf06621a9c358861d11a20eb41d5893508721db46ac859491b7290c54689dd1512080453948d182c216ac01048cf8b0e143c9b0452592e225ec4bb8ae312e908d61e0823515ad094612885e7168a22cc35880870a4a148c05c84e091671cbc2d6489fa8c62c0c235c55116690c2e185846a90031614557446b88d61614555446b8b0a1574544430ba11250d4400841508d6147445388b316063ce420c887711ca227c7b2946313ce0c2c56348b3a8c629b45258a8128323f144f3887711ca4f5a453d46315a5227e344841d28aa292a414c2d9083a20a2235c801152e29cc3438a930e364eac471881908d62a5c38d8a732756237c78e856d16563ccc5438519100d11ae23590b51133161c52f4887a8c62aaa414c4af16062a3452189dd1526)) (q (ReplayFast.packedGroup 6 0x16b475f85c880ef00e451c834700ee10d479d896e80ef00e439e85ad082a2d141a3804f000a1a6433a80770222185c2c3850d02921754097876b244e0ec2097ca331cbd044615a8957047239f414182cc80ef00e49a98a390b0e001405b807709fa1d64248838480ef00e403b8239035e06840d58415009e001434c86170072161c1ac82a50e8a28cc2868d511bbe391c6d88153098501de01c81af082a340a027c4150072161c00286990e4a1a4c02793b50bda4a04250904b23924c8431093f8809f00e433a84150e7a001434c85870b0a013c3008259022240ec3928a390b5a4ebc28c807703fe06ac16982cd052e0884248875909fa167c43f887d1f6e3c7479c8a89210a2a9203bc005009e180401c873d0e4a16b428c8587275e105433a86990b0a0964088903b147201dc16982cd052e0884248875902d606d41ba812e82d71a4c392816d15ba12b43ee816b10ea15bc544416ba8c611ac2dd8ac080ef00e42c3873d0e4a4ebc2d682fd0a3219d420a80050d321614027860104b2044481d8a390baa02a405b81a1035e4854248900f0eb20e5432b84fd1d4201dc9ae8a89131a154c0e541118e4a0ad48a390c704ea021c77880fb022216b49d790250a72430a027c6930e4a105401c8587000a1a640278071276a17b425092812096472499093f880e30e3c56b404f8cea00e42ea82b5000a1a6420a91e30d261c942c283770e7a08e42d69415089a01c41cf838f201e069c097804f00f24412097c039082a2cdc33a81af14721384291896e80e31a4c9da862121d900e601c940b025e01c401c412f80720bbc0028699030a105439e901b218e04bc8a382950cea0b5413d808701f606d40bf831502d50616a06803882d700e402e8585000a1a6451c877f0b32005c0cc914722a2466201cc039030a20040c28039152e061401c858714e22aec0b58ac30b7a2a120b5c415157600145388675032627ac0b58a8483272aec0028a710cfe1ee443a88c4830b06145498415000a28e40c285851512161c52f8a4309fa195c25787390d3219d42ab8a05150e073c54691d70406064c7804203895e0a4421b897520ee21d47db884b205e3a4c26341cf800a28e452f8a890aae2a1c52181cf086e25d483b88750f7219f453941cf94be0d0c48a891913ba19fc14787b9103a21fc463867f09fa00fc2cf831d0636158c2b08f58832719fc14786f2830b518c2c38a6d149600142c28a39155606140c989e70cfe1ee443a8fc51501064e20a8a39000a19d40e74185882a28e40028675032606140e7c16b1501064e257873b1472001427e86570cfe0a3c56085a108a2361431c416b89fa12bc33e8fc502d621d208dc26b112d0446088811b036906164fc85bd13e505ae44e884b0cae131c35280a9062a424a0a4c5871f86001205cc41f15c900e601c8a4b0072284c2c280050cf6105433a834314722aac04d84af0cae13f40fe884b113a1ee4263910b146e02a418a82d30512145436d86d30025026e2c38a6c807316140029463151200e404d871b1486246448a8a0501724eac53940b98dfe17fc329871b11c623847db889d11120b2c2db85b921d60f5c399851f0926088c3c3409b800a17fc33d945500cf238c44e9189113100e6a31875b151a001434c84150e15009e18a9416800b28e4844830b000a009c34686910d1e105435584110b0e16142cc80391dbe4fcc7258e371aaa0d7c03340398d1e105435585850b3242bc37486e30d5a0cc434686910cea46640d5910101660eb2013c68d0d221a3c20a901525f2443c643802700721cbc2c281a10b321f9421c90e30761009e20a9015221e1a4434780270073166c0d581a10fca10e40c28948804f105480a910f016e02e43238f4125f21a34348868f0cea1cf409f82130b0a06bc0d085990fca10e40c28039004e40ec24888b280731a3c3548a55244a42ba013c585082a009c11b816a804f161409f83c502910016844830b004e00144b7809b0286105433a873d032600e481d8253116500e65c58753027e15942c285870ffe050c20a86750e7a3b7c01c80b7040612442428393286208fc15d8287039d08fe39e8323267a201a101c02b06e500e620a8675219a0a4c01c41cf859a0b3c8a180b9016e0a4c36e80870922112a0c9c5850b0e0c2c0029089004e25bc04d87ff027e14cc20a86750e7a0cbc35e8eeb0d6210448578e9f231a121c24f8edf27e61b9c4038d372696502c1cf85ab1a1a06d405485f51bf612ac69e852511b6239c9f682031a1a36fc22f878910761fac00a8d25037636b204dc13f0cea34c436186bf065e1ac42f3836d027e3d4c04d4037806e3ecc4c1409b82861cbc20a86750e7a161c2c2875303260e6c187852309521b74644832312ae026c052911683270d1c1c68edf201e16142c3814980ce47b415c835f08c5019e5078a09142e2804502834113a501860b08f528097446c8bf4005804e0c2c84484150cea001420890af0b0e1afc46880612236012a030c415215e161446886750d7e161c030876d0a1e165424f895a80c32e2c1988675082a42bc37485851eaa161c21c87e506ca3a2c5cf802b0149001601390890eee161c002808500fa0cc4287944c80971b8c37491d8800b422418580270eee1cf4025800503421f940338061065e190ca2640618eee06843f281af0356) (q (ReplayFast.packedGroup 6 0x1fac0228063006a124c3c481a7035e30040708b6a80bf168c2d0873104e2126c3044011872a315c03185a30b42004463a873104e2126c40b40338b4a1684297845680230e5462b83a5073a2d5c2d385a1002207ac1d2839d16ae1b9c08c823d0202310c0088279072a315c0318047091a04ec63680eb00be319c221913f15ae306476f803317620d84476413b891a011c03184a718263004073805f18ce4eb4221913f097e135c60c94a716d504660808c43002209e41ca8c5700c616942d185330a7a31ac023848d08ea210441d88151d6a0d6476f8bb10062250498f8c0118da129c60941018232050c0a2813f09ca31b409d853d0a4631ac10580df01ca2e440808b6a82770464008839518ae0e941ce8b570b4e1684459813b061d0466008839518ae0e941ce8b570b4e168408c81eb861e16b409dc9911dbe30645d8836104561f8c40781ea82330e941ce8b570dce046409d820b047b31ac250899c82770e945ab813b18da03a406f8c01172207642a6413b81ae09e42538c130ad6300409d80e101b62dac5c882f52495082e246804700220e5462b806316ae169c2d0805f18ce14dc56b8c191dbe00cc5d8879106c23fba02fc48d008e018c2d285a30b4200d488180691026210c415847508ae154c29783bb143e2ec2008c279072a315c1d2839f073a2d5c02f820b04d209b437381191832310c10c853705ee319c1438011050631ac465832d047a057c2df825300fe185419c8fcf09f20c8c1198fd8850f14ec63842838996171c9be42538b4a16842729035010e31b45c880fb01ee138c6008b6b0b3a1304281420b96ae098c1388269185e31d460c839d074a082a128d12d17cd018e2d385a300c60944600815302b205345d88c57179a0e5476f8c2f2242169c2d0825284a3055c128425386b20dd41294259834a2daa12bc19517cd094e1158c1884a3069c5d841d58bae14347be84d903a9090e0508580803b0cbc286800504a6095c3be824314d600141978acd036e0cbc53f832f04a2235440c884b0cc20b6415284f5095a3a5c00e8acf0d0e13b2128c66122e22a42121c005062a090c12888d5113a29bc32a832114b90946121800514de519c52f424387d6096445588a9109e0944520884709fa195c0db82d9054a090c693801d1d2d090e05f824284a3001412c88ab0f16096c27e8c9b193e195c1288e51050612b473883c907a639240d18db285072a0c82b8a8084b719ec33e8a8484b30c5412d425189fa32840db82d9054a0c5417c82fb1a4e094400e82c509560964455825b9e9a442c33d8a8484b313f432b8847098d095e1298005065e06dc152831504ae29bc54182d9062a2b3432b828284af00143b9843707d606dc16c82a504ae195412c825b05070c8445588a9108e213c74b801d0485096e53b904914e5096621b8a2e84af29ac34b873f00ee29fc3308291054a09647de917504ad096633082d911aa233446b884b103221bc3c68e97003a2aa433092e31d2e12b427a88b108364bb4276859f09d6490434186bb05a1095e12b85011421095e3828abe84a70c541978253000a2ae2129cab514ca29e47a68a8b229e22aa128ccdf003a349a11fc28f233d08e646a88e3057a3d420c7c657031e407211ac4ad0cfa195c4258819113a228c2638d9505b60c82112c69504b239a43d3831308f6032c22d42239e06451473487a7088e4a12109c6792339080e65e8cb3037e33120e7c529005905260a48587152e2c048208ad480a305fc02841cb8e7213ba0c9c73909621b920c2c77d062105ae2688b59053643143488425096e060c9d9802c82932a5c0c981490a3a29c4257800502d60a5420481cb030a4e440b687e4830b114443a818510963fcc4e1866d16a9072e0c9816b000a29c428e8149069e218c0b69391030a2c2a0b5c16b149d0616228870d0b6221d443988771f6e217c46b90850a620d8c3a4416b832606140a4870d039616cc10188cd02d600148b98af282d7080c466885d108a06140e585b50292088c2d980330686064c15285b1095e073c54b90c10c1605ac26280e506c6126c10987911f2248fc056808f2655084e002895c84072a5c538886f1cdd073e1fa8748839729c4a308a968327064c538406b844a014c2dd888d02da2134430806a83272a5c0a489b7044a51820c2ca9712b229c20b5c1570c15052650c8a2d146216f451141118cfa1bca033c40d25b227740338a97286a00145448a93134e25d438d8421016f161c73a8a5e80cf019c1e88a9080cf0014544814900ce101c54580b3134e2774145840713ba19fc2c3803f14bd019e206814900ce02dc54685870c6e19bc388876b07ce4ddc65a9039058d02de08880b68293019c5468a89152e2a2c44c812f8cf612bc3dc81fc80cf019c5454111881a1da205bc699066e005c059d1e7134d019e0338a89152e269c5398a930dfe1a642d891d70ca61ce427d867d09621bcc441828b044a18ac57d8a0480cf2a2c33d8a9328aa17fc03340779496013e3918a468073147c3af4005800a1a6433a8039009e1dfc2ea404f8e52013c01c84150cea01dc1a38235016e1a5c49980b3035e0e1a05bc415009e001434c873d0072161c33a8077275e185c2c285ad046a3afc1918449275e0bf45a286990a1a044425e8023016e096c16993a9065614e42544111846a) (ReplayFast.packedGroup 6 0x57c0868c7d04c609c41348e051c9a37bc4c8852c810338b429f8e43091a011c6e6815b0a6606dc00f8ced1fba385c2728f5904e23932019c49701ee44ac72440119a3a0df46e68e2d02b2005c63d8c7d002202a404588031c7602c40db81bb169e392c6d28115026a381457e82a50bb20e8c0198e43259e14fc0408137010611f209bc02b088e16b411d403395fa0abc15382df005e09b40ac80e7091a00cc42a90031b023b742ab82492682139c1d741359b9a005c0ac808b10060e7c71d40b1811602a400b826d02b2039c102935b0fae1f6416f8f911022381405682a50bb247341ac83b880d3124c24d848d01ee39047268e4309a6067c878851711261432003c1510a6a3904726848f005e010c0588e17000e230c435882f105620ec87485d10ba617f4702813500d1001e0218e4d1c8214d40a880b11c2e123c0178137107621942b386050f1203846e681a7000d04de0588e17091e00bc87485d10ba617cc2fb8e05217a04d689480d91a3902c6247802f01c609bc3c88789217a20c441d88c30be643a2003c0b10a6a3524a16800722020a041e281b72031001ea228006816305a40b294451a9250b4003401d81ce036c70b8d1d016243f4887801d242902c607484db1c9101b67168c7d04c609b41388e051c2e3934949853680b7011c8138e428003392466a816901f620d40008e4d04621a747218e410982362400ac1a71a91000641e87af0fe2392466a80e5090200046f7826b026a35249168d7f0722065471d8da5011a016c720849d1c864ab468e85f10a660e5400a8e0480b71e8c93f400199aa39240b484810502016c8d8800080b7390c02d821d1a91016e7248cd501ca00bc0ab806d245638141c78e3b00121e8c3d78cd500b64ab415288c11a3900260cc8da4800320d43d180e51a92121c24e8e41285a055c260800108b21de405885b100120a948818ec104ca381209ac0e50902121c0ab922d0e0235fc0228119872a3812080c2c10b7e0d5207bc48d0926390c21f8e40812f0cfc896405f887a12242294033808e12340fd401984fe171497d4011803200cc63384a3002204ec60084d324cd00460088bcd012e2ec408281190d5e1efc2d285a700222f3404b8bb1020a017c02187850066319c00c84a325522dac0458b9109a64bc2075d1f10751025e00c803318ce00445e6811920ba31ac2468097034e210c60087c711e603da031c1b70971017e018802f00be2ec200cc011179a00646008063020a042c12b8bb080c70064600811900c6069c5d880eb00222f3402185a70b4a06ac5b5808d0f0a1efc09b40eb806200bc12c8bb080c706645f3401998da125c074859d02022ec4018806302320062031c0630fbe03ac103401980c621b400c410180222f3408081b901ed04660198c6700222f342998535204e31aa080cc6d0b3a03a424b803318ce00445e68063040e1f5441d809718d64a0425f90270a663e9409a810117cd025e2d285a30a6a11d2019c5a50b4200cc249811908aa2ec40a1803302322ec40088bcd0b4606745f3810b034e300409d8139012e31aa09cd13322ae04e204bc03302322ec42d285a10926115425f81a7180204ec0088bcd033a2f9c08580350086018c2d38623093e29545c8850f16d632b404980ff0f0a1e0c62187ab0f221e7404b831716a104ee008813b1799050e63684c100bd04ee0dc81bf17ce2e449878c7081d700445e6804300c606e40df81c117ce2e4463285051886039c034826d04c2315c1c78c2e806700cc600882b0f7600445e680eb17620414297933e827314d4874410183362daa075c82f0066300407580f7833a2f9a075c7bd00222f3403181b921e9017e0d78b6a806720bc01a805f0a5e00cc5d8405f90561eec0088bcd00be44f45d8405f905e00d4019c011179a010c2d385a5034a06545b58be7011a042c3c1401b850204e2008c063002230bc02f8163072231940198c6700360974132826118ea310c26784e501f603c407b8c6d18022e445b5859d01bf070c1728760803703ac5d880310066319c02f8011185e011403185a70b46092c3f587f3003609f40808c43027231b424b915d0f262dac07480df18022e440ec910e8273128c07f86728203017c00d827d0b4e168c0088c2f04961fac3ea80eb176200c40198c67072231940228063263e31b42518c130ce6300407c80f316d62e440e191768037169c2d18011185e092c3f687e30066319c02f81630b42306411482a50202125c24d8c6d18ea13941428c4300360aac5b541018b4e168c0088c2f04961fb43f185a1183208a402f838d01d60e1c3fa889b0fe62ec4018803318ce058c02280630f26035c34e8c750c0e0c7c9f98c4281d7017c0088c2f0b4e168c2d0810d1dbe456c1ac8c1904be448a019c05f002230bc0198bb1021a03ac12f915b183100ce249805f072231940088c2f00c6169c2d1852f006620dc41587f30f76092c127826105b20b946218b9101e23e14128405f802230bc2d385a318ae098c12587ed106204045d8805f18ce0466249803280bf315c0088c2f04c6169c2d1824b0fda1f8c0808bb10232306480787f51136017c2168c748233169c2d083610455040662b85a70b460044617826304961fd444d805f18ea2d5c0758c671dbe129456b813904fe171494840eb8b4e168c0088c2f0496))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc0148d49020a052c7c68125038a1edc6d287a3257e015a008c007001e35fc0148d49020a052c021848d0a6a392c0108797004a03f40088e41001e35fc29a848d00523524082814b10ce458406784bf0c0a222c7264025805235240078d7f169e3e32010c4f100523524a16852f09464aa4269850f1d3603f474f801ba08a06d2003c0071c9500462518020800f28e40148d49001e35fc63e8007090e125c2aa855b1c92018c7c640079472017c72180071c923f740f080ef001e35fc0148d492512443c012808919aa004400d806d004309740108169010d01b601893132531006e0778b4a800f003c6bf8535005231f498780f31b4a006c0f0910f0972335425184a7285a001a00dc0291a92003c6bf8dcd0372006c7c6405f947200a46a4800f1afe017c0348dcd1fba4c3c079849f0a1e369426981b9285a3e32034cc7d01de4a940f094d325123f4466a90d71b4a027c034849f097101a663e8e4900d2177419184dd250101a60078d7f005235240a58e41285a130404b405f801e35fc0148d49020a052c2998551204e390409287b70f4620d402f8e491fba4a940f0928919aa022493f405f81e6127c945850f087612fc3bc405b801e35fc25088591a3a00260e2800880af065c66a4035969e49ba000c1ab000100a60d380288067065c6d240299b9a06746d2800f1afe06e40d78cd501c243446e6819d1b4a06bc66a80331fba01a40078d7f0372053402185330a6a390c24f847d005200d407f86d51a32143c7168e4d097e09c4283403599aa0384017800f1afe0534021801719da38b48ad85d9059a2712019c0e1001e48a46bf401d9b9a038400e8cd4803f4314188401ba85a005625192b2801f392c00781dd002a006c66a80e50ffe392200ac01519aa006e0d5800e802b006c716815d003e3694007816103ba0054721853f00664b3c4528029020635248958e49006a025c2608e4100b600843cb4035a04e50b200ac01f1b4a0234017801b1c5a0574007816103ba489c63e8047091a00d45108f570f261e843db887b247e02bc15284bf002a01246a4942d24aa4f546f7835921fe119c8e694631c9a16c470285d30c110126058932c802b006c716815d091a00bc02380351eae1edc00f8da5001e44b400a4035803e3694046801b1c5a003c0b081dd04da09c405480211c2e393400884e51c91006e1ca8e05072238ec00d8d1d003e369400781dd18fa14ac01a803d8356335201ac2e503920ad43178b51054a1eb43f78b651bde46ec56c85c3042a3934132916c803f0664007401b88da003a008ce41285a3232007cdcd021a00440078fdd00d2015c81883911b4a38ec00f816302b6347404988031c2e006c2728e411c9a00d401e80ab0f5a012408c40579b9a056c0078fdd021a38b402b805f1b4a01b40fa81f31c760df468e8093040a200c3ec8e171a323934a228931261101b602f8da500ae38b46e6800f1fba01a40ad8011021a4cb46a481b500624a9c26d837d19da385c06f85170aa23934138889680bf00440f4907480af00440db9075002206dc9968dcd1b4a06ec68e81f3221e06d201ec2e50231003e6e68011001e40c46d2803d072238ec086815b040e1f543d4801f1a3a024c92e8118803f07cc8878670801f017c72180111b9a04347168159006601b40f990271fe2443c9968e41285a392466a801f00ae003a036c05f1c8600cc6e68e2d02b20044086837d1a3a007c0af932d1372495c0db8e3b1b4a081c47887d905b20b944088e05077a0314726405f80223734086815b00be057c99689b924ae06dc0f98e3b1b4a081c68e87d50fb223c43d4881105c20b9460f8e171c0a39241ca84e51c5a0ef4726405f891a37340238011021a352400f90311b4a041c01e8391229a50b46e6810d02b600448188da5007a081c3ea87a91c76017c0f98d1d183e31a4724801b1c2d017e6e68011206236944bc803d837a027200fcd49006237340ad801f285a3e74010ce2d04d2017a00fcdcd0062056c7ce8e2d1b9a056c10683b5007900466e6810d0a6614fc72180f7003e00840408cd5002228e202fc06d1bdd004624680471b9a056c63e8fdd0022075406f8d1d097e134c95f8e41285a1e84419805e802337347ee8e2d1a92056c63e8017002209b464884c9261e1edca16912d1b49037e7168d490062145c07f8e4d288a09c43c990bd10f650b4a0985110b621a643064081803e38b407b8d49006214fc721848d008e37340ad8533021a28e47ee92a71a3a136c0d08da5020e06ec6768e170a2e511443392a92859008600f80f71a9200c46e6810d027a020200fca3918fa051429582b5003e03dc29f8e43091a011c6e6815b021a3f749538d1d09b606846d280930042005c401809d872238ea010c16301f219dc7268d49003637eca16811b1bdd007e0b180f71a9214fc721848d008e37340ad8533021a00840db81e903ea07cc6d28e3b1a3a464c00f810710063f7470b801b09ca3904a168e4d019e225c30288668043335463e852b013a3f74010816301ee3524018853f1c8612346e6815b021a0e449878e3b072a347470281c30116497440187ad1c2e01242728e4c813b373407b8cd502b606d41c88115013a38ec1ca8d1d01be381204ec57b1f5e027496c80d4821b038406d8cd5254e347207bc53b18fa02c64598ede8153) (ReplayFast.packedGroup 6 0x1a62ae8a86808301a4869910501fa1ddc2c2806f000a3a7c4d58587081a298c52286650fa60c1c4f08aa70b46010453b4069a20a15b4a318067000a290c53989a706860a341f984b100d103ce38e80f281fb041407e8359281a00142c289eb136e019c557828b0e72040c389858714e20c1c2578e6f0cca1a145644105800a03f44c180fd136e293c1f98343051a2a5c752880081fb4414082800528c603f2082c5850aba019a07eca431d06269a068c42f081a05fc3fb83e90c8e1bbc79e406f955601bc522946300cd01be08282a515462aac55294b701fa1ca4037810901a218949ba910882132a9455585ef165217cc5548aa70aca2244698889501fe0bca037c65f15461f4c0378aa9214e20e4456934114ed03f632f85a115561c0c48f83f3051a0d0c39d8aaf01fa1c6c03790a701a228f41b38885111e09b41db87990ff60424159855d0ac21e5a037c5ef0be601ba082c0051355040e0a48ac282031a4432440fd8e360fcc1a183cd13c103de19b9109002d03d65368aab158e2a4c52586f512fd03ce2fc8212818b1034525406fa28a2a9a01cca8914be2a5c5498a050cae12bc33d8703068600144d380f3051a0fcc88280c5023e2a344ee866f0e2200e40128a7300de2a3a01cca8719de00e454740f3952e2a4c50289a702562492077ca4b1aee2b1a072c6550e8e235c3c688d5113a13ec19093410b3e09bc24d855920f5037e00289b305160a344f387f9149503767cf8de481af354c2978e5881a72a1c53a8b81153102ce0598a908197070c0a98803001649b2064c321064a4d02062c28d0b421c6c39b88a31e0d02ee32b84ad022102c62ae8b2c814b195c2d185f90cf215745938a59138e2a24455873b051a202a037cd5711c63d9202bcfb90b01011e9a8805c807727ac43889da800700ac01d8fc11d9e0d241f68fc1236a1d0c2138a392332000c822403b805602941a491b5056a1d0c02b819d07d20fb48b3838b0c82193c150858f008e00ea02bc0a500ae06749a74057814a0d24833802b236a0d241c080bb01620a6c1f282a900de21249d085c50bc6162402a842700ae23f488240bb814a067483240b18692031407890db1e123b3a052c8bf06920e1c05283ed053621240da40a580560ad40528ecf0b1e11742bd817f0b2d0296052857b236d02960158349070605fc8cc83910a0a02ea041cfd501e6104c069402b805601ee4b78a3880570f8c03d802b0cda0d2404183ed0e861af42d7903b091622ca015c34901060fb476782b50e8600ac28580b10b5e15fc8db842b014a151c291817c816300ac28591b5056a0e5c2c4402b805601ee8da834901060fb403d82b50e8622cc1cb8071019208b405840c98d961622038c74311660d241f68ecf00e2087c058c187092100ae3a1808306920fb435486b3014616bc35b86130afe143c0528441010a06740159071070d020e15a858e80f701ec04180b1025a2cfa062c2810e3102de16f8e0c81630f041e18086814f0f147af93ba813304a40d440098a3a00243af81130e422b1c4f38a9f004b00943d38e6905320a741a98c2080272a4c521871b00262a5437e8e7b21f6452c1fa83cb140a42cc8398a5f0cb613cc5464013800a269c38d801313ba107405b4013800a269c14686690e7a1c6c39c86910162281438183430026146436d91eb14e612c4343834502e605b43ab88a314be197c5468711273a07c40658099014d02c600289a70e7a1ce42c3802114be063454740af8e3e40da055c8d311c240ca054cb0913f502761208ad2810318ec18640038af648bc001406d8e7e1002034cf6d1042422a031c28d07ee05bc751814107b621dc36888d71341017e0b790cf1d462334437814080b70cdc07a4057a65a42dc0da404d882e293400040478aee102a022c2b50716403a020c4ad0e760a3c82c868b114100f602380451c1100d639d8d8a8067074454e403182ae2032014c1b9231d0096218822480430d1c111401d81ce032200ac64d077d00460b391b8801f010406e40098e723c5a003cd6d056232f2000c001003a003c6bf80071c9614d4721800900d23472004c00101b200f2003c001001e35fc00380091a3a03640e2803319a9002600381b70356000463e8cd501ca038c72481d51c2d001e00080d7001e35fc0148d491f1a50b40d58cd501ca00547244001801e35fc0148d49020a28e40038d1d002239247ee80010aa206640d58da519aa071435787bf0f863e443d78c8f09ea49d2000c00f1afe00a46a48105029604940078d7f001214d472185330022392424b80291a92052c018804318fa1edc7ab80011c5a0ca4131826d04e237bc7028e171c9a08642f09203009a040473382ed064500060078d7f008600a46a480310296004472484970f6e3d5c3d887bd001214d472185331472392c7ee8001002e09bc726805b1299002651c80111fba001c68e800f1afe00a46a4810500421ec43de80090d5d00860078d7f00522c6a008ce4b000e003c6bf80291a9204140a58021002200d46e64011947200840088e43093e003c6bf80291a9204140a5804318fa03f456d850f0cd612fc01285330aaa409c23e84831d76390421d868d028e3e242298323010e20ac0b487bb1c5a049c136827106b23f1c70b8e4d056e180a012c0111c86127c07e850f097e00840038d1d001e)) (q (ReplayFast.packedGroup 6 0x4e020e1c1b7039640140e18eec83972bac0e1c3911c6d0016002877083831c6c3908a9e82eb099c0ba415582ae14bc09287b11076033c249815482d705ac68341bf81162d4410480ac837b054c93740538aae284c540805313cd03c60a480f11f8106e607f9198835336d40e38d9081c7038c7dd41a58b1e466a0cfc1ad0275010614c829d0081066e3739440832f42747728fc4832721e446c874a80e30a543a188b300e208bc248418d85e2519a0c2cf1d0f16514c799417b89b606d20bac2ab01a103a607482050fae3e4404581751f3504ce4dc89470a7605f204bd1932332378469d8cc51a0e055c083809727da04cc81492ab204504ce25f84f501e604cc93a4097a25a025c3d884f51fb505d627a92be82d7167469341698d9a417a0b3c0011af61dac6be416590de12c479985730db60f3c0c9413786063ef209ac3d511be0fd487b8f731d0900ce095813501ee0cdc00b8033026e4c9a0b0c18b0fc9057e05d906e82bb12cc06f4159a09e02720a4cfc106760aa20a3c1ad07d9050e202800282830a6c9b68d76827b36d46c881c51a5504ee0888000827331fc08641378e1246ca09ac1130ec904be14d903e825b11ec6ac40418e82073c1714005800a010200dc005003504ae0028184824f00140e6411f800a0da208dc00514990466002817a801b00140064115800a4faa089c0051fcd0446002877a821b00145374109800a27a2082c005160d040e0028a8281fb001456a40f5800a105a079c0050b1103be0028a9481bf001438b40d181c63e82064c57b23d90316002877c817700143c040b3915e03542908242813b001455c406b800a2ab2033c0050499016e0028ad080a712c474388d5119a40443f340519252235444e88190caa13ec8d68ead0db62872026c005229500fe002804c807301440b54021895a0302009c0050efa016a004c33702e9001600480051366518c01c80098012004c010806f140a2a1c5498a970b0e297c42d8a7315162a4427e86650b0a2a24257806714860a3439c80050cfa02ec770803f151a02cc1568f0b086e207443a87d12209004e010875b00a616145448a910b0e004c52f4053804201ac33d86590e6e16142c38a8914be12bc09784fd03fa212c44e93df22160a9c029406b951600862c380210b0a221a010c06b004201bc51c840d114e0d3c3948429119225b43a9849880d700840628b030eb650d4a06910528c60272010c0210012518c5094021848e0324062828d0cca12bc28e873d01a2037c88280210ade21d4453946300d62b1a06fcdf3114d0346257851d0ade21dc47288a728c64f5c4f340c9818a0344a3180c90b4619945658a4b0cf20a340e58a8081a31ca406284af0a3a15bc43a946301922b2c56386930fba2a02064c85b0012284a062d46314d9029627d84ed09d20324961409b820e3b8c092406fa2aa28e2009c58500ce2a5c521801312ca4412034c6eb05a5014e57f8a8c80831dec3939358804b05bc73b88cd12521b3c36890950ae1002601280090b0e16145498a6d155639bc43a804115a601bc06f859880830094549858714da00144d985851556002473788751f6e014c56087110cde212c2578665156e0d6402091050df201a452593351d3e2b2c8f184fd07ce4ffc2624041804a2a4c0048ab70b2251d2004c0250082002404d80a515a62a4c88285870b0a06b40cc8a6d155603d4581841923820272052c02501362b4c5498009220a00144d985d10b0e16145368aab16061be4052409b801201040129363258a0d644a98ab7000a161c0d581a7035a0664536876d1596517c97b84fd125d0026012809b15a61614555800513662a4c38780c506860fcc00440c5804a50d4525409b804a16145558739000a26cc0688a81149612c41a18a931f8a21d443988791eea461c20c8601158e168c341825521062a7c8cb8aca8083009400280410b0a2aac06f89b31526161c53686651cde21d443c8f7500de2b4c0688a811496355c8c393cf158d01be0128a9314da00144d98fb700a62b04388866f0cca2adc1ac812f159601ac56385e90bbe17aa035c5a30d021452020c585220a001401289b3155601a454980410e222b04035809a808300948828aab00d201045258a93000a161c5368e6f10ea21dc44e88e500de2b4c5818f65014b03bc04e406f956e3d1476589e71fa609cc5654041804a001402089b280d3009400289b3018a010637c8a92804b01040129435009d009651c80250aae01a454d4025804a010451c806f0766164421a8ef880df0104012843700de15744ee406f808200942c89197086a426c381806f07e600940208591232e0294a07863b051a0d0c32c86d7063220240798abd04421c4477e8f2f1e223bd2052c693282101bea318039800a269a012c0a5009e0094052858506b20104037946300262a442c3803881631cdc73690510f310296a1a8040804b161c07e8aa1008250d455d80050b0a29c408181050efe2b3c18880a5004a02c2081c585155e0d64081410586b2001407e8aa10e5e04142c28aaf008250d452783430e221dbc564871d150a2e3454b41058b42168c56185e9159103f62ab8aba808328e4020806f8b0a01ca020c041220a15b40374073a8c62a22037c0050e06518c03389a7148629cc32c834302de0fcc146867d0962482c36d86d300e5) (ReplayFast.packedGroup 6 0x298c7908a5c8027004c3aa8a6100aa03ca009c10d147e04d4509810d147e42fc46f878b103604e4642400981ce021c088811b019203d4882801501e20d3c0c591c70bb6002407d804b0026019207dc8fd1dbe006a004c2eb273e005c1158009022503d60c382a1238d03c607980e7810e032400a85830222056488280b727422cbc7af859903723bb419a8edf1a5609ec07840b78222005c2cc8d2b016e039c4a98e36816f0d746fa80e3239a02da078cae71ab5039e88285990386262a064cf3f0235030e50089b50219005608d8f3f010e030c08d90050222471c00a801301e1030e96c811a810f046c79f811b2196032408d81870306030c1f3802d0e52057c1028775001e021c2ca40e393a604241fc8996810f148c1f3872902be08143ba800f069e0694043853f02ba03ca064d0790235030e214811a8167057c42980010027004c004c12b08f20022052c5831f86003a043c72f025a2c7203ecf4b220901e621c8071840e07540e9820c80db01c40368a5b00e201e456e8a3880f301b437e865500e212c433e807905b228e4378807d09f608f42ae81851286472c0e791ad0ac6214445588cd01ce1b7c4378e9902ca0294830407994721bf437880510aba27d2038c07900e201b451c807d147201b42ae80ee80fb05bc32a86fd1ede51445394079a20a01d62c8811480e301cc036caab00b62a0432a8b8115250116022811a80cb4004597822b028d018682c8f671f79003e51c800f0b1625ba007c20514720194122800f00c2441473290b1018601b403c839f00f61484a00834d08e6062409380df02d208bc6b790f101ea47b2036c061275201ec059807480c30814a12400f80ca07440d6800f0a4201ea007c07100ca091439f8581097612d40d3872905c6049c21a804b2512254c71591050832368c68d8e451a8e071424b810702ce2dc4030807f1c2a118471e800e80cb08147328199147201940c5857d0e7e0604882819d03464ea40228243024e404c064406583ce01b485b8205237e0e8c0328a390e7e15f42bf85ad02fa066c09380c90b06446a036ca39040a1cfc7a791a90a4201d4a0081e700920e44043807d070a0e7c9d491bf02fa049c06f858303e24a042bf81990342068c0368d370bca032408c820b002a38546fc85cd1a1615a41528dcb1c7e47a2043c205235201d47a78521280228e439f8b7101c603ec2bf818b00aa05f4093813f01be066c06481890b0607c4112849f2502021c2e68237054503ee10284332351038e10291a900ea14847a78b711472082c0c5857f2882032402a8126816b18fc10d806880e30814732406b822244140d48e5480d33f5411440119c1a39541728d2a8003102414a933900ba4d3c0d0829508120174767935100e20e441ac82a5078e01a405d800107f620943d188230f6a01ac882934f1ac6004428280b501f64b640f540118002004400b80e3197217ec65e40b595f202d4101407180ba4d3c9a893dd0812061c0ce875c80d301749a8934f030e4f7420480690eba0654088814280d3102402e829503fa4d3c0c393dd1d9e0ad41778743071601c49be81a100d20664001406b80ba4f7425f80f280bb0a54204933900ba091c0b0824d00d61c6c2048295069e466c431841902da418c5318661215501ae123824d0e36058402e8409069e218c0b682952336106403582490219093602d8161048e01745368aab1e4a2a02125ca6d152651945554249895e2942123c0fd088a091c7de88cd10de0d3c431900102da3cc4557424780ba29c2121c1271d5100ae202802a839339540e48d2a822f489c08b424184ea06fa11ec655064222ac3c581850c6908ee34b879a808f011c844415f8d32057a00fc699003d00ce34c803280271a6400940f181e24222004c6990011050e0a19088807300e4844406980d24222075c0eb211103de34c80f6805700ac844406d80da4222001c0032111015e02b90888107020c844412b8d3204aa118c3e3211108be182908882030404844422d8ec64222115cfc1211108a68929088844b16bc844422389a24222110c9232111087e2099088843b224c8444219a832422210ad41b2111084e1f7908882271a64089420d9f02422205dc6990175082e35b908884131ad484442078d224222102c68f211107f6336908883f719ac84441f18cce42220f5c6990679075619790888323142c84441498a12422204bc6c52111014e3639088807704240ea803b03224464a0193fd1472265c4ef805313c100ee0ea81110076011c0bf81b7084e1e549b68f3f053e3f040a480f1036606c40d69325241207e44758d37147205ac76391af01d2025a023d35110ae050c1088148807707ac20c810903aa279c01d86fd11be1e2c82b89d9008e265c7fd8e8707e200ac4e941eb82123dec9f789eb13a6279c4cb89e30e120fe438d866305fe15744f641d583aa4fbc0af89eb211204244e9817f03aa39e44cb8e87119a39b43708f4b13bd07560af9089083200ec46f878b021219548b889dc83a306b42ed41cf830a22020e6c10328ce29ca059d0050165032e07380ca80e3100c038412d8a4604b20e3c1c7092905a63978632818b1e3c84f401f869e40040c5801e81631a1c73540ab81561cd405888b7119a05a2019cf4b02be4b7c0628032839705bc30d83f5068618a431383db1042))) (q (q (ReplayFast.packedGroup 6 0x403c6ad8223024d000e00785990006066400f4003801e04442cc803b194e441400280f303f601043228003008a04f401c802a808b00143ff854f012d000e0078041220a044400284390002000c59780b7045204ec3ff83e1027901060078111008210e40008003165e02dc0cf4041801e00140fd8111194e4414111810100561ffc09e403b801e04442cc8ca7000a435c944809f040e028407981fb064500b600781110b3236d46539105000a37940dd8d2b01e628e40fd8301233100ae002820703f632bc67480a3005a047408781a3001e001409d82190089007e0079105022201ac32e804b1b69000e1a38005080a4cc4000802b00062d149628b2f045a007a01ac00f28d100ce1a7906c804f1d0410385ad0a4e01043a081f104660c8a010c00f02223482007c0511472001401082310066009c0108a93000a003c0008035032e2aaa019d463006500d61f88086806700140078021004e2a2437e8001134e3c3478988cd13ba21bc032402794e6518c540402180422a04010946314e50086002800f004e00cc01a8073220a00840274035a20a1bf401a84b10076011c0098fbd20b601da023c005042a518c882804d00b500ee882803b0026011ca31805900b7017c5214059809a290c48c891509e60804546404793aa017c1fb899713ba13cc5c389e48077412464089dc806b00140078072806701d44b7402792de00141029411000a003c5558a93000a003c8828a4b09623db443b88d702de018c0e58a131366410412584f315810086093805e803f06b49db401580762752002c0050b06007c010801526d200ca00ac01f02be214c0028583004e008400f815f002a014455789ab141203dc74388cd1cda35dc71a4027802a007c0af80050b06101401092d910a603da010c001003f00142c18021002a2abc33d801f00a21954555802707ea4b5a013c0151556014401388d52395009e00a802114120d1c5578aab00a219ec00f8655113a009c36c92d6804f0054555800500a21954279840f154a2ca423483d7004e18f2010c02100a201b400f40218b06001200fc0050a26005651c8051003e057c00a401f8042007c520402180a2007c32a80151702057c521401f80a215b40368051002a29e40238050800b03cc010801f006a0084542803514e600d4002812714f2015402e4005806a290401a8059083229e402e858b0009016601a801300a2029453c805d00b605b402c8055140501762a88a7480b701443a888cd1d32235444e884b0caa0d34a1f8a03095601643a790a1230e131c31882270d4209bca5740358042004c9508035003f057c429801e806b1d0401a8051031e19548b888d5113a3d34137884b09ee12b4263805d00b601da02ec4f700b900d6256867d00a2195439a8a8b152e057c5218067026e30243668705088a22a47948035151a0a344ee823b134d019e52180510caa17bc03e88d5113a019c7a6407d9f7a0dec3a68445151a255c026406784de13dc25680510caa212c263805b00bb02ec64d405b895a19f432a873521062924048823e8043004c02886550e6a1d6c33d885300b612b427b92a1193601745458239046a212c44e8a490042131c7a687a5011e0a9c943405d89ee12b4028867b0caa1c1c80e88d51096227452484c71e9a0a9c10b8a3880b729cc02d8051002640744668e6d0caa0154501805d13b6135484f807d1481017683c8a410172187c882405b80a2255453a405181de016c2ae809c809711b40e4402583fe05ec74840158caa15b400a802501a5005612d8655008e07345398a8511aa1c1c0c6851d015e227420c8a7d029e02cc4ed841d0029011e32a8f2317022a5a012c0251e3e2cca012ca731eba2a1200ac9d500a22902009c10d002a44140098025121a243c5328a010e12011c52e804b086e0394530404b80260054882804714ba29940128a010e122764028806714c5011e52e8013001e298c5328205004a280400a910514da011c0008a3f02720d0c2ab819314c23dd4a078419086e48044ec404794c6009450087090026005488289a30d823c4c36489d9086e2982012c015220a004c3aa8a611ffe03ca009c01314e100560128a01002629c400a8a3f14be072c5318a65117627642e7855114c100960098a71056a297c02586f7004a150c38a8a60804b004c5388047017622f44ec8015147e0094531404b80260e145384047802629c400a8a3f001e298c03189a3008e27641ec8e77027223341c2904105ce299a023ca6d002629c40078a63002a28fc39f80631346084c2558f6d10ee235c0ea805f20820fc409c87fd14cd0056009801514e2011c57d805d009623344378a5d00cb32645894015802a011e0098a7114c6057c007401593b2004c00a8a7113461024a0440159e262972009c10d002a441402380130d82276484f88df0f1645c452f40138026011c998814100ca23347368a68808f004c20492d9002600540b09105021a1f940b68a63018a2762015c02b008d0196086804b888a012a00ac013084e0052025c10d01863fec4d14015821a004c0bf8e7920fe030c9b4803b0d1228043608f4b0e122cf4530401394da2994032804b147e004c536805514ba298c00a83cb068901962ab8a60809704e452f8a3f0026107c882810d14020d0c0258a610c3e0052025c7070e42146c0554015821a) (ReplayFast.packedGroup 6 0x36ac0108cda803712fc29981311a5e06dc2ce801b09b6137c76280d71f19006e1f881b7036a07b457c801a804f003c0008a39003300642c94023801e002c0038001022228e44b78d3b036e28e4299858d1f1a1e7c07993ed0f7e12fc26984df1f2246bc6f092bf191e341c0f68d9880370334744915e80271f847c588f28017003c00081110016004c0f4819d1a65004e007800b0222004c69981af001e04440098d5f000e35a400081b7147232f40ad801b003f0064079401b81c212fc0bb40138002051403d400b801e001c00081b7022228e40058013003607cc6838cfb02a6041c0b5801f25524a5c52a84db1a46129c692852f1a5a033c2da8de90b62342498b801c803f003c088800103e6001c6838cfb036e32cc01090e08037003c08880010016004c0908007036e00146b48cf11abe041c00f858d004632f40da80e107e2006a011cbdd012a03b490a8583017a15e4109401f801e0444000800b19e207dc6c180131abe041c0038d69036e007c90a81b326d204ec1e58a4f148a292c520817318721a1c25888190ece06f200fc00f022200040058121000e35a485180131abe06dc00f8cbc804302340838f910f661f2c92094bd02e20a941ac83c7007d007e0708ed10fae3e4495780f2802707a40f68cf08017003c0908007000206dc0888a39001607bc0f48d691b06428c06d81a1197a022c40180171da203a49ad87d50fae363417287a91f2203fc1208d708017002c0078007000202fc0fc80130002006451c4013828a164a005c00f001604ec0038001036e044451c81f51ad2357c06d8107036632f4211801300361634079401b801e28e42c9856d2222047c4be8add038202c2009c4bf09a60dc42978d868017003c0908007000206dc08883f1036a002c0fa8d691abe036c8b58d79001e04446b48001036e28e4a368359240e4a5c211400b801e048400383f1036a02fc00081b7022207e400d8d991b52036c0a98fcb0fae1f6c3d98805002636841af83ff05ae032c0058d9b002e4d6c16c88488027003c000800703f2044400283950026367400b82dd04c20c9a00dc00f07e202fc0908007000206dc08880930036374406d815322d638c41ca801305ba4d6a00dc00f020e024c1f880bf0242001c00081b702220f2c0b887cd0f961ed43eb8b6f0036372406d8fca8037003c0008111072a004c18482dd0029004e0078163000200147af8281028a0e341cc83870b26212415f87410aee009c1a54007801e00040db81110422078c0f081d703ba06b40d381ab0276004c6c18cf11a66357c65e80930796041c06c8dff1ad6005c3e687cf0f6a1ebc3d18b6f015a06fc6bc827d000d004e00781ad027606ac0d3800103ae07840f18211036e04440098ce31a9a34d465c83cb021603646ff8d6b002e1f343e787c10f5e1e8c0e39211037e351413b8d3e8027003c0d6813b035600040eb81e103c606dc0888a390296004c0108cfb23260f2c00185510135004e0008a39002600662c6896e8027003c0d6813b0356000410781b70222164c29988690f3e0d641af83630f7e3e4407984bf257e00266638cf319a1000e41f81510f9a1f044d84001801e000c00f859b00aa000c00f8579001e00b41e380030056160c0098009003e166c29085330e8215b48828111000a28e400c88fd0a7e1504024801b09e2446c000821f03e2082404080df022d0006882800100260dfc37d8023001e038c4ed810913d615d44f34023801e008c03084ad018203f2011c00f134a280c08193431509006e007812914723b1c0b581bb0126408c6ed8de11bba34ec27f810702ae05e43e687cf105a1ed43d784770246049406394630e1e0b640828f2701510066007801b0222443c004802d025e00cc700802b000600042c18013003e166c2999105000a006483c8f7c8033005c51c805308463b1c8d78fc9008600a40a8802f011a125c6b98175003236da00dc00f022200b409780331c02005c88780030002160c0098009003e166c3a08005147204cc29f854100360f7c22780df03e2087c04180d500a646bc1c8839f004602248fb85c1005e34dc58b803d1ae6395c0688ec502ea410c0188df0806700b401593da805b003c015800900061d040888005147200fc01680b5042610e401b8f7d03bd00b60079105000a23f403c8098805700d400f4009835a003c09d8127000241e4004401f801e000c00f819900f606b402a813b0bb6049a00fc00f00061d048828111000a007c4c58eed0056062c2be843900e205f415a803e8057003c08880031472160c015911b233100ae0078003022228e401681b90b06441400f8eed1316001401585812332143c04283a3263a183c21c8071007d00b60078003048a160c0889105003e3bb44c58741000a28e48cc911b0056015c03f83a302fa25bc2a280df043a11fa015c7410dce1bb429085a8803f003c0018111000a28e400f8e0100d200ac2c0852112dd00ae01c8a38803f441451c80390cb9000e0079105022200142cc8003005600b400f80dd1fda18b40f2822b006500b6007802b000604442cc8a39005a00e631691988057003c00181110b32329c882898b005a03cc01c83e1005610e201cc00f022216640018a392332003c09d80f3000604448828599131600b46f29457072234ac71b9105000a06742668d5506be)) (q (ReplayFast.packedGroup 4 0x1ed43e087c907fe4f544d88d6b1c6e0d646c8800d240e08843394009801e12fc0038003000206dc088800503220524269807b0a66004410781a7001636440ed81d90011004600781111bca134c0db8533002205146c84011801e0444005819d1e6e36d2005cd5520423e32004ce551a5643e417080111fd6005a003c06f001e001c0018001022200240d58de48013003c0db8111198a083c0d68199034e04ec65f8cb9001632f4434835906be0d8c004400b820e083c0db81db03b2335c6599193079605c43e687b507fe33441ca8ccb05860b941ac80a70029001e00780030222001c670800f0342000c0888d551b6a041c005801314aa4aa407c888b1cba396c0aa8e628027003c08881ff08b9002e00781b3034204440128a38800f06bc6704003801e00040db8111000a28e4003800b002606740d78003198a2df48d78cbf003e13342c185930a6623cc3de87d522be41f4075801c8007003c00981b102760444000800b000e28e400185330031000e0d7819d036e000c0a680e1003e12fc86a4003836e36640a8801f011a26c425f80030f7e37447c881f715f249f2009c00f0016001c00081b7022228e401180270a66163407984bf003604ec0d181b3004232e40098d3480433e343cf87bf0042134c2978028804346bc0108ec68053) (q (ReplayFast.packedGroup 1 0xc0798a390c3e25ba001c00700060004004807b097e14cc00781111cc206dc0028a39233208440d681a7033204ec6aa8db502ae323c08387a10f3a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31755 : (runProg 6 (evenMask 217) (s31755,get4 s31755 0) p31755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h44 h47 h64 h78 h91 h96 h103 h106 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z765,(R (R Z5340 u32 32) u96 96),Z765,Z765⟩,⟨(R (R Z1526 u14 14) u32 32),Z6309,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2678,(R Z7587 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6578,Z1815,Z1815⟩,(R u53 Z2817 53)⟩,⟨⟨Z384,(R (R Z4263 u32 32) u96 96),Z384,Z384⟩,⟨Z1169,(R (R (R Z5735 u103 103) u112 112) u124 124),Z1169,Z1169⟩,⟨Z2046,Z6938,Z2046,Z2046⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z4989 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1336,Z6034,Z1336,Z1336⟩,⟨Z2347,(R Z7262 u47 47),Z2347,Z2347⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5371 u103 103),Z864,Z864⟩,⟨Z1573,Z6374,Z1573,Z1573⟩,⟨(R Z2718 u124 124),(R Z7672 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z6672 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2880 u64 64)⟩,⟨⟨Z440,(R (R Z4440 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1203 u32 32),(R (R Z5770 u106 106) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z7008 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5104 u103 103),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1385 91),(R Z6098 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z915,(R (R (R Z5510 u32 32) u96 96) u103 103),Z915,Z915⟩,⟨(R u65 Z1692 65),Z6450,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2741 117),(R Z7747 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z301,Z3858,Z301,Z301⟩,⟨Z1115,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1115,Z1115⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,Z2907⟩,⟨⟨(R u91 Z531 91),(R (R Z4543 u103 103) u124 124),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1235,(R Z5825 u124 124),Z1235,Z1235⟩,⟨Z2234,(R Z7115 u47 47),Z2234,Z2234⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z711,(R (R Z5145 u103 103) u124 124),Z711,Z711⟩,⟨(R u91 Z1422 91),(R Z6166 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2600,(R Z7431 u47 47),Z2600,Z2600⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R (R Z5589 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),Z6526,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2761 53),(R (R Z7841 u47 47) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R Z5684 u124 124),Z1137,Z1137⟩,⟨Z1973,(R (R Z6882 u47 47) u64 64),Z1973,Z1973⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4924 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1302,Z5970,Z1302,Z1302⟩,⟨(R u44 Z2259 44),Z7189,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z740,(R (R Z5239 u32 32) u96 96),Z740,Z740⟩,⟨Z1476,Z6238,Z1476,Z1476⟩,⟨Z2649,(R Z7478 u64 64),Z2649,Z2649⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z781 u14 14) u32 32),(R (R Z5344 u32 32) u96 96),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u78 Z1534 78),Z6322,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2690,(R Z7617 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z175,Z3778,Z175,Z175⟩,⟨Z1023,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z6618 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u1 Z396 1),Z4295,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1176,(R (R Z5751 u103 103) u124 124),Z1176,Z1176⟩,⟨Z2068,(R Z6958 u64 64),Z2068,Z2068⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z5014 u106 106) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1340,Z6050,Z1340,Z1340⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z7275 u47 47),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z5376 u106 106),Z887,Z887⟩,⟨(R u91 Z1592 91),(R Z6398 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2725 53),(R Z7687 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨Z1087,(R (R Z5628 u32 32) u96 96),Z1087,Z1087⟩,⟨(R Z1865 u108 108),(R Z6710 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2893⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5779 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z7034 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z5118 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1389 91),Z6114,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3674,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R (R Z5516 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1703 65),Z6466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2747 117),(R Z7758 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z306,Z3866,Z306,Z306⟩,⟨Z1121,(R (R Z5646 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z1949 u46 46),(R Z6815 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2911⟩,⟨⟨Z546,(R Z4595 u112 112),Z546,Z546⟩,⟨(R u121 Z1268 121),(R Z5843 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u108 108),(R Z7136 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z719,(R Z5162 u124 124),Z719,Z719⟩,⟨Z1449,Z6182,Z1449,Z1449⟩,⟨Z2607,(R Z7443 u64 64),Z2607,Z2607⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R (R Z5593 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),Z6538,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u4 Z352 4),(R Z3935 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1153,Z5694,Z1153,Z1153⟩,⟨(R Z1998 u47 47),Z6904,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z4966 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1316,Z5986,Z1316,Z1316⟩,⟨(R u44 Z2267 44),(R Z7201 u64 64),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3246⟩,⟨⟨Z744,(R (R Z5245 u32 32) u96 96),Z744,Z744⟩,⟨Z1496,Z6254,Z1496,Z1496⟩,⟨Z2661,Z7510,Z2661,Z2661⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z786 78),(R (R Z5348 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1544,(R Z6346 u64 64),Z1544,Z1544⟩,⟨Z2698,Z7641,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z182 1),Z3784,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R Z6642 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4424 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1180,(R Z5755 u106 106),Z1180,Z1180⟩,⟨(R Z2079 u103 103),(R Z6970 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2977 121)⟩,⟨⟨Z641,(R Z5026 u124 124),Z641,Z641⟩,⟨(R u91 Z1373 91),Z6061,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2446,(R (R Z7291 u47 47) u64 64),Z2446,Z2446⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z897,(R Z5402 u112 112),Z897,Z897⟩,⟨(R u91 Z1596 91),Z6410,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2729 53),(R Z7704 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨Z1093,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R Z6728 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2898⟩,⟨⟨Z493,(R (R (R Z4457 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨Z1221,(R (R Z5786 u106 106) u124 124),Z1221,Z1221⟩,⟨(R Z2161 u46 46),(R Z7050 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5122 u32 32) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u91 Z1393 91),Z6129,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2560,Z7386,Z2560,Z2560⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3682,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u91 Z952 91),(R (R Z5532 u103 103) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1729,(R Z6490 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2752 117),(R Z7786 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3875,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1125,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1125,Z1125⟩,⟨Z1957,(R Z6838 u64 64),Z1957,Z1957⟩,(R u57 Z2918 57)⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z4663 u112 112) u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5854 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u44 Z2243 44),Z7161,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z732,(R Z5190 u124 124),Z732,Z732⟩,⟨Z1459,Z6202,Z1459,Z1459⟩,⟨Z2613,(R Z7460 u64 64),Z2613,Z2613⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R (R Z5597 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R Z6557 u47 47),Z1787,Z1787⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z366 68),Z4143,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1158,(R Z5702 u124 124),Z1158,Z1158⟩,⟨Z2030,(R Z6916 u64 64),Z2030,Z2030⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z620 u14 14),(R (R Z4979 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1326,Z5998,Z1326,Z1326⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7226 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3260⟩,⟨⟨Z748,(R Z5263 u103 103),Z748,Z748⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨Z2667,(R Z7545 u64 64),Z2667,Z2667⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z5362,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z6361,Z1553,Z1553⟩,⟨(R Z2714 u124 124),(R Z7657 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3791,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z6666,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2859⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R Z5760 u106 106),Z1186,Z1186⟩,⟨Z2083,(R Z6991 u64 64),Z2083,Z2083⟩,Z2999⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5075 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1377 91),Z6074,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7306 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3641,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z908,Z5408,Z908,Z908⟩,⟨(R Z1603 u96 96),Z6426,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2736 53),(R Z7732 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3839,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1105,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z6747 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2903⟩,⟨⟨(R Z518 u27 27),Z4491,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1231,(R Z5808 u124 124),Z1231,Z1231⟩,⟨Z2226,(R Z7079 u47 47),Z2226,Z2226⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z706,Z5129,Z706,Z706⟩,⟨(R (R Z1415 u27 27) u32 32),Z6142,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2582,Z7412,Z2582,Z2582⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u91 Z961 91),(R Z5550 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1738,Z6494,Z1738,Z1738⟩,⟨(R u53 Z2757 53),(R Z7807 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R Z5663 u106 106),Z1129,Z1129⟩,⟨(R u110 Z1964 110),(R Z6860 u47 47),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u4 Z563 4),Z4695,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1288,Z5954,Z1288,Z1288⟩,⟨(R u44 Z2249 44),Z7179,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3206⟩,⟨⟨Z736,(R (R Z5235 u32 32) u96 96),Z736,Z736⟩,⟨Z1471,(R Z6224 u47 47),Z1471,Z1471⟩,⟨Z2639,(R Z7467 u64 64),Z2639,Z2639⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1799,(R Z6566 u64 64),Z1799,Z1799⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z373 68),(R Z4179 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1163,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1163,Z1163⟩,⟨Z2035,(R Z6929 u47 47),Z2035,Z2035⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z624 u14 14),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨(R u110 Z2323 110),(R Z7247 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z752,(R Z5300 u124 124),Z752,Z752⟩,⟨Z1518,Z6294,Z1518,Z1518⟩,⟨Z2671,Z7567,Z2671,Z2671⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z767,(R (R (R Z5341 u32 32) u96 96) u103 103),Z767,Z767⟩,⟨Z1531,Z6310,Z1531,Z1531⟩,⟨Z2680,(R Z7594 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1816 u103 103),Z6594,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2818 53)⟩,⟨⟨Z387,(R (R Z4264 u32 32) u96 96),Z387,Z387⟩,⟨Z1172,(R (R Z5740 u103 103) u124 124),Z1172,Z1172⟩,⟨Z2052,Z6940,Z2052,Z2052⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z4990 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1337,Z6038,Z1337,Z1337⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z7264 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R Z5372 u103 103),Z879,Z879⟩,⟨(R (R Z1576 u27 27) u32 32),Z6378,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u53 Z2721 53),(R Z7675 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3806,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R Z6702 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1205,(R Z5774 u106 106),Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z7015 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5115 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1386 91),(R Z6100 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7359 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z916,(R (R (R Z5511 u32 32) u96 96) u106 106),Z916,Z916⟩,⟨(R u65 Z1694 65),Z6453,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2742 117),(R Z7753 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨Z1116,(R (R Z5642 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1943,(R Z6790 u47 47),Z1943,Z1943⟩,Z2908⟩,⟨⟨(R u91 Z535 91),(R Z4553 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u57 Z1242 57),Z5837,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z7117 u64 64),Z2235,Z2235⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z713,(R Z5148 u106 106),Z713,Z713⟩,⟨(R u91 Z1423 91),Z6170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2601,(R Z7433 u64 64),Z2601,Z2601⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R Z5590 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,(R Z6530 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2762 53),(R (R Z7852 u47 47) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1143,(R Z5688 u112 112),Z1143,Z1143⟩,⟨Z1984,(R Z6900 u64 64),Z1984,Z1984⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z580 68),(R Z4927 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1305,Z5974,Z1305,Z1305⟩,⟨(R u44 Z2261 44),Z7193,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z741,(R (R (R Z5240 u32 32) u96 96) u112 112),Z741,Z741⟩,⟨Z1485,Z6242,Z1485,Z1485⟩,⟨Z2658,(R Z7486 u47 47),Z2658,Z2658⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z783 u32 32),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,Z6326,Z1535,Z1535⟩,⟨Z2691,(R Z7620 u47 47),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),Z6622,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u1 Z398 1),(R Z4303 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5752 u103 103),Z1177,Z1177⟩,⟨Z2072,Z6961,Z2072,Z2072⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z635 78),(R (R Z5018 u106 106) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1368 91),Z6053,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2439,(R Z7280 u47 47),Z2439,Z2439⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z888,(R (R Z5379 u106 106) u124 124),Z888,Z888⟩,⟨Z1593,Z6402,Z1593,Z1593⟩,⟨(R u53 Z2726 53),(R Z7694 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨Z1088,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,Z2894⟩,⟨⟨(R u78 Z472 78),(R (R Z4448 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1209,(R (R Z5780 u106 106) u124 124),Z1209,Z1209⟩,⟨(R Z2131 u106 106),(R (R Z7035 u47 47) u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5119 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1390 91),Z6118,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7376 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z941 u27 27),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1706,Z6470,Z1706,Z1706⟩,⟨(R u117 Z2748 117),(R (R Z7767 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,Z3868,Z321,Z321⟩,⟨Z1122,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1122,Z1122⟩,⟨Z1951,(R Z6817 u64 64),Z1951,Z1951⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z548 4),(R Z4651 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),(R (R Z5844 u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u108 108),(R Z7142 u47 47),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z722,Z5163,Z722,Z722⟩,⟨Z1450,Z6186,Z1450,Z1450⟩,⟨Z2608,(R Z7450 u47 47),Z2608,Z2608⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R (R Z5594 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z6541,Z1765,Z1765⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z353 4),Z3939,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1155,(R Z5695 u124 124),Z1155,Z1155⟩,⟨(R Z1999 u47 47),Z6908,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z595 u108 108),Z4967,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1317,Z5989,Z1317,Z1317⟩,⟨(R u44 Z2268 44),(R Z7212 u47 47),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3247⟩,⟨⟨Z745,(R (R Z5246 u32 32) u96 96),Z745,Z745⟩,⟨Z1497,Z6258,Z1497,Z1497⟩,⟨Z2662,(R Z7511 u64 64),Z2662,Z2662⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5349 u32 32) u96 96) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u78 Z1545 78),Z6350,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2699,(R Z7642 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z186 1),Z3786,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z6646,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1181,(R Z5756 u106 106),Z1181,Z1181⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6979 u47 47),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u121 Z2979 121)⟩,⟨⟨Z651,(R Z5033 u124 124),Z651,Z651⟩,⟨(R u91 Z1374 91),Z6062,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7298,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,Z5403,Z899,Z899⟩,⟨(R u91 Z1597 91),Z6414,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2731 53),(R Z7720 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3833,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1098,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R Z6730 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2899⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1224,(R (R Z5787 u106 106) u124 124),Z1224,Z1224⟩,⟨Z2189,(R Z7052 u64 64),Z2189,Z2189⟩,(R Z3074 u64 64)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨Z2573,(R Z7387 u64 64),Z2573,Z2573⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z954 91),(R Z5542 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1734,(R Z6491 u64 64),Z1734,Z1734⟩,⟨(R u53 Z2754 53),(R Z7794 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3876,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1126,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1126,Z1126⟩,⟨(R u110 Z1961 110),(R Z6845 u47 47),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z557 4),Z4674,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5857 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2245 44),(R Z7162 u64 64),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u110 Z3196 110)⟩,⟨⟨Z733,(R (R Z5195 u32 32) u96 96),Z733,Z733⟩,⟨Z1461,Z6206,Z1461,Z1461⟩,⟨Z2623,Z7462,Z2623,Z2623⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,(R Z6558 u47 47),Z1788,Z1788⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z367 68),Z4167,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1160,Z5707,Z1160,Z1160⟩,⟨Z2031,Z6917,Z2031,Z2031⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4980 u32 32) u96 96) u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1327,Z6002,Z1327,Z1327⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7235 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3261⟩,⟨⟨Z749,(R (R Z5265 u103 103) u124 124),Z749,Z749⟩,⟨Z1505,(R Z6282 u47 47),Z1505,Z1505⟩,⟨Z2668,(R Z7556 u64 64),Z2668,Z2668⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z5367 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,Z6362,Z1567,Z1567⟩,⟨Z2715,(R Z7659 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z208 65),Z3799,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z6669 u64 64),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,Z2865⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,(R (R Z5761 u106 106) u112 112),Z1189,Z1189⟩,⟨(R u57 Z2086 57),(R Z6998 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z683 78),Z5076,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1379 91),Z6078,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z7319 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,(R Z5409 u124 124),Z911,Z911⟩,⟨Z1659,(R Z6438 u47 47),Z1659,Z1659⟩,⟨(R u117 Z2737 117),(R Z7740 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3840,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1108,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R Z6761 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2904⟩,⟨⟨(R u91 Z525 91),Z4499,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1232 u96 96),(R Z5814 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2228,(R Z7081 u64 64),Z2228,Z2228⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z707,(R Z5135 u124 124),Z707,Z707⟩,⟨(R Z1418 u27 27),Z6146,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2585,(R Z7420 u47 47),Z2585,Z2585⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3696,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z966,(R Z5556 u124 124),Z966,Z966⟩,⟨Z1741,Z6502,Z1741,Z1741⟩,⟨(R u53 Z2758 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1132,(R (R Z5665 u106 106) u112 112),Z1132,Z1132⟩,⟨(R u110 Z1965 110),(R Z6862 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z4719,(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1294,Z5958,Z1294,Z1294⟩,⟨(R u44 Z2253 44),Z7180,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3211⟩,⟨⟨Z737,(R (R (R Z5236 u32 32) u96 96) u103 103),Z737,Z737⟩,⟨Z1472,Z6226,Z1472,Z1472⟩,⟨Z2645,Z7468,Z2645,Z2645⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z6567 u64 64),Z1805,Z1805⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z377 68),Z4183,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1164,(R (R Z5718 u103 103) u112 112),Z1164,Z1164⟩,⟨Z2038,(R Z6931 u64 64),Z2038,Z2038⟩,Z2946⟩,⟨⟨(R u78 Z626 78),(R (R Z4985 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1331,(R Z6026 u64 64),Z1331,Z1331⟩,⟨(R u110 Z2325 110),Z7248,(R u110 Z2325 110),(R u110 Z2325 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z753,(R Z5311 u124 124),Z753,Z753⟩,⟨(R (R Z1521 u14 14) u32 32),Z6298,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2672,Z7576,Z2672,Z2672⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),Z6314,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2681,(R Z7596 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1817 u103 103),Z6602,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1174,(R (R Z5744 u103 103) u124 124),Z1174,Z1174⟩,⟨Z2053,(R Z6943 u47 47),Z2053,Z2053⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z632 78),(R (R Z5005 u103 103) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1338,Z6042,Z1338,Z1338⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7269 u47 47),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5373 u106 106),Z882,Z882⟩,⟨(R u91 Z1590 91),(R Z6390 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2722 53),(R Z7677 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3808,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R (R Z5626 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R (R Z6706 u47 47) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1206 u32 32),(R Z5775 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2125 121),(R Z7021 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1387 91),Z6106,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R Z5513 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1698 65),Z6454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),(R Z7756 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z303,Z3860,Z303,Z303⟩,⟨Z1118,(R (R Z5643 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1945 u46 46),(R Z6792 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2909⟩,⟨⟨(R u91 Z538 91),(R (R Z4563 u106 106) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u57 Z1254 57),(R Z5838 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2236 u108 108),(R Z7127 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3158⟩,⟨⟨Z716,(R (R Z5154 u106 106) u124 124),Z716,Z716⟩,⟨(R (R Z1446 u96 96) u124 124),Z6174,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2602,(R Z7441 u47 47),Z2602,Z2602⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),Z6533,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R (R Z5690 u112 112) u124 124),Z1146,Z1146⟩,⟨Z1990,Z6901,Z1990,Z1990⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z583 68),Z4938,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨(R u44 Z2264 44),Z7194,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3243⟩,⟨⟨Z742,(R (R Z5241 u32 32) u96 96),Z742,Z742⟩,⟨Z1487,Z6246,Z1487,Z1487⟩,⟨Z2659,(R (R Z7487 u47 47) u64 64),Z2659,Z2659⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z5346 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1536 78),(R Z6338 u47 47),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2692,(R (R Z7631 u47 47) u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z180 1),Z3782,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z6626 u64 64),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4421 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1178,(R Z5753 u106 106),Z1178,Z1178⟩,⟨(R (R Z2077 u103 103) u112 112),Z6964,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z637,Z5021,Z637,Z637⟩,⟨(R u91 Z1370 91),Z6054,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2440,(R Z7282 u64 64),Z2440,Z2440⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z892,(R Z5381 u106 106),Z892,Z892⟩,⟨Z1594,Z6406,Z1594,Z1594⟩,⟨(R u53 Z2727 53),(R Z7696 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3828,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1090,(R (R Z5630 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z6721,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2895⟩,⟨⟨(R u78 Z478 78),(R (R Z4452 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1211,(R Z5782 u106 106),Z1211,Z1211⟩,⟨Z2145,(R Z7036 u64 64),Z2145,Z2145⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1391 91),Z6122,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7382 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3677,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z942 u27 27),(R (R Z5519 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1712,Z6486,Z1712,Z1712⟩,⟨(R u117 Z2750 117),(R Z7768 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨Z1123,(R (R Z5648 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u110 Z1952 110),(R Z6828 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z551 4),(R Z4655 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R Z5845 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u108 108),(R Z7144 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z729 u47 47),Z5183,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1453,Z6193,Z1453,Z1453⟩,⟨Z2609,(R Z7452 u64 64),Z2609,Z2609⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,Z6545,Z1773,Z1773⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z361 68),(R Z3963 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1156,Z5698,Z1156,Z1156⟩,⟨(R Z2001 u47 47),Z6909,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2937 121)⟩,⟨⟨Z599,(R Z4969 u106 106),Z599,Z599⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨Z2295,(R Z7214 u64 64),Z2295,Z2295⟩,Z3258⟩,⟨⟨Z746,(R (R Z5258 u103 103) u106 106),Z746,Z746⟩,⟨Z1498,Z6262,Z1498,Z1498⟩,⟨Z2665,Z7520,Z2665,Z2665⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z5350 u32 32) u96 96),Z811,Z811⟩,⟨(R u78 Z1546 78),Z6354,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2704,(R Z7649 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z6650 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5758 u106 106) u124 124),Z1182,Z1182⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6981 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z679 78),(R Z5044 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1375 91),Z6066,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2449 u103 103) u112 112),Z7299,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z901,Z5404,Z901,Z901⟩,⟨(R u91 Z1598 91),Z6418,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2732 53),(R Z7722 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3835,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1101,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z6740,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2901⟩,⟨⟨Z515,(R (R (R Z4459 u32 32) u96 96) u124 124),Z515,Z515⟩,⟨(R Z1229 u96 96),(R Z5793 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u44 Z2198 44),(R Z7067 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z699 78),(R (R Z5125 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1409,Z6134,Z1409,Z1409⟩,⟨Z2576,(R (R Z7396 u47 47) u64 64),Z2576,Z2576⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z956,(R (R Z5544 u106 106) u112 112),Z956,Z956⟩,⟨Z1735,(R Z6492 u64 64),Z1735,Z1735⟩,⟨(R u53 Z2755 53),(R (R Z7795 u47 47) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z333 u103 103),Z3877,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1127,(R (R Z5652 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1962,(R Z6847 u64 64),Z1962,Z1962⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z560 4),Z4679,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1279 121),Z5871,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2247 44),(R (R Z7171 u47 47) u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u110 Z3200 110)⟩,⟨⟨Z734,(R (R Z5222 u32 32) u96 96),Z734,Z734⟩,⟨Z1469,Z6210,Z1469,Z1469⟩,⟨Z2634,(R Z7465 u47 47),Z2634,Z2634⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z6561,Z1789,Z1789⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z371 68),Z4171,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1161,(R (R Z5708 u103 103) u106 106),Z1161,Z1161⟩,⟨Z2032,Z6923,Z2032,Z2032⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1328,Z6006,Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z7237 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3263⟩,⟨⟨Z750,(R Z5268 u106 106),Z750,Z750⟩,⟨Z1507,Z6286,Z1507,Z1507⟩,⟨Z2669,(R (R Z7565 u47 47) u64 64),Z2669,Z2669⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5368 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z6366,Z1568,Z1568⟩,⟨(R Z2716 u124 124),(R Z7664 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3800,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z6670 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2871⟩,⟨⟨(R u65 Z431 65),(R (R Z4436 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1192,(R (R Z5768 u106 106) u112 112),Z1192,Z1192⟩,⟨(R u57 Z2089 57),(R Z7000 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5077 u103 103),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1381 91),(R Z6090 u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2472 44),(R Z7331 u64 64),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z913,(R Z5412 u124 124),Z913,Z913⟩,⟨(R u1 Z1663 1),Z6442,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),(R Z7745 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z277,Z3841,Z277,Z277⟩,⟨Z1113,(R (R Z5638 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1919 u103 103),(R Z6763 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2905⟩,⟨⟨Z526,(R Z4536 u103 103),Z526,Z526⟩,⟨(R Z1233 u96 96),(R Z5815 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2230,Z7087,Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z708,(R Z5139 u103 103),Z708,Z708⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6158 u47 47),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2598,Z7421,Z2598,Z2598⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,(R (R (R Z5587 u32 32) u96 96) u103 103),Z970,Z970⟩,⟨Z1744,Z6506,Z1744,Z1744⟩,⟨(R u53 Z2759 53),(R (R Z7831 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R (R Z5669 u106 106) u124 124),Z1134,Z1134⟩,⟨(R u110 Z1967 110),(R Z6871 u47 47),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u44 (R u4 Z566 4) 44),Z4731,(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1299,Z5962,Z1299,Z1299⟩,⟨(R u44 Z2254 44),(R Z7185 u47 47),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z738,(R (R (R Z5237 u32 32) u96 96) u106 106),Z738,Z738⟩,⟨Z1473,(R Z6232 u64 64),Z1473,Z1473⟩,⟨Z2646,(R Z7473 u64 64),Z2646,Z2646⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1813 u103 103),(R Z6568 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z378 68),Z4187,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1165,(R (R Z5722 u103 103) u124 124),Z1165,Z1165⟩,⟨Z2044,Z6933,Z2044,Z2044⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z627 78),(R (R Z4986 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1334,(R Z6028 u64 64),Z1334,Z1334⟩,⟨(R u110 Z2328 110),(R Z7254 u47 47),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z755,(R (R Z5327 u32 32) u96 96),Z755,Z755⟩,⟨(R (R Z1524 u14 14) u32 32),Z6302,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2675,(R Z7577 u64 64),Z2675,Z2675⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z780 u14 14),(R (R Z5343 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1533,Z6318,Z1533,Z1533⟩,⟨Z2689,(R Z7604 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1018,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1018,Z1018⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,(R u53 Z2820 53)⟩,⟨⟨(R u1 Z392 1),Z4291,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1175,(R (R Z5750 u103 103) u124 124),Z1175,Z1175⟩,⟨Z2056,(R Z6945 u64 64),Z2056,Z2056⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z633 78),(R Z5012 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1339,Z6046,Z1339,Z1339⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z7271 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R (R Z5375 u106 106) u112 112),Z885,Z885⟩,⟨(R u91 Z1591 91),Z6394,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2724 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3823,Z225,Z225⟩,⟨Z1079,(R (R Z5627 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u68 Z1863 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2892⟩,⟨⟨Z464,(R (R (R Z4443 u32 32) u96 96) u112 112),Z464,Z464⟩,⟨(R Z1207 u32 32),(R (R Z5776 u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R Z7026 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1388 91),Z6110,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3672,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z938 u27 27),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1700 65),Z6462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),Z7757,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨Z1119,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨(R Z1948 u46 46),(R Z6805 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2910⟩,⟨⟨Z541,(R (R Z4579 u106 106) u124 124),Z541,Z541⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5839 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2237 u108 108),(R Z7134 u47 47),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z717,(R Z5156 u106 106),Z717,Z717⟩,⟨Z1447,Z6178,Z1447,Z1447⟩,⟨Z2606,Z7442,Z2606,Z2606⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z5592 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1763 u106 106),Z6537,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,Z5693,Z1151,Z1151⟩,⟨Z1996,Z6902,Z1996,Z1996⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z4939 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1313,Z5982,Z1313,Z1313⟩,⟨(R u44 Z2266 44),(R Z7199 u47 47),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3244⟩,⟨⟨Z743,(R (R (R Z5244 u32 32) u96 96) u124 124),Z743,Z743⟩,⟨Z1495,Z6253,Z1495,Z1495⟩,⟨Z2660,Z7501,Z2660,Z2660⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z785 78),(R (R Z5347 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1543 78),Z6342,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2693,(R Z7640 u47 47),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z181 1),Z3783,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),Z6630,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z4423 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1179,(R (R Z5754 u106 106) u112 112),Z1179,Z1179⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6968 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z639,Z5023,Z639,Z639⟩,⟨(R u91 Z1372 91),Z6058,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2443,(R Z7290 u47 47),Z2443,Z2443⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z895,(R Z5387 u124 124),Z895,Z895⟩,⟨Z1595,Z6409,Z1595,Z1595⟩,⟨(R u53 Z2728 53),(R Z7702 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3829,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1092,(R (R Z5631 u32 32) u96 96),Z1092,Z1092⟩,⟨(R u53 Z1879 53),Z6725,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2897⟩,⟨⟨(R Z490 u106 106),(R (R Z4455 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1212,(R (R Z5783 u106 106) u124 124),Z1212,Z1212⟩,⟨(R u44 Z2151 44),Z7038,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5121 u32 32) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u91 Z1392 91),Z6126,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7385 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3680,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z943 u27 27),(R (R Z5520 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1726,(R Z6489 u64 64),Z1726,Z1726⟩,⟨(R u117 Z2751 117),(R Z7784 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u103 103),Z3874,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1124,(R (R Z5649 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u110 Z1955 110),(R Z6836 u47 47),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z554 4),(R Z4659 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5851 u112 112) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2241,(R Z7160 u47 47),Z2241,Z2241⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z731 u47 47),(R Z5184 u124 124),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1455,Z6194,Z1455,Z1455⟩,⟨Z2611,(R Z7458 u47 47),Z2611,Z2611⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R (R Z5596 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z6546,Z1782,Z1782⟩,(R u117 Z2784 117)⟩,⟨⟨(R u68 Z365 68),Z4127,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1157,(R Z5699 u124 124),Z1157,Z1157⟩,⟨(R Z2003 u47 47),(R Z6914 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2938 121)⟩,⟨⟨Z615,Z4973,Z615,Z615⟩,⟨Z1325,Z5994,Z1325,Z1325⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7224 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3259⟩,⟨⟨Z747,(R Z5262 u103 103),Z747,Z747⟩,⟨Z1499,Z6266,Z1499,Z1499⟩,⟨Z2666,(R Z7530 u64 64),Z2666,Z2666⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z5351 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),Z6358,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2713 u124 124),(R Z7651 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z6662 u47 47),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,(R Z5759 u106 106),Z1183,Z1183⟩,⟨(R Z2082 u112 112),(R Z6989 u47 47),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u78 Z680 78),(R (R Z5060 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1376 91),Z6070,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2450 u112 112),(R Z7304 u47 47),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z903,(R Z5405 u124 124),Z903,Z903⟩,⟨Z1599,Z6422,Z1599,Z1599⟩,⟨(R u53 Z2735 53),(R (R Z7731 u47 47) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3837,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z6745 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2902⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1230 u96 96),(R Z5804 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2215 u47 47),Z7071,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z705,(R (R Z5126 u32 32) u96 96),Z705,Z705⟩,⟨Z1410,Z6138,Z1410,Z1410⟩,⟨Z2581,(R Z7410 u64 64),Z2581,Z2581⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z958 91),(R (R Z5548 u106 106) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1736,Z6493,Z1736,Z1736⟩,⟨(R u53 Z2756 53),(R Z7802 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨Z1128,(R (R Z5660 u103 103) u124 124),Z1128,Z1128⟩,⟨Z1963,(R Z6855 u64 64),Z1963,Z1963⟩,(R u57 Z2922 57)⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R Z4683 u124 124),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u121 Z1280 121),Z5914,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2248 44),Z7173,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u110 Z3203 110)⟩,⟨⟨Z735,(R Z5232 u124 124),Z735,Z735⟩,⟨Z1470,(R Z6222 u47 47),Z1470,Z1470⟩,⟨Z2635,Z7466,Z2635,Z2635⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,Z6562,Z1790,Z1790⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z372 68),Z4175,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1162,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1162,Z1162⟩,⟨Z2033,Z6924,Z2033,Z2033⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z623 u14 14),(R (R Z4983 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1329,(R Z6018 u47 47),Z1329,Z1329⟩,⟨(R u110 Z2322 110),(R Z7245 u47 47),(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3292⟩,⟨⟨Z751,(R (R Z5270 u106 106) u112 112),Z751,Z751⟩,⟨Z1509,(R Z6290 u64 64),Z1509,Z1509⟩,⟨Z2670,(R Z7566 u64 64),Z2670,Z2670⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5370 u103 103) u124 124),Z859,Z859⟩,⟨Z1569,Z6370,Z1569,Z1569⟩,⟨(R Z2717 u124 124),(R Z7666 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R Z6671 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878⟩,⟨⟨Z436,(R (R Z4439 u32 32) u96 96),Z436,Z436⟩,⟨Z1198,(R (R Z5769 u106 106) u112 112),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z7006 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z686 78),(R (R Z5102 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1384 91),Z6094,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7342 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z914,(R (R Z5509 u32 32) u96 96),Z914,Z914⟩,⟨(R u65 Z1689 65),(R Z6446 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z7746,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,Z3854,Z281,Z281⟩,⟨Z1114,(R (R Z5639 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1924,(R Z6778 u64 64),Z1924,Z1924⟩,Z2906⟩,⟨⟨(R u91 Z529 91),(R Z4539 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1234 u96 96),(R Z5818 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,(R Z7106 u64 64),Z2233,Z2233⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z710,(R Z5140 u103 103),Z710,Z710⟩,⟨(R Z1420 u32 32),Z6162,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2599,(R Z7422 u64 64),Z2599,Z2599⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1750,Z6510,Z1750,Z1750⟩,⟨(R u53 Z2760 53),(R Z7840 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,(R Z5677 u124 124),Z1135,Z1135⟩,⟨(R u110 Z1968 110),(R Z6873 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4908 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1300,Z5966,Z1300,Z1300⟩,⟨(R u44 Z2255 44),(R Z7187 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z739,(R (R Z5238 u32 32) u96 96),Z739,Z739⟩,⟨Z1474,Z6234,Z1474,Z1474⟩,⟨Z2648,Z7477,Z2648,Z2648⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3761,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1814 u103 103),Z6570,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z379 68),(R (R Z4261 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1167,(R (R Z5733 u103 103) u112 112),Z1167,Z1167⟩,⟨Z2045,Z6937,Z2045,Z2045⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1335,Z6030,Z1335,Z1335⟩,⟨(R u110 Z2330 110),(R Z7256 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z758,(R Z5329 u103 103),Z758,Z758⟩,⟨(R Z1525 u14 14),Z6306,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2677,Z7586,Z2677,Z2677⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31755 ok31755)
