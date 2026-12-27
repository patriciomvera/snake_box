import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27390 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1135026961187029020) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 138001460740158) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 747685504442744864) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646745) (lf 3473789) (lf 1646745) (lf 1646745)) (node (lf 103915728511147) (lf 138550008840236) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839151171) (lf 828739303558807564) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 8560136018197622521894) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1089588) (lf 1204243) (lf 1204243)) (node (lf 1080961228892078224) (lf 1080981565829988406) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885001) (lf 855762000834707470) (lf 16711885001) (lf 16711885001)) (node (lf 68727329235005) (lf 8560280145480326545468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4093911069) (lf 1135026961791287386) (lf 4093911069) (lf 4093911069)) (node (lf 138551150198956) (lf 8855365009061525962828) (lf 138551150198956) (lf 138551150198956)) (node (lf 1099008066820014244) (lf 81370169344020) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293461))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 10846928735012546469894) (lf 1144001175226859550) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 6936642381429482881036) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7010609512704666730528) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 9060122652) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 112161863598126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16443449541) (lf 8560280119092047478796) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 8560136023695180660784) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836931263069331460) (lf 125353251864630) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93091568025198314593337380) (lf 8043708259921224646714) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718491165) (lf 6936651393026784149524) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093884496544902529086) (lf 140750776565830) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51131384569877) (lf 963857187447488540) (lf 51131384569877) (lf 51131384569877)) (node (lf 105015844126878) (lf 9150566962934502342742) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282160193960214593576) (lf 720658409120333846) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 9150503881753393463326) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097464516) (lf 7305586270103599759372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992464) (lf 990879885126402080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723245044590043142) (lf 10604290078) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 963872580610506804) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775721031) (lf 6789077437138304417806) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466033208) (lf 7969840217733447778360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797335) (lf 16107233392) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 131955086458956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 720657310548230164) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249050873) (lf 1044956066809102428) (lf 17249050873) (lf 17249050873))) (node (node (lf 6375596047) (lf 12482723868) (lf 6375596047) (lf 6375596047)) (node (lf 13758931139) (lf 846758100450377748) (lf 13758931139) (lf 13758931139)) (node (lf 9150666052578913616040) (lf 792716004097916950) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244337))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 9371927861033094037534) (lf 12550774955) (lf 12550774955)) (node (lf 113813011087502) (lf 720652912501719052) (lf 113813011087502) (lf 113813011087502)) (node (lf 958547) (lf 1153022670682914852) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 1026915281966759980) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688721) (lf 1117012562409111604) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 1153042463234687032) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458905) (lf 1117004866700378188) (lf 12416458905) (lf 12416458905)) (node (lf 1126003273486450858) (lf 139652339056726) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140752254075040) (lf 1153022669609173012) (lf 140752254075040) (lf 140752254075040)) (lf 3326217)) (node (node (lf 10625473221738958618640) (lf 1117004865827602460) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7896134315035445444742) (lf 846777891659677752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 1153029266813255702) (lf 1958091) (lf 1958091)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144046255204073500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 5903597691702104670220) (lf 6107537483) (lf 6107537483)) (node (lf 16175177901) (lf 8117360113933724549152) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 9150503889449974857772) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 846753702068322316) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 828759093828583472) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 119855827861556) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 112162668904506) (lf 3557187603) (lf 3557187603)) (node (lf 6376104027) (lf 1153030365788028942) (lf 6376104027) (lf 6376104027)) (node (lf 14020088513050138345532) (lf 104459913527358) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241361941) (lf 1117018059967332359) (lf 6241361941) (lf 6241361941)) (node (lf 34638576148511) (lf 9298185946023162839116) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798311) (lf 972858889681436692) (lf 16577798311) (lf 16577798311)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8855274911780210950174) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7969660049559096819724) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 846764697184600096) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552835723) (lf 1105948) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994347) (lf 131953073193006) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832672917) (lf 5903624714399380570126) (lf 14832672917) (lf 14832672917)) (node (lf 8523800631) (lf 1153029268558086192) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 138547391594550) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 8412679170193105797178) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853197) (lf 675621314274443284) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953199) (lf 1153049061244076102) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214846487) (lf 1144001175226662940) (lf 2214846487) (lf 2214846487)) (node (lf 139650795946142) (lf 9372081014206750490710) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638241449) (lf 8560009908611962896406) (lf 15638241449) (lf 15638241449)) (lf 3309861))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 8043708244528061857822) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097415308) (lf 675616916227932172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419363505) (lf 8560280130087163756576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113811198713999) (lf 1080950779503951879) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 14630469684) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 8117243010447808053262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 855785090578890808) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 136351858360472) (lf 117661569302606) (lf 136351858360472) (lf 136351858360472)) (node (lf 12913148743045081579550) (lf 738671708118220820) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162371)) (node (node (lf 52231030431759) (lf 13825064988) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630279) (lf 846764697520144416) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 828744800177422358) (lf 892971) (lf 892971)) (lf 3391797))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 1071970524325265550) (lf 6789140486433576091660) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974899) (lf 8560172045895129923620) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1116987274514333740) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 13690830902) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549304248486395928) (lf 792711605111881742) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9187586568371679461560) (lf 1153025970828460092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959676957) (lf 1117005966212005966) (lf 3959676957) (lf 3959676957)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 1297054836503805968) (lf 981897974504865820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5973286983) (lf 882808887701962812) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 140747555340310) (lf 1663147) (lf 1663147)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 7527055295275178770462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698520779) (lf 639588119208902668) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 6936804522011184791584) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 918829986595897390) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1153029266142167052) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 1153022671488221232) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 136347495333895) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 137453719216338) (lf 972855591146553358) (lf 137453719216338) (lf 137453719216338)) (node (lf 141304224522429) (lf 972885277557784644) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888187405) (lf 1135039056419192944) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307647519) (lf 9298122896727891165262) (lf 34638307647519) (lf 34638307647519)) (node (lf 135255904026822) (lf 1044916484390502420) (lf 135255904026822) (lf 135255904026822)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 119857371365406) (lf 7046766631) (lf 7046766631)) (node (lf 100344827885064449117683724) (lf 1153002877862707212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958095) (lf 7305793446681575456800) (lf 1958095) (lf 1958095))) (node (node (lf 7527046280383705464964) (lf 119855693643804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 9298086850338686091310) (lf 34637904994319) (lf 34637904994319)) (node (lf 990910679371776148) (lf 7231790287708884205582) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712130775) (lf 140749300170800) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 1080966172666970119) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 9298140900131284402234) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 6125039689778361270292) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 1044956066809086032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022421519) (lf 11677319196) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624713411) (lf 9372081016405773746266) (lf 13624713411) (lf 13624713411)) (node (lf 16712016041) (lf 738672807629848598) (lf 16712016041) (lf 16712016041)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 8043744273325080887326) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784527) (lf 6493974566855176880140) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419314353) (lf 6789194542823244169252) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113811198828687) (lf 94566925893676) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 16912449588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 6789122473134578204686) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 972878680488017976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 136353267253326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832836769) (lf 8117360107336654782484) (lf 14832836769) (lf 14832836769)) (lf 3416479)) (node (node (lf 105014031999119) (lf 16107044892) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664488512367419398) (lf 846766896543399972) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 811051) (lf 7010609507207108591638) (lf 811051) (lf 811051)) (lf 3408183))) (node (node (node (lf 1187973) (lf 3473785) (lf 1187973) (lf 1187973)) (node (lf 33538124898341) (lf 11543167020) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 8560027917512914272268) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 6789194543922755797030) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 15301640246) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 7010591488410552565774) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 1153030368875036732) (lf 1040507) (lf 1040507))) (node (node (lf 6107389983) (lf 1080981567239487574) (lf 6107389983) (lf 6107389983)) (node (lf 68723570860061) (lf 138553766936676) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076771388835266596) (lf 8117423157731438084116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211535)) (node (node (lf 2617548835) (lf 1144027563506122780) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 990895278759051324) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 1153042460952985622) (lf 8389533805) (lf 8389533805)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 10603642910) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 6051198665889813790732) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 8117396142730743578656) (lf 1957999) (lf 1957999))) (node (node (lf 909820592747806859) (lf 94566925828124) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884109) (lf 963865983540707374) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832787653) (lf 8117540246923703418892) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 846773492338098224) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 112159112134710) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 139650460008506) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 140747018584078) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8560262135479863541828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521677) (lf 86865042718748) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911243935) (lf 9371927887421373104206) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 6789122477532624715798) (lf 1908841) (lf 1908841)) (lf 3490077))) (node (node (node (lf 565253) (lf 3342687) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 138549069316126) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 6493929530858903093260) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 8560172043696106668064) (lf 16040714415) (lf 16040714415))) (node (node (lf 43432789811215) (lf 136348368306204) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 442420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269854576788) (lf 8559955861018387841038) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2039929) (lf 1153042462697816112) (lf 2039929) (lf 2039929))) (node (node (lf 963857191877664902) (lf 14630821978) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 66524279136309) (lf 113263388508236) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909938719) (lf 7010483405318030360596) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249067261) (lf 140753058463824) (lf 17249067261) (lf 17249067261))) (node (node (lf 2080563215) (lf 117653515976732) (lf 2080563215) (lf 2080563215)) (node (lf 11953832472922519257092) (lf 846753702403866636) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 6936723451720333836310) (lf 136904835899593) (lf 136904835899593)) (lf 3440941))) (node (node (node (lf 598023) (lf 3457393) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 9371909846634584522782) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 7231844329804901122060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804336) (lf 8560081973902582349860) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7600842271574581174406) (lf 918828887084204039) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 1080981565829988404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972895731106496662) (lf 720654012013346830) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641107641) (lf 140749837041720) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (node (lf 14765719712) (lf 828743700665794580) (lf 14765719712) (lf 14765719712)) (lf 3211529)) (node (node (lf 104464343359630) (lf 927853678659469340) (lf 104464343359630) (lf 104464343359630)) (node (lf 118211393151171) (lf 846773493613166640) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 8117423158830949711894) (lf 2056429) (lf 2056429)) (lf 3309881))) (node (node (node (lf 1253521) (lf 3375485) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 119858310889516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226540187664) (lf 792710506539778060) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023635) (lf 7010591501604692099110) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1080959577006932014) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328744) (lf 17046683702) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2040025) (lf 1153022669206519822) (lf 2040025) (lf 2040025)) (node (lf 2089211) (lf 8117540273311982485564) (lf 2089211) (lf 2089211))) (node (node (lf 10404369013426501156882) (lf 1026940570734198874) (lf 10404369013426501156882) (lf 10404369013426501156882)) (node (lf 68723570745373) (lf 139654083887216) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108474179749) (lf 8560172037099036901396) (lf 128108474179749) (lf 128108474179749)) (lf 3178773)) (node (node (lf 11476983971) (lf 1135024762163740700) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 140750105632828) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 6936714450018637217824) (lf 7315693645) (lf 7315693645)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 55528894341157) (lf 1144034160575987740) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 138003474006108) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 6789194540624220913696) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646761) (lf 3506557) (lf 1646761) (lf 1646761)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761491) (lf 1153022669072302092) (lf 1761491) (lf 1761491)) (node (lf 1126035163149123762) (lf 1153025969352065062) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1543675923) (lf 1105972) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1117010363385823286) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1153025967741452302) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347548) (lf 1153042463503122492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6241394717) (lf 1080989263820882020) (lf 6241394717) (lf 6241394717)) (node (lf 16912982188) (lf 8043744298613848326220) (lf 16912982188) (lf 16912982188)) (node (lf 16577847529) (lf 1044916484390387732) (lf 16577847529) (lf 16577847529)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11745435815) (lf 102265185058846) (lf 11745435815) (lf 11745435815)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 846764696245076000) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 3624108039) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564237461) (lf 1153042460281896972) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 1153024870511509552) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572884127876) (lf 131950321729590) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 9150512904345811009594) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567303803656044572) (lf 675621313334919188) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 14093884496544902398014) (lf 972886377472131142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51131384569869) (lf 981871586225405980) (lf 51131384569869) (lf 51131384569869)) (node (lf 139650796044462) (lf 9298140915524447191126) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282196222757233557544) (lf 7969714098252183502870) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3326241))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 9298077834343338311710) (lf 12416524455) (lf 12416524455)) (node (lf 990904631520952460) (lf 675616915288408076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510992432) (lf 87967239110688) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113809185431691) (lf 10604306462) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458762415) (lf 13690830900) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775720983) (lf 6936651389728249266190) (lf 52232775720983) (lf 52232775720983)) (node (lf 113643491687329514818043960) (lf 8117414170323392626744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 12416516248) (lf 136353133035596) (lf 12416516248) (lf 12416516248)) (node (lf 52232641437727) (lf 8560009907512451268628) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249050865) (lf 140753058463838) (lf 17249050865) (lf 17249050865))) (node (node (lf 6375858207) (lf 981886979388424220) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 846759199962005526) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 1153018271696814102) (lf 909421) (lf 909421)) (lf 3260721))) (node (node (node (lf 335897) (lf 3506547) (lf 335897) (lf 335897)) (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 1071970524325265550) (lf 8560009903114404757516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 846766895268331556) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 1026915279751708679) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 1117018059967332404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549287205854838808) (lf 1153012773601722382) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445854497302812360920) (lf 140749837156408) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942553) (lf 1135019265209892940) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 125358956118106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827491) (lf 7010609506107596963860) (lf 827491) (lf 827491)) (lf 3178765)) (node (node (lf 1297054836638056472) (lf 1135019264605519900) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1646665) (lf 990893079735795768) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 891795195900248086) (lf 1958059) (lf 1958059)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1144052852273938460) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107553867) (lf 6789041407241773760524) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 792721501656055840) (lf 16980484325) (lf 16980484325))) (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 9298077842039919706156) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 1153024868095590412) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8117396151526836600880) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 125353251864628) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 113262180548666) (lf 3959873587) (lf 3959873587)) (node (lf 6376087635) (lf 990869989521752078) (lf 6376087635) (lf 6376087635)) (node (lf 114852565098911132447113276) (lf 972881979425620030) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4093878285) (lf 1135032459349426276) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705591) (lf 8043744299713359953998) (lf 69823216705591) (lf 69823216705591)) (node (lf 15637995687) (lf 990873288190951444) (lf 15637995687) (lf 15637995687)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 112160789856286) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 8117234002149041668108) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 8560136014899087638560) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552868493) (lf 112159112134684) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 136351119769646) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443482261) (lf 6493920524759159963662) (lf 16443482261) (lf 16443482261)) (node (lf 7986667575) (lf 1153030368069730352) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 8855401027962940342330) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 8559964871516177481748) (lf 16980353243) (lf 16980353243)) (node (lf 141304358953151) (lf 118753564754000) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214846479) (lf 94561490010140) (lf 2214846479) (lf 2214846479)) (node (lf 1597507) (lf 8855464095949909688410) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 1153009475603660822) (lf 16712081641) (lf 16712081641)) (lf 3162407))) (node (node (node (lf 581639) (lf 3342697) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 9150512888952648220702) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 8559964867118130970636) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 1153042461624074272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 1144001175697211422) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 15301640244) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 675618015739559950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 1153025970560024632) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 136351858360472) (lf 119860592590926) (lf 136351858360472) (lf 136351858360472)) (node (lf 12913288357382577569822) (lf 1153011674492731412) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195139)) (node (node (lf 88521357582479) (lf 14362001436) (lf 88521357582479) (lf 88521357582479)) (node (lf 98530627489893313900199942) (lf 1130507970812559392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 8117396137233185439766) (lf 909411) (lf 909411)) (lf 3424565))) (node (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 11543150636) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 6936714439023520940044) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 1044925280483409956) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 13825065014) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777879) (lf 792711606051405838) (lf 1777879) (lf 1777879)) (node (lf 9445854497302006923448) (lf 882808887366418492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107160605) (lf 981902375437156438) (lf 6107160605) (lf 6107160605)) (node (lf 68723570860085) (lf 139652607492186) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 846758100114833428) (lf 57731139018789) (lf 57731139018789)) (lf 3293453)) (node (node (lf 10805829785) (lf 1080977167783411740) (lf 10805829785) (lf 10805829785)) (node (lf 7047028807) (lf 891816086956720188) (lf 7047028807) (lf 7047028807)) (node (lf 1126030764565676202) (lf 972859989193064470) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 1026913085091496068) (lf 10603626526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980235) (lf 1152999579327774732) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7010591498306157215776) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 119855693643783) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 981880382318608430) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 990868890010124300) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 7010609521500759752752) (lf 16980582645) (lf 16980582645))) (node (node (lf 945853788350218387) (lf 138547391594548) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 102266595197074) (lf 131953878499386) (lf 102266595197074) (lf 102266595197074)) (node (lf 137453719216330) (lf 1153040261392826382) (lf 137453719216330) (lf 137453719216330)) (node (lf 9445872513900345131228) (lf 1044942872669454404) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537319477269) (lf 1144046255204073479) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 9371909873022863589454) (lf 69823216672815) (lf 69823216672815)) (node (lf 135255904026790) (lf 140747421237268) (lf 135255904026790) (lf 135255904026790)) (lf 3195163))) (node (node (node (lf 106501) (lf 3244383) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 125354929586206) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 5903633720499123699724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 882793493264105504) (lf 1958063) (lf 1958063))) (node (node (lf 918828891447050372) (lf 125353251864604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 25841409253391) (lf 8043744282121173909550) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854691476) (lf 666610815545278478) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2089207) (lf 1153040263674527792) (lf 2089207) (lf 2089207))) (node (node (lf 711652314142883974) (lf 13691297868) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 9371927876426256826426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 6493974571253223391252) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118619838) (lf 140752253059152) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52229017165847) (lf 426012) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624729795) (lf 9372081032898448162936) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 8117306065240637866006) (lf 136905372803301) (lf 136905372803301)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 8855401012569777553438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232104501263) (lf 6789122472035066576908) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731837160) (lf 6936768495413189017636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6420178585566483398790) (lf 94566925910060) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 17046683700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118211661586583) (lf 6936696425724523053070) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 990893079265935416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893333) (lf 927853682350473292) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 138552290541646) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248788641) (lf 792714904586289172) (lf 17248788641) (lf 17248788641)) (lf 3514795)) (node (node (lf 855771900802154638) (lf 16643981340) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 846767996055027750) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 8117414151631694954518) (lf 614443) (lf 614443)) (lf 3424567))) (node (node (node (lf 1253509) (lf 3539321) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220488) (lf 6936768482219049484300) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007251) (lf 6936768496512700645414) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 16107044918) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043081) (lf 7969822180245194080270) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007707) (lf 990895278289190972) (lf 1007707) (lf 1007707))) (node (node (lf 6107389971) (lf 1117010364258517078) (lf 6107389971) (lf 6107389971)) (node (lf 33538661785629) (lf 139653278580836) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307766132933) (lf 855765299369590804) (lf 130307766132933) (lf 130307766132933)) (lf 3244303)) (node (node (lf 11208532131) (lf 981902372551442460) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 103360737558588) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 1044917583902130198) (lf 7584194637) (lf 7584194637)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 963857187447685150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 828750298675085344) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 95666437472284) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 981880382318624814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832787605) (lf 972854491634925580) (lf 14832787605) (lf 14832787605)) (node (lf 2072821) (lf 7969840213335401267248) (lf 2072821) (lf 2072821))) (node (node (lf 83417800140907063963435012) (lf 113258623778870) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 7896125300132025040954) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605901) (lf 1153049057485979662) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 1153042464039993412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384602653) (lf 10603446300) (lf 51131384602653) (lf 51131384602653)) (node (lf 140200551866543) (lf 9372062995410194464846) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 6936696430122569564182) (lf 66528037642341) (lf 66528037642341)) (lf 3178785))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 139648580960286) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 6789077436038792790028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 891800692518862880) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 138547391594524) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 117653515976756) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 1153002877996924942) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 140749300285488) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191810515078) (lf 15301910628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136297) (lf 117661435084876) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451407) (lf 720657309608706068) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358969585) (lf 990910671586295896) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 4228112407) (lf 119852807667740) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1130524462145044492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 747680007824130070) (lf 136904835899561) (lf 136904835899561)) (lf 3457325))) (node (node (node (lf 204805) (lf 3482023) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 8855419026968287068190) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 720652911562194956) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011597586608) (lf 1153018272636338212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7600842271574514024582) (lf 927836090164428844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1117010363385823284) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 8560009904213916385294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956185305) (lf 8117540271112959230008) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805780629) (lf 1026932871938015239) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752254075040) (lf 7969822183543728963604) (lf 140752254075040) (lf 140752254075040)) (lf 3227913)) (node (node (lf 855771900802154638) (lf 963882476215304220) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893165251) (lf 1130506872374657072) (lf 13893165251) (lf 13893165251)) (node (lf 1941707) (lf 855766398881218582) (lf 1941707) (lf 1941707)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3391869) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 125355869110316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226405969936) (lf 1153018271025725452) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023603) (lf 8560118003799113007142) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1116988374025961518) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 963883575726948406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777817) (lf 7010609502809062080526) (lf 1777817) (lf 1777817)) (node (lf 2056411) (lf 972880879913992252) (lf 2056411) (lf 2056411))) (node (node (lf 10404369013426501156874) (lf 1080983766262743130) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008067021611204) (lf 891794095449096212) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195157)) (node (node (lf 12013854883) (lf 1144031961552699420) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 140754334220348) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 7231862355198526914592) (lf 7315693613) (lf 7315693613)) (lf 3293511))))) (node (node (node (node (node (lf 286727) (lf 3457359) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1144039658134208540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 5460875833932270125068) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 6936768493214165762080) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 8043699245025388494892) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 7010609501709550452748) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 6936804530807277813808) (lf 2007157) (lf 2007157))) (node (node (lf 172051) (lf 112159112134708) (lf 172051) (lf 172051)) (node (lf 3691421747) (lf 1144034160575987766) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1153029266276384782) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 1044938474623057980) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1946329101) (lf 1080989262411497479) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8855401037858544992332) (lf 1564735) (lf 1564735)) (node (lf 16040927431) (lf 140747421122580) (lf 16040927431) (lf 16040927431)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 7527109338470707314718) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 7969840204539308245024) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 1089564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 119858445107246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443449493) (lf 140746884366348) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 855780692532379696) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 131948911968263) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 9371873833230728282170) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810651) (lf 7969669061156398088212) (lf 1810651) (lf 1810651)) (node (lf 14093884496544365527102) (lf 990900775981645894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85837127663781805736230924) (lf 1080950779503951900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139650796044446) (lf 9371927891819419615318) (lf 139650796044446) (lf 139650796044446)) (node (lf 16175145189) (lf 8117288050842128351254) (lf 16175145189) (lf 16175145189)) (lf 3178789))) (node (node (node (lf 122887) (lf 3178857) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 9371864810638310735902) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464460) (lf 7969669056758351577100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488510795824) (lf 1044923081460154400) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96217938927759) (lf 963857190602063902) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 13825065012) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106488855) (lf 7010438366023221690382) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 846777891324133432) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5972893719) (lf 16912523388) (lf 5972893719) (lf 5972893719)) (node (lf 16644513960) (lf 138552156323916) (lf 16644513960) (lf 16644513960)) (node (lf 69825364418591) (lf 1153009475469443092) (lf 69825364418591) (lf 69825364418591)) (lf 17249018097)) (node (node (lf 52228882882575) (lf 1144016568389681180) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369609413) (lf 1130506870629826582) (lf 15369609413) (lf 15369609413)) (node (lf 893027) (lf 6936804516513626652694) (lf 893027) (lf 893027)) (lf 3309873))) (node (node (node (lf 598041) (lf 3539315) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 9372062969021915398174) (lf 11745452195) (lf 11745452195)) (node (lf 130855776895118) (lf 1153009474932572172) (lf 130855776895118) (lf 130855776895118)) (node (lf 974947) (lf 846766896207855652) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 1080958477495304236) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 1144050653250650164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900403601495359512) (lf 6789194530728616263694) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812360888) (lf 8117423179721670639676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139161) (lf 1026933973664432206) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 131956025983066) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 846758099175309332) (lf 811075) (lf 811075)) (lf 3195149)) (node (node (lf 1297054836638056464) (lf 1144026463994478620) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4899528773) (lf 101161714303032) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 82469680971798) (lf 2056395) (lf 2056395)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 94568603549726) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 639588118269378572) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 8560081971703559094304) (lf 15906676941) (lf 15906676941))) (node (node (lf 122891) (lf 3473791) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 8855419034664868462636) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 8117423153333391573004) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 828759094768107568) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 125351036878855) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 117660227125306) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 78071634460686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 990896377935134782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6241361933) (lf 1144039658604183652) (lf 6241361933) (lf 6241361933)) (node (lf 69823216705583) (lf 8855401038958056620110) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040648871) (lf 8560280123490093989908) (lf 16040648871) (lf 16040648871)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 113260301500446) (lf 3288670247) (lf 3288670247)) (node (lf 51132458639373) (lf 666609716973174796) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 1153024869437767712) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 113258623778844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 138550143057966) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443285653) (lf 6789068429939049660430) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 96763332132912) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546404981246148614) (lf 12483354682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 9150548933142830039098) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810637) (lf 1153003977911222292) (lf 1810637) (lf 1810637)) (node (lf 141304358887615) (lf 1044953867785797712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228128799) (lf 11543085084) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 9298239996915272777818) (lf 4765294659) (lf 4765294659)) (node (lf 16175145161) (lf 6789140491931134230550) (lf 16175145161) (lf 16175145161)) (lf 3211559))) (node (node (node (lf 1171591) (lf 3359083) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 9298086841542593069086) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784583) (lf 1153003977374351372) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 1044923081460269088) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113810124955787) (lf 1144001175831429150) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458745999) (lf 16107044916) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 1153003977508569102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 882806687403638840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825475609) (lf 17046741118) (lf 3825475609) (lf 3825475609)) (node (lf 136351858360472) (lf 125358150811726) (lf 136351858360472) (lf 136351858360472)) (node (lf 12913288357382309134366) (lf 6936768486617095995412) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227907)) (node (node (lf 105014166282391) (lf 14630469660) (lf 105014166282391) (lf 105014166282391)) (node (lf 12027628456416746422278) (lf 1130524463487221792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 909387) (lf 828744801116946454) (lf 909387) (lf 909387)) (lf 3473717))) (node (node (node (lf 1253511) (lf 3424633) (lf 1253511) (lf 1253511)) (node (lf 12550758539) (lf 963864884029063212) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 7231862344203410636812) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395718072385586) (lf 8560280132286187012132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 95666437521454) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 14362001462) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 1153018271159943182) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 1153029269363392572) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6107144211) (lf 981902372551442439) (lf 6107144211) (lf 6107144211)) (node (lf 33539064438813) (lf 131956697071716) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280644) (lf 8560136008302017871892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326221)) (node (node (lf 10805829777) (lf 1117005965339246620) (lf 10805829777) (lf 10805829777)) (node (lf 5436416069) (lf 103360737443900) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 1153040261929697302) (lf 1941613) (lf 1941613)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 918821190502875166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 5534689831825006821388) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 828750297735561248) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 131950321729543) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 1026916379263402030) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564352197) (lf 76972122832908) (lf 14564352197) (lf 14564352197)) (node (lf 16712114405) (lf 7231970450385677025328) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 1089590) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 136351925076026) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020867820241098) (lf 990869989656068110) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131196) (lf 140750642348100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51129505521685) (lf 1135043454465704056) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216672799) (lf 9150566958536455831630) (lf 69823216672799) (lf 69823216672799)) (node (lf 130857454583974) (lf 1153049057888632852) (lf 130857454583974) (lf 130857454583974)) (lf 3244315))) (node (node (node (lf 172037) (lf 3277151) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 131951999451166) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 6051207673089068548108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 8117450185926272122912) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 131950321729564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 8855401021365870575662) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098997070428668052) (lf 8117234003248553295886) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783959) (lf 990888681353740336) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 13825515598) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 9371972912422530613306) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909938767) (lf 6789122476433113088020) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153061709118554302) (lf 127550328914000) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52229017165839) (lf 136347495333916) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 138001326563388) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 738672808569372694) (lf 132506789388489) (lf 132506789388489)) (lf 3326247))) (node (node (node (lf 204807) (lf 3408241) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 9150548917749667250206) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 6936696424625011425292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587504) (lf 7231916400593078714404) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600770206283894702214) (lf 11543814188) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 981896874993221684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 7010483402019495477262) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 101161378644024) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 139651802185806) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755873) (lf 1153018271562596372) (lf 17248755873) (lf 17248755873)) (lf 3383707)) (node (node (lf 87971601760398) (lf 16912449564) (lf 87971601760398) (lf 87971601760398)) (node (lf 13893181639) (lf 91266109538342) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133264657432618) (lf 846759199626461206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473719))) (node (node (node (lf 1384581) (lf 3187075) (lf 1384581) (lf 1384581)) (node (lf 33538393350157) (lf 112161729380396) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396576851988690042896) (lf 792710505600253964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 8560081975002093977638) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 16643981366) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043033) (lf 8117396132835138928654) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 103360401899580) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845128212490) (lf 1135024762768031830) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 68723570810925) (lf 136355548954736) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132901) (lf 1153025968144105492) (lf 130307766132901) (lf 130307766132901)) (lf 3260687)) (node (node (lf 11476967587) (lf 1080981565829988380) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 138001326522428) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 140747555454998) (lf 7584194605) (lf 7584194605)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 981871586225602590) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504331) (lf 6493920523659648335884) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 8560118000500578123808) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 95666571690012) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 102266258800686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16443482329) (lf 1153040261258608652) (lf 16443482329) (lf 16443482329)) (node (lf 2007269) (lf 8117414165925346115632) (lf 2007269) (lf 2007269))) (node (node (lf 10182728842672787832836) (lf 117656670355510) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 9371864826031473524794) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398229021) (lf 5903633724897170210836) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 1153049061109858372) (lf 2089087) (lf 2089087))) (node (node (lf 33537050976269) (lf 918821190502694940) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866527) (lf 8412697199984778100822) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 7010483406417541988374) (lf 66528037642313) (lf 66528037642313)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 8043699237328807100446) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 6936651388628737638412) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 891800693458386976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 81604190059559036492267526) (lf 139646432673799) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 119852807667764) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721043) (lf 5903633721598635327502) (lf 52232775721043) (lf 52232775721043)) (node (lf 13872496543863466164312) (lf 7010609525898806263864) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 119860458373196) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909873183) (lf 7969714097152671875092) (lf 52232909873183) (lf 52232909873183)) (node (lf 17249067257) (lf 1044953867785846872) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 136347495350300) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 846754801915494414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 6936768487716607623190) (lf 136905372803273) (lf 136905372803273)) (lf 3457327))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 9150566932148176764958) (lf 11745468587) (lf 11745468587)) (node (lf 131405532684431) (lf 7969714092754625363980) (lf 131405532684431) (lf 131405532684431)) (node (lf 974965) (lf 828752496758816804) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 963864887183458348) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 1026940568519524404) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108004270018969750) (lf 6936714440123032567822) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956185273) (lf 1153040264211398712) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393365) (lf 1080976069681348684) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 136353804124246) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17181671584) (lf 8117396136133673811988) (lf 17181671584) (lf 17181671584)) (lf 3260681)) (node (node (lf 104464276177038) (lf 981896874993221660) (lf 104464276177038) (lf 104464276177038)) (node (lf 14430036163) (lf 96763667791920) (lf 14430036163) (lf 14430036163)) (node (lf 1941675) (lf 1153025968278323222) (lf 1941675) (lf 1941675)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3416479) (lf 1646737) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 131952938975276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 828739302619283468) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7010609516003201613862) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 981902372551442486) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885001) (lf 8117414147233648443406) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 1153040264479834172) (lf 2056379) (lf 2056379))) (node (node (lf 2214830101) (lf 1080983766396960858) (lf 2214830101) (lf 2214830101)) (node (lf 12685099180) (lf 139654620758136) (lf 12685099180) (lf 12685099180)) (node (lf 1099008067021611172) (lf 8560181044298291658772) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3227925)) (node (node (lf 801734203301724323) (lf 1080983764853276700) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638012103) (lf 1130524465500487742) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 738678305187987488) (lf 8389501005) (lf 8389501005)) (lf 3342663))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1135039055815114780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 5534662810227242549260) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 792721500716531744) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 8117414146134136815628) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 7010591507102250238000) (lf 8389599349) (lf 8389599349))) (node (node (lf 188435) (lf 117656670355508) (lf 188435) (lf 188435)) (node (lf 3959857203) (lf 1135032458745249846) (lf 3959857203) (lf 3959857203)) (node (lf 52233044189267) (lf 8117459183229922230286) (lf 52233044189267) (lf 52233044189267)) (node (lf 14020088513050675216444) (lf 140750105591868) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093878293) (lf 1117018060839911524) (lf 4093878293) (lf 4093878293)) (node (lf 34638576148527) (lf 8855419052257054507084) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577798343) (lf 8117540251321749930004) (lf 16577798343) (lf 16577798343)) (lf 3211543))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 8043618172535514284062) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140421) (lf 666609716033650700) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974511) (lf 8117414157129253093408) (lf 1974511) (lf 1974511))) (node (node (lf 95117487743115) (lf 229383) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 125356003328046) (lf 1433647) (lf 1433647)) (node (lf 16443482309) (lf 1153049057351761932) (lf 16443482309) (lf 16443482309)) (node (lf 8523800663) (lf 882802289357127728) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 136348368306230) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 8043744288718243676218) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353243) (lf 8117243013746342936596) (lf 16980353243) (lf 16980353243)) (node (lf 115457101795695841518534718) (lf 140750776680518) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 1134993975837704220) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 9372062999808240975958) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16712016101) (lf 720658410059857942) (lf 16712016101) (lf 16712016101)) (lf 3260709))) (node (node (node (lf 188423) (lf 3260777) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 7896134291938117009438) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 8117243009348296425484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 990879885260718112) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113810124972175) (lf 981871589111578654) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 14362001460) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232641372183) (lf 675618014800035854) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299993) (lf 1153024871048380472) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (node (lf 16644513944) (lf 139651667968076) (lf 16644513944) (lf 16644513944)) (node (lf 69825364353055) (lf 6936714443421567451156) (lf 69825364353055) (lf 69825364353055)) (lf 1157564759124410608)) (node (node (lf 52231030431767) (lf 13690830876) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412634141899923931268) (lf 137998776385558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 7010591492808599076886) (lf 893003) (lf 893003)) (lf 3375413))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 9372080983420424912926) (lf 12550791339) (lf 12550791339)) (node (lf 130855776862350) (lf 6493992581253686394892) (lf 130855776862350) (lf 130855776862350)) (node (lf 974931) (lf 882795692287361060) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1080958476085460999) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 12482723894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 6936768483318561112078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812229816) (lf 855787289602146364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161576596) (lf 1080977169192976462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (node (lf 811043) (lf 7969840197942238478356) (lf 811043) (lf 811043)) (lf 3244301)) (node (node (lf 1297054836638023696) (lf 963883575726948380) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436416071) (lf 855787289937690684) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 1044917583902015510) (lf 2056363) (lf 2056363)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 774711505958748292) (lf 95668115193886) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13758980291) (lf 8117206980551277395980) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1153018272367902752) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 11677368366) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 855760901323079692) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8560118009296671146032) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 136348368306228) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 1126020867820241098) (lf 140747018469390) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224653501) (lf 140750239809598) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6241624093) (lf 1144039658738401380) (lf 6241624093) (lf 6241624093)) (node (lf 69823216705567) (lf 9150548944137946316878) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577519783) (lf 1153042460818767892) (lf 16577519783) (lf 16577519783)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 117658348077086) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 8559955859918876213260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089199) (lf 855771896439357472) (lf 2089199) (lf 2089199))) (node (node (lf 918813498284261508) (lf 117656670355484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691524) (lf 6936642382528994508814) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2040055) (lf 1044931877553176624) (lf 2040055) (lf 2040055))) (node (node (lf 118208171548823) (lf 963872583764852794) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 9371909862027747311674) (lf 34638307581975) (lf 34638307581975)) (node (lf 2072797) (lf 6051252713483388846100) (lf 2072797) (lf 2072797)) (node (lf 1153061709118619886) (lf 120952588042320) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6375612447) (lf 1116987273641295900) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 9372063002007264231514) (lf 13356277955) (lf 13356277955)) (node (lf 16712016073) (lf 6936714444521079078934) (lf 16712016073) (lf 16712016073)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 9371873817837565493278) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 6125039685380314759180) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347121) (lf 140748226543648) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113811198697611) (lf 783720902088310828) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 16643981364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 6493974567954688507918) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 1153030368606601272) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 131955220676686) (lf 1531963) (lf 1531963)) (node (lf 17248788697) (lf 792714903646765076) (lf 17248788697) (lf 17248788697)) (lf 3260675)) (node (node (lf 105014166282383) (lf 15301640220) (lf 105014166282383) (lf 105014166282383)) (node (lf 12027664485213765386246) (lf 137999447474208) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909355) (lf 1153022669743390742) (lf 909355) (lf 909355)) (lf 3522869))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 981879282806980652) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 738667310071709708) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 140748494979108) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 11678031918) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 14630469686) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885015) (lf 6936804512115580141582) (lf 16711885015) (lf 16711885015)) (node (lf 1024123) (lf 891816086621175868) (lf 1024123) (lf 1024123))) (node (node (lf 6107389981) (lf 1026938371710943318) (lf 6107389981) (lf 6107389981)) (node (lf 68723570860077) (lf 136354743648356) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 1153024868632461332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162383)) (node (node (lf 88521290481808) (lf 1135020364117164060) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286981) (lf 972880880249536572) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 990874387702579222) (lf 7584194661) (lf 7584194661)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 1026915284316102788) (lf 1116979577059967006) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14698537163) (lf 5903624713299868942348) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007367613317292) (lf 7969822190140798730272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624270987) (lf 86863432089605) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 11677384750) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564352149) (lf 140746884251660) (lf 14564352149) (lf 14564352149)) (node (lf 2040053) (lf 7305757426680649449520) (lf 2040053) (lf 2040053))) (node (node (lf 29139004465171) (lf 442375) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286629) (lf 138550948364346) (lf 33538930286629) (lf 33538930286629)) (node (lf 137453652033738) (lf 1044913185855619086) (lf 137453652033738) (lf 137453652033738)) (node (lf 9445872513900345000124) (lf 972885277960503364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537319477261) (lf 1144050653720461432) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216607263) (lf 9298140911126400680014) (lf 69823216607263) (lf 69823216607263)) (node (lf 135255903748262) (lf 6493974572352735019030) (lf 135255903748262) (lf 135255903748262)) (lf 3277083))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 136350046027806) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 6124994649384040972300) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 882793494203629600) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 131948911755271) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 9150548926545760272430) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098999269451923604) (lf 666610816484802574) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023639) (lf 8560280138883256778800) (lf 2023639) (lf 2023639))) (node (node (lf 963853893275631750) (lf 14362386518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 9372062984415078187066) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 6936696429023057936404) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 17180639312) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52231030448159) (lf 442396) (lf 52231030448159) (lf 52231030448159)) (node (lf 1613893) (lf 792710506875322380) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 8560027923010472411158) (lf 132506789388457) (lf 132506789388457)) (lf 3375405))) (node (node (node (lf 335879) (lf 3441009) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 9298122870339612098590) (lf 3154485291) (lf 3154485291)) (node (lf 100949364581849158054887438) (lf 7010483400919983849484) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1153054011731837104) (lf 792723700679311396) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7600842263877932630150) (lf 918828890909671468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1026938369496236084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068102) (lf 720654011073822734) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238713) (lf 1044936275599687736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 981896877879017548) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 119861129461846) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181671640) (lf 6936804515414115024916) (lf 17181671640) (lf 17181671640)) (lf 3178761)) (node (node (lf 104464343359638) (lf 17046683676) (lf 104464343359638) (lf 104464343359638)) (node (lf 14430052551) (lf 828759095103651888) (lf 14430052551) (lf 14430052551)) (node (lf 1958125) (lf 1153024868766679062) (lf 1958125) (lf 1958125)) (lf 3522871))) (node (node (node (lf 1646725) (lf 3219847) (lf 1646725) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 117659287601196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396716465226540220432) (lf 8117360102938608271372) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056439) (lf 6936804525309719674918) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 1026916381478387758) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 16912449590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777865) (lf 828740403070435342) (lf 1777865) (lf 1777865)) (node (lf 2072827) (lf 140750105477180) (lf 2072827) (lf 2072827))) (node (node (lf 10404368998033204068362) (lf 1144031962022789206) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 68723570810909) (lf 138554572243056) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644005) (lf 882786896194338836) (lf 134705812644005) (lf 134705812644005)) (lf 3326223)) (node (node (lf 12013838499) (lf 1117010363385823260) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1044938474623098940) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 6789140497428692369440) (lf 8389501029) (lf 8389501029)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 10846928731713944436742) (lf 1116979577059983390) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8043708269824413548682) (lf 6789068428839538032652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1153022670414479392) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 8925904924) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 7600896323561772761134) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832836757) (lf 990868890144440332) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 846773493277622320) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 119855693643830) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299813) (lf 7896134307331279798330) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605853) (lf 6789077440436839301140) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093884496544902529118) (lf 990900775847329862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129237020685) (lf 927828389891653660) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551768223) (lf 8855419057754612645974) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642281) (lf 7231844335302459260950) (lf 66528037642281) (lf 66528037642281)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 8855355976573503766558) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 7010438364923710062604) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454063665) (lf 8560181050895361425440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370651179753903570950) (lf 10603446277) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 12482723892) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106587159) (lf 6051207674188580175886) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164280) (lf 846777890384609336) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 16107044871) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 125358016593996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451359) (lf 8117288049742616723476) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249067249) (lf 140751984640088) (lf 17249067249) (lf 17249067249))) (node (node (lf 4228112399) (lf 139646432886812) (lf 4228112399) (lf 4228112399)) (node (lf 11953940561512800755716) (lf 140754333843470) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803241) (lf 792716003158392854) (lf 136905372803241) (lf 136905372803241)) (lf 3211569))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 9298140884738121613342) (lf 11611234467) (lf 11611234467)) (node (lf 130855776895174) (lf 8117288045344570212364) (lf 130855776895174) (lf 130855776895174)) (node (lf 958563) (lf 8560118002699601379364) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 981879285692973100) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 1080983764853276724) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 8560027918612425900046) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956054201) (lf 990893079400251448) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877013) (lf 1080976068271767559) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261226) (lf 138552827412566) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 17181638816) (lf 828743701605318676) (lf 17181638816) (lf 17181638816)) (lf 3293449)) (node (node (lf 10625473221738958618640) (lf 1080976068271767580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430101703) (lf 140754334122032) (lf 14430101703) (lf 14430101703)) (node (lf 2056431) (lf 882787996645490710) (lf 2056431) (lf 2056431)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3441021) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 136350985551916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 8117396131735627300876) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 8117414160427787976742) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079378060) (lf 8925921332) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1080961229026295952) (lf 1026938369496236086) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711884953) (lf 1153024868229808142) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 990895278423507004) (lf 2072701) (lf 2072701))) (node (node (lf 2214830093) (lf 1117012563281772634) (lf 2214830093) (lf 2214830093)) (node (lf 16912982202) (lf 139654889193596) (lf 16912982202) (lf 16912982202)) (node (lf 1099005867796758692) (lf 990873288056635412) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3277077)) (node (node (lf 1351717) (lf 1117012562409111580) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 104460249186366) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 8560027928508030550048) (lf 8389500973) (lf 8389500973)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p27390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120c25a46ed8d2e40f2375c6eb0cde1bb204cc419019a0262280c501206141be281855ea0db1a5c24c8682a0d718ac834c40d08c9419e8338195033230b2833cd8b0322327a832cc09030a32a2812c62b204920f67a8883c8fb71bbc3ed505d807a010482e44cf8ce6133c37350638ac620f43e3856f0642166419b86e4a0c31a342fb87058dde1c1282fc261053d1cc635687308f77216c3dd505d89f212c282dc03b008211227accd33030a3142383c6ef0e0d34c612d8f58989f313c0c28d30a0b316ac35790469f4f18ac32b47db8e0a3e9c3ed480590b6201282bc5370e3d41560be818518a9414e2238932a0a31bd412d838706a1210e19087cd9086216c3e6504f807600fc176825d053d40b68168068a09b0aec1608362a09718ac3295049807a00ec0208c2f0ad63092823c6270b25411627786e2a0871a542d9857aa08313b426b503f90b6210a81ec4f9096940ee37c86fd05820e9a81cc39515cd1d6e433875b00d11e8e40781e10fca1e8a811c479204601a281bc84110de21fa81ac157010940ce40a878590ea1e12818c5030109217e43e885f0cd91f063e08a7306d629aa3e0c36f06ea2afa173c0690eb6219c3e082e68f3f07843cf8788a05f205c3bdc8770ef540b681487589f3b040c0954f818df23e023b2cf9d0ec91f4e43787d2a0571a44430c86f10c219b23e4c32110fa1f2240cc86710312e5e3cd876f90ea1dba3cfc8670f3d2e465cb8b9117452e5e29b8541172d2026404902990ee1d92813c16301fa0212812c5bd0ca513fe27f86e6931f16ac4c7475d80d21d7440d50238eb6219c405498f8bbe194a4c6c98d131e0212810c1650109407e27784da972314ec5c8501d85da3f3631682d48973122c1da83e0896312c433984b88e631be431b87309f631bd41c58ff69f5f1bec2958fae9e8f1bdc7d8481390de204a426c4851e8d17562ea86411f9a21323f1c7e70fc53ece37a838b1f65406e37a830b07120d42442c3df0b211f6e44287db0e431bc4390866906a140667b78878a02f09341a64f4d88020212294c411090a14a428a4f4b8dfa3d2c1b08f4d1fb70c3c1888fda8f2321d43c850158f42404e3ae80689e971bf42f4826b04da3d2a40ec81d0fb320dc3ec501188fe132a807c4eb2001403637e839b0e69402e3038652a013186c38f484f909e17527dac6290e5d21ee35a872e8ea31d4443d482388d619123aac51f0de6221444487550ea221e44118fb50b8e1c227e4c6f3081217f47e450078dfa099c1cd86370e6e19ec1b1500581a21192801c3c508813fb67f68812a003120c26d4fff8cea1a042594ffd8dfa099c1cd863706b619ec39b4821910e2082392c6f10e493d9e37e8f669ff718a439a4ff98c563e327fbc6a90e453fd634d84b29fe7121c244802e85fb1bf41ce873685f30bf403d82f889bb1bf41a344d989ba19e426c4ff18c461bc435483930e413fbe31585ea9fdb21bc4454feb883210540174fe9881a3f2a398c39b0e613f9e122823f0af93f963aa884d0ba920a62ea8879110e21323a9c75310513f8e28f8fde9fc317f428d8fdf8a761bc47b6870310f21d5441088851ec53db629d840b0c421bc432e86610e3e3db42864fdd90fa208a7edc41d083600ba207c413081e00ba7b6cf6d10453f661bd861305393f5e15e82fe9fab1a9c2a0871e9fa72204400c85b10011c6629886110e313f462fa846b080e02842194fcf90f621f442a48539ea2214a7e6c88710a53f2e30a8f8c9f9322243a88823110a1d5443c851b0e0619842864fc78c363f1637887209f87176c7e0c69d0af93efe34c860b0af93ef6068826707320b527ddc60f1f193ee67d388849f6f03ec17f4fb58de6147c28686610e0d3ece18583508ba717242e986450556116238fc6f10e3d3ec62978faf8d361c4a7d5c50d08663eac4104fad910a3eae44387fe9f5320847d3c88710f11ef642d87bc9f4b014431982268ebb21443ae4fa3807e08fc0f982129f43014412082bd044d3e7e3bd8f9d90ee1e720bdc48b0a2105e60bd800902f13e6e07381de9f33043408586829f2f19ec34084d69c073e5c701823d1c193e5e11c823b1c393e5601e815d01093e4e2c685ea842307cc1084f9180a60ecc20683e09c73090411f829c9c673e4471c83ed1c8938c671883e707ca38ca718ce3b07da38c27c8c3f507e238ca7c7c3f908813e3637e82610bd53e2e318840d0bd53e1612e8f849f13014412180849f0f05840f74f858c660b4a7c1c05307fa02127c0c6fd07493dfe37c86b30d053df605680af0c2a0a727bdc0f903dd02b601d80ac9ef303e463e47f590ea1fd27bbc6f70c161a6438a4f758de21aa41ca87269ee71214292850f8df6143a7b8c63908d13dbe44387da9edb1d444444f499e92145a7b5c3811dd13d6e3008f5a8ae3158c34885fb0ae13da60eb82c103a93d9e1ae835f0cea177438d4f658f12219c3b94f638de21884205871f0cce1432287c4170a1d3d5637d8f549ec30f142c04f5f8d1e17fc1ba87049ebb22243eec87d0fb93d6e050827c9eb30c1c1a84571840615c27abc6f11042208c3aa875110f2222438185c30e3d3d5620b83478916145a1a2c34700fe0d127a9c6870bfa1c127a8c88711093d3e34d871a9e9b145434083609e9714547a4c491092600ba7a3c52b0a1d3d1603c807f0601) (q (ReplayFast.packedGroup 6 0x45160aa8138a28703d406c51418ef61e1a89fc6310bd544f607980b4a277188c39351398372335289bc6870e0d44d63b4877ea26701e417f5131881210d238ac61306f61c52897c5fd0e1144b61828332a257049c199510f8d42443a442c6310d6e2212894c4030b81449e10186910add211e1ca8846a24b0c14430512386d6216a890c6230e49447e34986e6a23b0974150511b84ba0b5288cc25d0bd5445e1018320a20f17f4883511589f21b8a889c63707361cda888cfeb0bd5443e3818fb90e4541ee83d83609fdb10343188feca20b1a3c2ff9104a21b1abc2cb510b8d0e1c0a859c68f216542762fe909ca213054c09951078bfe2a1a882c3750e15440e187822690ef189443b510184da0d7a87fc3770d1e1c1a87ec5c50e0540563af887883bf40540ef50fb8eb61dca87ccfa91fed43de2f482a0a1eb056409c50f38b3215f2878c5cb0e3d43be25984b10d3a0f1a876c483096543ae0b0834aa1d30f0425750e78d6a1cda872c2950bd5438e0aa8132a1c3183c2c050df84c20d6a86ec2670751436e35086870b99436644487510e05435e2fb868d0e05435604a80daa1a709ac868c26d1fe5421e04880ac9fdb0f7c22f4faf8b4e421a426c84d0bb63eba7abc6b30c5e1cba2e6cf570a1a171c2e687031f721c7a265cfed0995433e38185c30e3d43367a8850d0b9a1c7a264c6e30b2213841e484c8a19716641e48590a193138435e50c7890a12ba862cfb90e09430e3198590a1830ebc1f050bf8c5e1acc2cb8591048a170285ec483095d42ee1e384aea17304cc01180daa16f091411350b59fba1432859c3770e1542c61dc87f300d142be30586990e2542b6344856ca157099c16c47618ea61d8284bc60b212d42a63a8886aa14f14b42ab50a58a5e12ca851c15d02454286133835a90eb080c43a50878c1a421a84fcf99024515862968560a13b3ea4385509b8e961dc284cc7850e9d425e34c857aa12b14b4849c3c5090613ac34e84aea0071034306852d200542463069002a11f103422f508d8c6e21ea845c5fd0e054226306869d210f0f142bd50858c163d1a841c68720c717f428d8ff71f521c0a826c6110a661c4a7fbc47f0a363eae204850c9f3b102c2864f7d8eb21f141744f63891614527a4c5f70e1534c631a872e910f204c264487d81ee036243bc257109d11862f0846090eb1a4483145d38c4a174a437c6f31f5521b6026908290cf1bec7a4486580763df2431c53b1ec5133e33c84ce90bb1bf4826485b8dea34c242cc0471f3921460ab8342908f1bc47fb483f84920d0a2b6c5630ad9046e01a811a840f00dc1034209806e0822102c03704090eee01c83ba877300e41dc43bd80720ef2051c0330145029601980a4825b011c096412b808e04aa094c0470251047e01a811e817b011405e40bf808a02fa060c04501810876024821c843f012410f421b8092086a090c03502410efe01c83be84430124110411d806a04721e6c04b07990f3e02583ce8797012c1e543d180960f42391c6f10e4520ee43e883e8ebf221c3af4811910e204200ac85100291fbe42887ee8f6321443d847a790a21e9a3b4c8510ed1203642888468f8721443e1477590a21dd23fcc85110191fb642887f88e9b219c3a647e790ce1fb23d7c8670f5d1e2643387888efb219c3be47d78fce1f5a3e7c7e70f9d1e6641d8798909f216c427484b90b62162420c86f10d91f2e43787ca907321bc42047e58fca20e2417c7e5105d1fce3f287f290931f94425481f8fca207a407c7e5101d1ff63f287fc906f20dc42447c5906e1f123d9c8370f651ea641b87a88e9721dc3a547eb90ee1faa3c9c8770f251d2643a8748906321d441847ab90ea1eaa336c8650cd91d86431866c8ebf217433640698ec201a23acc75f00d11d5e3ac80688e9f1d5c03440158e9e00523a6c74d00291d2e3a5801486a31bd41a847038dde1c0a385c6ef0e151c2637787089ea71bbc7a947278de21c9a286c6f30a1915be2b1856ea0eb013483a4e838c123a0a82dc60720b512e602984b8a03b097480e4ffb8df23fea7dac6f91f69403631b900c90f71be443d4f4f8dee3d3a7ecc2611fb13ef631c8fbc8e331bdc38c4fd58c423f521a3c6fb068d05ee37d817a842308fc108422780a2089a1f0c05307c11cce37c87328e6b1be439a472f8df21cba39bc6f90e6d144e37d85128a231bec28843638dfa0d8a28bc6fb0a2d145637d8514909b1bec42647178dee1c5a059c03b016502be01d80ae824700f409140d7809a035a06dc04d01b504d60278134826f013c09b413b809e04ea09cc04f0271036602680d881a7013406940d5809a0352058c03b016102d601d80b48267013c099420f807e083a10bc03f042d084e01f8212842b00fc10a43c780820f1a1adc6fd06b50d7637e835c86bf1bf41af43618dfa0d827afc6ef1ebd1c6e37b871a8e2b1bdc38a47138dee1c4a598c6ef166114a637d8528a087180c821504f8c12413a3a4c7490029420e06980952103025c2f5507f96ee2ab416e8a80a0fb30cc0c28d1ca0f709b41358683091b1234247802ea0f339cc742832b1b7941de0158023083d41d604b80d496631bcc37a8b30a0e71a542d986e29f4f17ec101827889ff1a5c27f4e8385ea3e9a681cd03055e3a0a838c6b109b619cc373503d8d621a5c27686e6a063) (ReplayFast.packedGroup 6 0x41c0d4879f025149a6082818924cf052c932c11d24c740bc2715261845607c4104525f890613b434b84b4a4bb04fc08181bd03124502000c7ed202600041e542bb812a0aec06b525b832a3e7e0f08f9f0239496601c83ef2025495e04680bca4ab05f40c08c20a4a70a7415180fb015d0b66026806b05b20bfa928c3190292046a927d013249b1dfc08e524b81e6023c0695249807e00ec15152458116028a921c39f0e6d48fe3ab877b0241475607b82c105fd473e00f806b015d46e604780d69a3717bc8ea4d13825640cc271476582fe1d92682c15324911d96073808b0352028c3b281e099c30ce44db4bbf8c263d1a488c023015d22860a0812a913f008c09140c7818e119244ec89f11420212184c89b113a021208bc11706120c8a3aec25106851b961c287368b1f1a6438d44d58c361a847e24057808e015c66644ad8eba138a02cc7ed1035015e5df804b00923424671858b0b1e12b402b86e30dca13448e74057977e0124671804b1a12163c25691cb00ae461c689405789aa15a40248ce3237233e45df804b1a12163c25691cb0b16346c02c80570d76168c406881b2486491409b44d58092338c8dc8cf9177e012c684858f095a472c2c58d1b1f46338426a8d130d76244491f831b024632ea0fdc1fb062513560248ce3177e012c684858f095a472c8c344ad809634240248ce30b16346c2c78bbf0cea1a5c34e91b91f4633e467084ad1a2646542528d0509aa32ea4c4c60f0af512b634e869713121aec6828911095a0c6c65d518782b2461a924c1090245491e292817aa48b015402c815909d2344a921c04b1a12015402c84bb09a2139468949898d7615ac4c4490d89c60ef43f7881a89ab0c6c2b5890c89a7134c26a8682a48304240a98136a47f054c0ab8cbb063633e291ec1f3041d48ee34d904ca47303ec0564a958d1e1a3454a523784263e8c125859286b70c3c135835aa46b056c09152338b2e42dc2c852318b02092c2bd522f8c2a0a8a8f4c68923d148b636486d30d0548ae027804d03b948a67ed886706c53f6e3408fda90cf17a4135826d10cd46b60b091aca44f1aa47e251dfa3be21a238ac6930e29489631385ab0ca5488e3ba8796a13b3fdc28d909c8cb7431438f46598cb6175c32c522182aa04d290fc7031f523e7290ec63505f9486e18286ab0ebd48660ab8138a42f42a436052159102212c3204fdb9fb6145a909c48b09ad440e1229102a4230f7c35b84d6a0af1a9c82b520f8c1e0a82906c59b0d79482e18b856ea41314cc7a75207876e15b2448c7e311223f12902c411068d3d8634e8f608f7f03a417180a320521efa901d1e70d7948067e285cf06a1215e35f884110ad21ee314887aa3ff3f943db51fda2b63f128fdc1ed0abd47e6182875ea3ef10041e351f58b4e1ba28f9c7391e8d475630d86a10b3647547e250d18d0246fc8688360a3c7478c44651f1890a1442548c5f123e2147c29091f30e0a1a3c54851f38a42147c1bb8a91952614a454851f1a1fe2a3a8f7c67b06c121562bc84b4907720ec42a516ba2d6222a8f6c59b0ade47ae8f386bea3d3166c2b651e7907621aa8f2cf511f89478e4258642a3c319e437451df9ea21c7a8eec68f06d61c128edc8530e3d476620b8512a3af0f1425b51d590a619028e9c18d037245e28e8c31b040944fe1f08f91227d473e0ab86d90d9e473609b91cb8222043c34151c9811e03cc05680af0fc2034c8e3c40d0c724462008c0110012113c05f91c58796470e3fe8776a38318cc168510d8206047a224d10d0b81110e22485db088510fe21f84390bd51e8e07787a308e946fe187826b06c11e063ec8780a37b0f941d6811d23360ee28ddc60f0af946e60ab824306911ed610e83d10ffa1ed28dbc03301d61d3a8dac0e70066011c08187570ef646ba8d9c2510dc3059437051b18bba17a422251af832204728d6c6dd069946ae082817d023946a610083bca34f0eb41dc446780f202ba230c46108cd378e02580471bc5464e31787368f4b464c3d2513380fe44ca007c129001e086a8d2c24f0dd5468e31a9068a34319bc33c84b2a33f18dc1cf8734a33b175c2f08444a233185488c51758a1245d28cdc7f30f053d0e31f8f42a333176c2f4829ca32f08d401b80470286404a8cac49509421a0a8c9c7ab04394646081811ca28304748a08858a31f092c0148f99231b15dc109518b847e089a8c4c5790b811dae032806100ce08143d487810ed6046c00480a2a3070194030800b001e460a8c3c4d1026d1b863708348a30b13bc09b5183814644d408e5181820a061408e517f8eea20d28bec6b709b545ee3d48780a2f3022405f80a522ef40a43b84795820e05dc09587890f2945d604580a30ec705dc3c887628fc3023c07980d48e433d447b787208cd71bd4332884f0fc2223439046658cca19ac8b9cfc522e33d741a8516f9fd644fa7a6c0411e9945b624584daa2d7210435f51698a6e436a8b3c5c31f89459681b856ca2c7038c0708e06a2c3023405f447781de0394667447388e6018423b515d80f645728afc67b0d02136a8aec0790695456e420888aa2b307c4102515786da26ca8aad15506ce0da44d6515594e60dcc4e05153858203dc17b5151804e02b28a7c377135943761b090dd06b945362ff8708a29709841af51499f721c228a3c0f90169))) (q (q (ReplayFast.packedGroup 6 0x3a6494083f301ba03bc2718f4d1c0a055496742a581ba0a92432cc7324da02740808d4d25b2119c96982a5a5023a6213fc165253902e62018854813b02e47298d4d04fe16246de809d1c0a0eac74d92a5054a04fc023803508ce0404809877f1036047c18d8e8509d2081635c8344813b353413f85891b7a02e4729886518e6067c74e809d062608142a88e9a840b3a6406e813f008e00d4233810107e6404c3bf811f06363a148d68ea2813b353405c827f0b1236f44328c73027e011c729803508ce04040b181611d363a1418d811f0efe1e9c04e820522b2004c739918f0b163a5a8c7c3e923510276233809d20260a961f98e9885370a6c2ee82a490cb04fc72984670202008c010802924ee03e4056816110ca09bc742825d0636047c3bf87a722b24b2a2c4c02102fa06147028c7302aa49da13fc07d07c60ff420184011d2e3a6474d8e95029609fc6de910d257909fe2018e9b0296100474a83fd1d2e0eb474c83e300fa040401184c50b121fd43c292af04fe112c227918ea21b00d4233802317b60614639927f015e339c21092b68173353401a8467004600845ed80b91b7a443496b8e0502aa4b6c8de8185031231cc74e927701f249fc05792c707fa339c2108e991d2a3a5c95bc0e5252146f66a680b91b7a4b6c96c92d71c0a055488684670202008c00c92d1249e3a5406e8f831d2e3a648de80eb08424ada96dc14b25a54b5e96b8e98a5b3012c0248e970b1639ca96bcd4d254703bc0be814702023e7c0d78e9ea21b4b448868e9481734b4474a80b9221b0fb474c412d8f3a078205cc3ab01723a5c9688e9507fa35340148e9b25b215a410792d71d0a4a8c2ba856907fa04fc023803508ce0404011802b17b64b6c1df87e90fd61fcc3c288170eae1e0c88692dd050e02bc89f84bb025a0ce427252dda4da31ca96dc023084202bc96e52a3827e011c01a84670202008406e874f00d2404c9278785103e1fcc3bf83bf221a4b7c702819118e64a8c094833909d14b5e2b483fd027e011c01a84670202008496b8069249e1fcc1df842125b64af496fc07924ee4b7663984291d314b6e09f8467004600647c180af02c231cc8da8e04a5b300a410952d7803203747c1816125ab4a9470252d1805215e205ccd4d005246341d58e9b01723a542bcc579042549b60758e988173131409f8047006a119c080802300520eb41098569077a1fa43f587f50f0a02e43ab51a9898a011c233810100461de43bf87f50f0a404c05cc3cb04fe037422580b9231f069c95c518d87d24b4a3ecc4c71d3d162609f804708ce008c2008e991d2a46dc9368c7288cf119c742823d1d4208d4729822f1ce62f6c3ec8589231d3d967b2812890ab058c93b47d98042006401480231fe6119c742823d1d4208d47298229042646342bc83ab09691b86143843f015d119e3708ea1046e394c0148229041e084c30782311ce6089c12e82a12112008c23383428dc3008400c802900463fcc1148bdb235235343ec8e970b1639cc1158e530dc2084c8c68854a3530574968869706911f6601080190052008c7f987d91b7a08a408a86e11d36131496a8e95096a46348d48e52a5ab08a43708e9b022a008400c802900463fcc033806302020d1435c869709ca12cc40b877b023a46ac9638e04a5a70eac74d52d182ba3e643668348a3530eb403384c5079e1fdc3bd87eb235149d61e7927507794b3e6de92cd89863a7a965c2271ce546a6033806323524432964c18525654b1e0c28c73258b03e421dc43b015d4b0e9618c728fb308a43ec88511d094b0e21092c181f202ba3eccbdb045e08d411e8e731ca63a842c487d923954afe2608e9ea57b05f470252bb81f202b295cc0d519cd4ade0578c72a2ff03942288509017e45fc2a552b581d610a405252b38116029292dc1470366496a958c6b524e54abe1f383ca8f3f05040d4879f025545e606f842908a245e2956c3ff01094aae8e58134a5530fec1f043ab87563a7a951cbdb034e06c48e48ce6a4b7040c92d43aba5464a7c70281af07563a7424f8d4d1d3203bc0be81051f3d4a9e04780f3015d0eae94f8e0507564a960778e9887574a9494f8e05035e4a8c1d581e0a54b4a7c0c18e0487574a7c702818307563a6294cc24b1f050eae3ce877b09d64a7c70281af254613dc1d58e95094646ac6a643ab8f421fe43ce87eb07da109c3d183b92532112c1d583e11d2d4a6e81487eb25354a8e94f8e0509d613ec0a381411a9a36f4466c109026d232e46688cb01094a8631a8734a53f1554751529d84a20d3294dc42d03320ee400680a4862700640108084803f07dc1894017802e007c042529987ce113423a47818f02048294bc0470352077a94ac3b1078d4a4e09186971f314a4602583ad21614a3e1d7928d87c24a2e3188592a357051c8d540918122024c2f5481d89d220741a052898af20f1a943c451036a02fa91ec23f24794a1622780bea50706e48b0524f806a493a940c03502960fcc927527f8396472293ec3ad079949ee29787178d361c5a4cfc99f134614ec4d4527981e602b293bc03b01f2021293ac7eb0fed49ce31a8736a4e30e7c113526f88b611742f5526d87c601f43f491a7084202ba13fc4c50255046e082831b023509de13b85c904fd462620091888fb315dc7d1433f8eb21f6419f526b8282) (ReplayFast.packedGroup 6 0x46c3bc87f51d3e0f44025801900f6008c225845319ce0c4c06a43bf800236f40848d4d17b606148e48c7284430efc74280b9000236f40848d4d00320404370824b1ca60c6c08f80190dc2092c72980011b7a04246a683bf1d0a0c6c1108ce700f6008c025831301aa034c31c844b0792020c01587790efe1fd43d383cb24c20eb42b48e95211e0f1a370c3bf0442339c00c807b0046012c18980d501a618e4225821904a60f443fb877b0dc200046de81091a9a06148d68c728dc302e40008dbd02123534080811c877f08846738023003201ec025831301a60a9c06a844b08ce092472981f10f690c4e05c80011b7a04246a684670202072c702817d25aa493a110c86507a200046de804b017204246a6803508ce1fd492c874e817300046de81090171000696992cd0001081e215819f0027022400940218c1a3d82009c0df0149000674c8001027e050c0a28d4d1d0a3a6c5ed86cf06890006023846702020c4c6a6810b021a16240098001004204ac3c5878f013a207c74a84a30dc1008600c807b0046069c0dc92b88003004c1898d4d021604342c48047003201ec233810100462f6c22580211d2a1f64095878b0f0a1dd48098001236e4a0c01b8e9718e602b40578ce71ca6117422d843d050e17aa010c013008e119c080809d0f160efc095401386263534085810d0b12006403d84670202008c5ed80eb01ca31cc67391c9015a4a9c0d38e9f04de1854210812b0f1a1e1c3c787a90fd61f940108e73047e091471c8e531d42097406b844b0a923a7421d8e950ad60eec0098206804304045ed80e519ce03ac63983131a9a008470291c9034e04ac3c787e5103e1e343d981cf1d263a7c085810d0b120cbc110844b0a923a7424f86e189c63a6a110c01900f6119c8dc82a704410c4e0108e05003201ec233810106261b8407580e518e6339c3f091b9034e073c153812b1d261e343c387b30ef641e4739832f04411fbe22692ae8dc3011c3f787870f161dec01a84672026006408083f50dc10c4e01a80470032119c080889706261fbc809878707ea1dec370cea104960944450431381ca339c0758c7300c2225c3d387ed0896006403d810100460efc09587870f1e1dec3f28e9f0a923a7421d8e95062641e47394313803201ec01180ad04de112c5ed83131ca61b8422e927d1d2d0c4e00c807b08ce008c0f89159040e3a142b583128a9314242a451ad803201ec0118bdb031202b43708e9ca2b30c6c8ac826f015941e600c8101048608fc450ce851ca60c6c08f48978f161fbe42c87d9834e008470280190db301fc03d81ee8627094475040218282011c08081a911421e2c3c2879b004205040f1409d80720fb48094021803201ec233802302fa05fc6a68c73021604340108e9500723a6407785892025006674c83131c0a02740848dbd021a042c2338101004603bc2c486d918e61f6401c8e950fde03cc00c8e9b00424b343cf4021830610ec74e4019804200640af92ac8fdf1f6401c8e950626381404e81091b7a06a42548e9d0306075444b47d980560274085810d0b120c4c70280ef021236f40a081a9008e119c08080290e9e1dbc3c28129025612ec3ec8e970fde339c8b0925708960a9c1f0822701020d0c83c47ef813a04246de83131c0a0504023810b021a162407784670e9e1f6474b86d918e6008400c80f30fde3a6c0af918f87f602123f7c10108ce02740848dbd06263814085810d0b12050402380ef0e9e06a43c2918e8fb302740848dbd02020c4c702814103521e143ec812a8b130fd41f38ea10b123a5a36cc17f006603bc0a092968b132f6c1f683f31d2a1fbc74d4313813a0434085802117b6056c74c8589062649dc63986d907ea0fb41f983e71d423a5474d8e970fdf12842c386828db304246de80f519ce06e4045803301ba011c23387ef1d2e113c94286d90ee63a743ad8145093e3a6a3f7c1091b7a06e4019804708ce040401587ef1d3605143a7876f0f0a4584095844b09760f823f7c1091b7a3a7c22886d9093e3a7236cc42b23a51b3e36786d91f3116262c4929f1d3516261f1809d021236f41df92cd021236f40a281011a250efe0de8e9e813b027474c42a5837e4a1204ed1ad24da0a9404e8ea107563a6c1fb80b91a9a00d4233802300522f6c3f78589030a062403e8c731d3a4b0493f843b0842339c74a80450eae1fac1df47ef854a46b40aa926d013a3a841d58e9b07ee02e46a684670202008c0108019249e047402580450006001c3bf8e9719ce1da43f780f5010a0fe474a92b525860ee28d6d1ad1a9949b693682a4a5474afc74b526d97b63a6407780eb01ca3814639927f19cd49660728e98a37b1aec27451ad9c0a4a8c74c51a9884211d2817c11d205e13923fec7fd00d1469e0d381ee854b36f404e8ea107563a6c1fb80b91a9a119c74c92cd05490efe1df85690ad6084c72942a5808e00d45ed84e3095a205407580e50f0a0a928c7d2cd025521962298e9e854b31cc42c8ce7034e472205cd2db1a9902766a6802110ca02740a3814b1c0a02e474d409da5a64b6404e8d4d08ce040400c811d0ef21dfc3d587ef054a46a4210918f1d2a0fbc92c91a707723a5c0098f830b1639cc10f92d502aa058483c51a99a9a027496c886512220a9623381010549463e080811d0f06207c96c84670042)) (q (ReplayFast.packedGroup 6 0x4bde133839906bd49661cc9258a5eb06e468a52f38c4a213a3d8c05100a6165a3c5c5e9053d086e10d87b10f154bc64048474922301e448844e588d613928f6c8310a9519a62fa82030b3647b42b7866910854bbe2358640907720ec32052ed8c5e1acc2c952eb8bb617a415152e9807e00ec14d52e78432164a5c4c5f30bde2e22972c40d088944963529124a5c706d470952e18d6e411a96fc0bb0a7a33da96ec0a10c0209ea96dc07f00f20bda96ccd69190e064471352d79c1606f46cb52d58c02213a969c24d05ed4b460ce819f1c4d4b3e1d8841e836706cc70d8d99038a33420d9c1b31b9a06d466052cd9c3606f46cc48238c3a208a965cf8700f643aa963c26706bd4b0e4338fdb06c14afe28885130d0217a41b052bd86c6178c2f487370cf2145a95ccd51030a31da95bc6b109b54abe70c817f18fd47b62f791eca55b02440574bdb8ede2f6a952c40d20094a8e07d80b4a51f175c2f0844084a7094c1b05287a51e4a1a94fc5a725371abc2c9529780d2203c23a529180fa02040f7528f8312060c699528d8b324a260ff857ca50f38240be8d50a50b357493ec18518fd0f7602983dd005d49e62f08516a4db056409a4ba781fa07ba5cdcbaf173614d45d352658142464a931c30f06c5496606881d8a4631604918820ea4670bb47de50058c724012913c26707320d8a904c40d0c0e41ac80a8444a16b415c23f8537216a22228ffc109026947a62fb868d0add1246248841b0a29479e01780531d2d478e2f7859b207e212c83c84270c81406e382901920350a763048261053947762cd91d3a2d613528e8c61b0bde13542cd91e2a37b095c7d34f5b8bf2158c101825706e63f943db8f5aa37318b412e82ed0c120b447d1829ca36b097430485eaa35f0ff41f051ad8d22166c8c14ff98c12105c7fc519385ba095c8ff827a90af215c3215191804a097c929518d8bf61a442cd918323ce449a635c0a106e631aa8c5c393230646268ad84d4a18b43147e25123a3ba4064891518386721a9435f481d82a2207283dc6fd20f53a562f88e949d2717c47494f9f828e3e7a16cc3e5252101be03782d890df102443748918d52224216bc1b905ad1e7e083879e854b0394152517f811a45fa11fc6a1047d458e073929a802303940085159828246d2884c109221119962e586649d330c2c74c4e978c5e3a5a8abc61b244d2e661f48b988fb30fdc3ec411b8292046a8a7c0e5250d44761fc928e8ecb05043b2510d828e46ba883c23523a10d9e1b39156a1b30dd48a74579849615e2860c24b231142062009288a0f317bc8f4502f81ca458a23bc0f108ed40862f891069f5f1a547d74859827e21625d2c0f31749134e3a084d287571d0c1d55015811e49e202bc04500ad3d9607991b89ec31acc8c94ea18c2248224c7c3f9218117662ec898e842300fc1084891871622447d94e9984b20e2c1a84e978d6648ca0d9c1b1036633da74ad0d9244d3a4e86292269d0b0bb488e458f8d5a163a2e4c5c30b9245ca739c24d204138e6319859499cf093c2e047d190be1f441984bdb87e603c43a7457f8d3a15fa5d2c08f0fc218e4069405989822e6402c84e29733130422683ca9727011c0a2875a95c71a542be4a4f8c560bfa15dc0f701ae0aec840426984d20b2c84048a18c56195444bc5db08c92196082814b031204723f2c6090ca91f660a891bc800f00e43f3875b000e0ee23b5d1830ed51ed63e187a08f1f07cc8c5473b8c56103430385ea8dc317f4204851b085d163e39d8fb48b1303dc43644e5880e10ba269c6932099133e85983052029119e26c86b1099e135a1e8c3d114b2293c29a8a6087a30f445c9853d17490f462a1853917310efe0ad81ee875718147a342d7a506041c7b242cf85ae178c16743138c16163a129c5dd0e3508861108440849317c48ee423f8d0e196a110c615015a110a05cc6790a29006609f919080034b4c18982212546088425d80b9000236f40848d4d006a006403f807b0106119c080802b07c2112c11f824919ce0114046924f0eb605f43b98e05234e02fa124c23f003202e40008dbd0212353423381010492047492787830092207c73984e90486091474286bb1d4109260008dbd021235340be83bf0396381211fc019044212ec0008dbd00fe3a6407780e51c0a339c0e58138844302e40008dbd0212353400c810106260884750824b04a20eac7298e851d360c6c931811e8443088474a823f07563a6c18980b9000236f40848d4d0202499211fc0011b7a04246a6801900f6008c0c481851d3a10ec6394221800236f408483b707a208fc92f8220847f00046de83d102620eac74d81091a9a0c4c05c80350032119c0808249047e3a1473986bb00921392110c0011b7a2f6c1108e97021e0f4426983ab1d3604246a680191ca615ac12982431d0a1aec18d869d15c5139681784e5077e206c67392592025094e2cc8019068a094a1e8c3ab000236f408483b70b32088474b81110032020c01583d10b124a3433784b48b130eac74d80011b7a04246a68019048608fc7428e530d760c6c56d43d1800236f45ed86af0d2e472a189c0011b7a044408785891d3108868c680b9000236f40848d4d003201ec011822102fa06247028e9d258e3a548868e98844300046de81091a9a00641108e7304863a1411f8e530172) (ReplayFast.packedGroup 6 0x1b0c1fa83f10dc10ace1f783f30dc10a8e13086090c76253c4a585251ee62d54151828d24f90a8e20381ff04de3a2c14f8233013610d421983ed1ef90806100852916d508061bb83050dde253c4a5852d17c63b4c1518323064204640ff802116e617dc10084cf08fe2d842758edb07e612b407580f118fe0a3474542a38a5a1bbc3e387cb0ebe21fc23f90b316c217dc8498b72853b2b4c1bb830526ee1ae41a2868727122c647a593911d862a0c14e852d168d0a76130860906ee3b0c5f086ef0dfa25444a684210bfa1c2c440887f0f960c840ff8525053a494c151919116d60bb41798023011e02447d28aaf1a2633bc73b82b325e62d529c8c5ff06ee0c147a591051d86220443f88010f960c840ff82030a5a14945b98b4716d61a74301858101420edc8984f4b92a2253428c851f1e962daa9c4c3332712275a9c7c52523e14e269c48525271b05bc5b5538b8812101c5b58f7316a944c628e9130a71305bc8f88b6aa70f0edc08a84b6a69b18b412e82ed269a0a829c2c53521394e0e3038656a70312c424383c690d7040c92747cf9f7e48f42c9466d8d1619b442f87cf10d60c8494686bea6ff0dac56947a584561e92968c19125a1498e1359262854b0234152517f838245fa008c3e70021481e3019206a6931a9c9a44b898be22e22893c5fb224d02e639c80b8a6fb3e0c042804d08c1133e34784cea6f701ec2e048438bf6449c1018842a6f3184c7a753118b4a42223e4c7c910d5419e3e5884106424c443614515a0ce391c6a0819f18c102e629380b90e26145433785e10e5d02e62eb85db01721cba9bbc33915a54c3e359930e9bbb049c6ee537386d626ca9b4c73f13a14d8e39c873f16ed4d8639f8b5aa197182c9855051816610741a34f7181a23dc280cd0190fbd3ec61db8599212d21ee39f887a90470ce454747df861641423eecb730b362de2285c5f310450cce3ef87dd0a160ccc7d8838b09aa0eac9b147df8a160e2c35283331f8a188426a93608fbb142c199838b0d4a3f1431084d526be4d82332c1f305a5142e33287dd0fbe149428547e3a06e1c0a3eec6650fbe47c4285c50b0fb91f7e1c586a506663f143108b5326e627223eec9cd26e62da2332c6870d162b42285c38b0d4a0ccc7d8830b0a1614243f1936886674ddc33288890fba1f7c19986890a5e0c4c53d90cb139d0cce9bb88890fba4de44d6833314d54de61b38e988667222c42087d307161a94185833906654dde3ef866526b3184c2978f4e8ccb19949ac836b06e226ca8c1c25f044d199644588410fa60e2c352830b15a2275419c868b0667460c1998331046219929abc3af078d262634e8988a627186c3204a8b8be62a2a903c627262544462cc9206a1931a7484483c50b3243242574d138c5644422bdc1451a2510c6320857b0861199644588410d821f2c1b4816922e60c84332832326ae12fc3c68858a6eb12cc25b84f7078d4dce1b89358a6e31784223536f8d16460a906c68924194db62758556a6d74d9c4ea511b8c72446a9abc1f126ad4da67d8853726b62d7a5d1c54517454d9e0b78b688fbf1f7c1a7837ea6cb120c275917ca6b31a943438fb28fbf1f7c34593588f4b07c43d28208a6c72d9429b8b5b26b7120c9ad536187562d3a9afc52b23b11f7e3ef9359a6ba4d64564535d8a5647c29adc4eb24214d660b789b2a6af1ecc10e47df86ca1a941c5830b0cca1f7c42087d30f960ce48c183230d820ccc081813f07ee12fc2719267102a1e140b4812aa6ab42bc389860516d94d4e0b78aa4a6a315045ab53498c4215043934ab18c462ac27d9c30b071617243828fb326914d3e12e82d2a69b4a9c1694ab18c422ac21ebc5ad0d6e189c1eb8590a69713842af430d8ace0c343af520f84c2483a96ec37304ae0b7496e512d867244b29a4c5c921893ece43c85cf1ede3eca28ac5150e254d1e087813a86a30d4480c870aa2cf009474b47e3a2ce17142e587e30e053a4e30d8e92a5cf18bc35992e6a68b17c43815343808200ec22345158ce61452865c36d1d3107962038641219611520f1c1e300ba07929a0d1cb02754cfe845933d9f723f5299dc25b2665480e2cd920320f14b5637a8259080e4b528b3c6ef10be2184444887f22cd4ce63509008a66f186c82b53358406449c3e68324a2e70e34311825b22e50c562b783150d7d439e0688639200a17a416a4f63a1ce17847b153338c4a101c7f252f388164bca0edc0d103b53df62368f7c910f221c44553318bc60a82997c609053d459e8b38702a65b18842a3871ea657220c87f53298bde213a993c24105f54c96105829ea64717a420d841d249200ba990c6b50d054c7e0ff8320a037096480d51ff82fa359a0a9c15323fd4c761b1867b0e6d4c6e441908a8ccb1bc433253198c463f128f2c61b0be243123f1d1e510f11f7e3ef93188ccb199433688610fc64c6644592008ccb174433251b58c5a46d298bc24105ed4c5635a8732a60b4c141b152bd873a4af2989c5a50ca94c460ff869921e5426684c812aa3f31a948fc530f8c5e1642986c6b524854c2e020803f0b014c2635a84d6a48718dc9215307812202ca982c26107054c0e71485531dfd4c061c1835ea30b140c8c251e18ce6478297fc3f50eb54bf60c28c5ea5f718e4232512b8d5644aa2bdc599076e15ea97cc3f508e9)))) (q (q (q (ReplayFast.packedGroup 6 0x12b23f1c68d0bee1f8a8bbd17701454f369118176a797041c09553c9828207829e3c08b01d2028a9e2c0f51f0d4f0e1268850a78303ac3ab53bf81de07829dec04904621d5a54ec38b15394eee5b1820314f1449e49d912711a93f3e3218fcf24014ec607a83be86a31d145bc42598616020e12c835081030204041834296fb4ec45bc46df8dbe0d1204fc09f16f94dfe58c937f16fd4ee658c838715f1005e07d801701594ede41c887f1ebd0bde03a807105ed0ba611c80ed05d14ed60aa81ee8fc71f8c2b653b3845e404a9d8caaf05ba2a0a886c00922194ebe1828330a57b18b495e53ad890613ac852c69b21494eae2048f5a98cb060c0c68c649aeb35d46aa82b1197539be7378ebb04e632929d4caa505ba29e2982d30506b9225e2eb8896a74f0dd41bc889ca2d31d047a345bf88fe45a22dec5bd0b7e0212792cf2f1a2a113c7924d0f9a1e114c7904f279e6e3c9c2278d188f3318843cc53a58c5e1acc3d85361881642d29a1c37724014af630482ed0cad4a6657b83871559250601f92988e6b0fec8c384d100560f82293c73512824af45bc8b770a4e47645a7854116b54646307820b23214af65bb852702f5250639a8b791282145c2a38417169d25064a08a34a137442426d49418e6a2de45898941245624f4914494196260e644a08af3127a2aa49618ff106ca22243a88529168217f4384851923e13d8e84d80be8e6b1cd47b1839d162549e694f860f0b4e1e3c5714f639ee628d45a78543248e2d6a39ad2790e6a14947b14735a57a28d42a193610e6a178428b52bd9ee62d3a93ccb13257a19ec34092788f2b05143ca518f8656087a38dc053231d173e2f485dd26850ae6309871a856f0ae42e782b6a7470dbc12c838d0fb7188c3ed53a1868a3b2a9cfc51b21154e761ba865aa0c71a3c831539ba202034a9ccc1ab1a014bee20692fa88d310640668468a653158c994531b81ee0bfa414c5630bee20a48305171a63621e23edc7db2732198c8b853999f8a19743ed4e9986de3a629cbc38b22ad48062f88704a35f1aa490045938b2e164c1d991aea72b0f0c25b50f38e1e43cc321539388fe14dc35385cca72308442cb92170b2549e693c8736a5df187497748778ac621da742c6091d094cee37a933aa62f03dc15f9316813f027c57c51898d42462298fc38d263d4e2e0758478a70b0d948305379872a2bba8c4d18924194dde7f88aeea63f0e4c573531b9ea23fc2977c59b25dd478e79b85551c85433641090cc9333478c85a48778bf621da1cbc3970726266254fc6210c462a7a8adcfc9108d27de350933922b64832372c6a713ed18a631486e49f6b1cfc7da52f38d522bd293ec61b0e49494e29c8ff69f671aa47d9521787fa092c2e051e98bc61cda8b5c6210a761c7a4a7c40b129d1cce1ce8732a1271a848b59338a0e72d9c2cd8b62a09b13e481bc6970dcd117e31a845ea03f186c2a286a70e3d3df607e83009e9744d400c4be38bfa14843844a4f878a110a437c51d10dd254628e90b4929f188485a494b8c3642d2437c601014221ba421c6a720111f7628f82008a2f121428b47c98a6a418a3e3c53720c51ebe3a290728f331a8438f46c38ea21c22336c73920991696241901e8b13456c82b400f8f121ebc0074471811202f2236c0f70b12293c06c4433827204cc35891ca866b0dec9bc422b86220d8a04fc09f16fe08ac9ae8b6a84572b4c1158b73013e2dfc352830506721a2c19a8ea1211200841b2859903fe1f2435f43358d720d1419c8305013e2dfc1158b730c161bcc34d89d727122c643528b470a3a14bc1898be306ca0dec3368a8308fa11fc0508b6118fe13ac05980b509660ace0118079024508ae4eb809f16fe4e2458c937715a60c141d5822a85471924048422b8d1215a43ee822b150609de1bd935884570dcc42141a58a361a1c440908a813f027c4eb416d8a72418a04fc09f023f0ddc569409f813e2de42f886870e0a21fc420811f066a166484487dc823f2d1c04f8b790d0e1484845888110961eec40085f1129e252c9c582a316aa3dcc5b582b315060de4050843508660edc238846f023e16643ee863f0afe07fc13b411f8d0e148484588830f3221fc42086a526de1af435f822b0676027425687a10efe418c29c81e702da047c0d242b38d0e1484845887f10821f2c1598335a6de2b4a159c09f0d0e16643ee860f0d3a4ddc569857d060a0ddc98f42a396f23f4430e846b09ca2a0c32083b70b3226243ee429d8ea64c6a115c6a5067a1b0c0a7814b0349080623f85351f3904668f4903721ad045e05990150126119204fc09f0a3e14845b58529168d027e9c48b190dfe0a741c182610c122b4c1bb830526ee1ae41a286870d4a08045a385fd0e16220443f88010f960c8c1908115023207fc1518b6b081208ac5b08117090613ac04f913108660edc23680ef01ca12d45aa866f0cea18ac0b584d709b60d8c7c68a3b08b60734668422b8c121a1c3779389163211fc9c2912516aa158c3158b730b4a3f0c7c641178d4a4ddc9c48b190d0e1ae41a28ad3053a1bfc1c18201168e0ddc2fe870b1102200443f8841060a1f2c191832102320a8c5b582b3022e1f4c4a7894b0f8e12b4115833502d615ea3e3c6a526ee1a1c35c834515a60a7437f838304022d1c1bb85fd242e1c2a159c6870566) (ReplayFast.packedGroup 6 0xcb4442860104de1f0438288791ea2254c49c8f730a4a09a449bc9351faa24da4a9c8a502de24aa46dc01d0cea221413785f90706099c1b0401d91b21f1c49c85f9118e007419689370a6e420c4a248d9807a010424184eb0969221603a8077118e00742fc8953065a236446d904f0b821c743a38945118e3f8428d85bf178e25542cd8971110a264a4aac96526b625ba46dc8eb1fc2146c46d85bf26b623724a9c03f00821a742c0860f11a9236601f804111b21a742c087c70c1e237a46cc5f9003a0cb4463871d00ea01dc46a904f0e8e170446c89391ee624d246cc6a1178e2634292826911b222d44b7859b12e123664c5859b132122d67ea88890ea2223442585410f8e1a1431085fd0cb6422c1b2852125d20b6c28588b48f8f00f402084850a4a12da2fcc03d008214bc25884e10d3612dc23e81f907564eb44bb801d127224ec49e86890ac6231c35086f113ee483429b8869120e47e448e45cd8a6e427200ec32d118e007428c85250a5e25fc4ca8fe112d217349ad89728b9b1a9c23f85371022173430d868d16ea26144c3401d865a231c01e804104d225cc00e898703f21a744c28995096e2dd4242861b102225fa00ec26912e60cb4463801d132a0eac4bb8b7512fe186c20490b50a3a22e200ec32d0bf215a41348973118e1a3400e904f11d223643e3897e91b309a44b986a71ee625a43108541273a243a00ec26912e6236419688c7003a01d403b8b750b82186c408897f1ee60f8486148118812146c85a432d80760104196881112c10cb6463803f00820cb4482895903f215fc34e898512c616644af895d0d0e186c2c485190a4a255c2df8d5a8b131a8401e8041096209a425b84e112aa121435e858912ad241601d804110210cb601d8041065a20462968442865b1a242b188c70d4236d427084eb065a21a443c920d12ba413c1d588d712c63d7c482432d92aa231c3788f5110223f544a98f7312ae0b2c23f90110e461d7c19689189b6b00f402084b10a321494297895712c616fc2fb8d5b92aa3f7c9ad895298bb0ce41828320978f00ec0208ca71e3a10a479c49138d36244a4c9c967209e236a4c6c97b0b3625e24c2c03f00821a74301858092ef121401e80410d3625da464c5632055231e463894c8d8717f436148c79192230401e8041233e490c3378679118e23624bbc52b096d257e2f685f70be24c2c4c1495b9a7a061462e48c9914a23240b4892a927f17c438449318c260df2494c1c10372369a492ccd9037a32f2473cdf7063a3842471c681096d2326464911311b300f402088cb8cde19e425b48c9807a010480691130cde19e4463c54f0969231689c8d9c916f08dc1f89158912b4bf469f47b78d2a4382326cc2102fe34da2c6c14d1ab515d635a916c8ad724840fc892888e324a448983391329020e2ff808288bb022406f917708e10bee4b7853712f10b2e4aa853712ad0b1e2b18fe50f6e3e9a14bc98d0a822592134c03d008213ac2584211818a14fc29c897683f31a6486540c59196231c29b88c48027004c22792f0808701240228de31b76332c02180c504d2312414b81f90c0e1834108858b1b6a37cc1658dc104e6239c1638de4859703dc99341f98086378c165860303f237940248dbb052e010c1658603042236d41348c49085223644ad82730ad637043268df2859737941658df3058e1172165c2cb052e09a462480c50086011466580491b7609142b985751bbe36d421488d904e6370407b82fa88bb0a5c1348c4911ce257c05088b685970a5c1348c49009236ec6f182110b1636d46f982c7130a257c2b582cb26ae377a14bc2691892010c0248dbb1bc61854304858b1be60a5c1658de5058e257a14bc0430c1e18546f193571bbe37946f180491b76010c304858b1be618541348c49058e10a44af4269808601246dd8de31bca117430a82970c12183c6da858b1be60b1c134898488bb011480a8cca85970fe46f284291bbd03160248dbb008a332c15f8dc10086176c6f18bc70b1637cc06291b50c0e180c108913d1b6a312413988e304d315ac0fccddf01ab0fe49ab40c59bc601246dd858b1be6011466582bf1b82482c49f4043808a332c0248dbb1bc6010c07b8de501aa0b2416580c51bb6162c6f986551ec20b1c5798993072a232206ac0451996010c6f280f3189203dc6e0807b009236ec6f182270f1e07e42c6858b1b6a0a7c6f9865504e60b1c4734043808a332c0248dbb1bc62f1c02180d524de07e41348226858f441c31f8dc084d3378c0248dbb0b1637cc5e380451996010c06a845d1bca09046e086550c7e24fa06ac0d7012a025c7c94043808a332c0248dbb1bc62f1c16382bf05920b2c134926f1b82376c2f580d50b1637cc90586551bc60ecc0218895044a3d84492802f13260e2c49892618622489a905c63f1bc9441e31d80491b76011466582bf04824c6a849d10722f6046a3d9c6f70dfa0dfa3d4c283210d087e2cd861b0bee1a84804888d047e424c81f920a84370a341c140618986041c0de857a80bf07c4030805f0f661ea441b821f24c20ce42d14129843604a29eed1ab0ef61e740f1510da0521dec88680a4a7b703b40f453d9820a493a99ac69126694f5e2158012a7ab041c2bd4f9584a23e529e9c7450ca521ae09f886aa7a312ec90c43bf81f20efa9e7c145098a)) (q (ReplayFast.packedGroup 6 0x48ec4784269803a0eac47c859b006223f405c88f5007614747a3852f0c26328405088ce84b30eac12c856316ea17bc30f8031132e02e44bf86f31172095491d8f4724f62584309836508124994474425984aa00c4452923b129a02e403a807703f20eac2e08255003a01c449c8933127a0bfc28e859b1e8e14bc75b861305ba235212ac0310e722532018c6e30062096449e86230de2095446a825705ba07e449d801d00e201d417f803f1202080c72d82691ca60dcc452426986ca1c3c13442558dc600c412c801d00e201d417f8623007600fc30992e91fb20a7c1b2892b04aa224448a403180620eac4a242c7807a00fc18b83191a950aa601e803f1cc20c746b0427d860e45ca134c1f904de007401d803f00820bdc480893b0bf6080c1638e531cb6319c72a84050e22109482942598062251210fc01d00e200ec01f80750c2a098417f829e84230e343ed40318076010410f8443007a010410f84b109c200c410887c711b2096482e827d0c3600fc4b086870b1227dc2cc857f12b1087e018852d1265084601886970d3a0844296849d12c236d44ac421184221a7434b8685006209f401e803b007e0104258826909c2087c900836504b20aa44b0890f0b9e3d7c91788e885531a744fb890512b1096601d804108860b2a10fc27d10fe21e44208f51043e1a8490682fb2671087e13e861b12e6415c4bf42118d3a1a5c018827d007a01042928f73096209a4270821f10f208447a882de843f01d431d80770d2e1a742e08685007a00ec01f9201268a087c9a181a303421edc485421f8a5222aa018c27d00e601c403a80770062096434286970d3a4d149cf85190a4209a44588f73113a22b445788b31172150410f4259806209f42f8861b0f8e0aa44088259268a148445842598d0e1a344bf897920ba0964458851911be0de438442a98f8e23644b5939f0d1e241a018c8791ea200c4342846e806321e47a88881109609f42f8861b007e0104018857f0d3a4c2c2cc88d90f8e183c32182e105ba108c46e4031806221e47a882a908df23643e382e11fe22474211c27d1fe2186c3e042e184fa186c00e88f3102223d2154c8791ea22204425903f04fa17c430d86f1003a1a5c476890b121e166c83c84d50c86190421182a9265100c643c8f51007a010441484710d3a21ac01885251ee612c413484e104220b7e4b98fd512d1084643c8f5110fe210413e871d00e601c403a80770d424ce49068210806321fc4208881109609f42f8861b0c76007401888f512fe224c37f898d0d4212ec32186410d7a1afc16f82e108de0544256486b905211c434e886b10f23d4443f884104fa00747f888f7235a23ea435c27d0c3620447f0891d26b6246a238c8791ea209f430d801d11b211c237fc8791ea209f430d801d0dfd20a643c8f5104fa186c00e803d00821a5c92f84718f8e11c437fc8f512d63fc43e0447190f23d4413e861b003a20444798ff1123909f613e801d11f211c44b888d904d21a7428c898321ae21e47a88ff1124511c600e827d11f2188c44c86f10d4e20444bd87c71ee61a744b38983116a101c7ea88e510ee223213ec985118e226400e827d11da233c47b8203003a233c47686ff007600fc44d838318d509f6463827d11c22344238906110f23d447f888d284fb09f44358f5f10f23d447f8892084fb01cc038807500ee4e9c12b862311321bc4039807100ea01dc8308829110240fc13e80a1084a15c444e427da0c221e47a88ff111021eec44c82570bfa09f410188fe918f22642fe88c70dc6235c891890091af182446b83652492098449548d791ae1b8c31188c7113217f486286a10d4e1aa448e8927007a010492f48d78d1a1a3c43548c7803a23bc1c989149183261449d47db84b61f6a44cc93d126614b482d486b930a242a3dbd04918311b8e00e88ee8cb70c1446446018c360e5474a43018c36190a12cc03f00821eda062c38b06de096200ec0c5003a0cb4180456b8a5e417200ec01d0d2e010401e925f118e00fc490856b123a008482189191246186c408860086030314180893b003a0104821893c8603007434b803f00820c0432d898b21c223aa32dc65b12750c0631d88c70d52010400e803d24be01c403a826f060225143718fc7272e0e5449b892b1f7a2302371c8890ea23d7c480465b918e186c00e8697008200f492f803f0042160430788dd11ae20443e388de852f011c4354211852e25ba062c0c5042117e635785ab0dc5084600e88c7007a010492f869720ba1bb43e385190a5a14bc33c90d7130225d44b18409216a186c44c8990818b007401e804124be1a5c2fc865b20ba1bb43e385190a5e11f434088c70d5221e406290cd127103164638879018a084429b893884233dbc46389751d32489c49740c58e3a01cc038807500ee0314108854512d5196e00e8697008200f492f88791ea2231c48e865b124622ee35788998b56221634b84f90e8a1b8a3e0cfd51236415c7b9891e8bf3007434b8041007a497c43c8f51118e17e4469891d209e248c32dc61b20ae18063e3891e8bf3231c3548041003a00f443f85630de22404182869110c211f4376447186ee22621a4c61b0be2196a196c1f912750076442801d0c02244c34e85f91316080c19688bb014201cc01d803f00ea0d242388c688c03236c463801d0d0a) (ReplayFast.packedGroup 6 0x212495c1570865249e3118f5a842b07dc10a492381aa0d32490c99f0a7e151c4f4491f8a6e14ec4f3491d872626c23e6c9c3071626ea12ac2550f9a15c22d2c6b10b49139e26184e6923700e401b803318d90cc635483308f9f1abc2d387ce904b196c41249198d1e0dac7d9427d86d209f248ac51f2725036e06d80d9004a01ec113491380f20d0a1aec31106b9243e6b5831b1cc9242e19c86a50d81241e7f38226920b0324175934e920309748c148ff831a45d2273c14509ce40cc03848fd81d64b2247dc361237e0c4446948f99ea24ce247bc4090c36415c4cc888c88734c7c54e8a968253176c2f0843901224b0205ec107037205da007c741215d002e3078ae2801308b40078773017a0024005812891eb114406048f3871a44ea478c4090a3a1432264c6af09910cfe0a8833e91df1ce451c48ed881242d23d7c6b109de1eba46bc5fd11ad23ae10588e98ba612ba472c69709f21cf435686e691c30e747fd48df8c121d14741801b2095237637592d30cb1236e0f581ed010923662f9846b0861132e2a28127099623622e6c68f0b9923662a28f7491af00cc01c84090a3610d22dec51f0e123ea4100401b803616f238dc01b0e35235600d937c91a7006c68948d180364b0a1eec01b07b9233e00d9228918f006c8f348c1803639ca433c01b10cd22e600d90d2916b006c86848b380363f6a458c01b22dd22be00d907a8a03006c28048ad8036409a455c01b1fd5103e00d840e914b006c7f9489d80363e2244dc01b1f0500be00d802e810b006c04248998a362732449c68d1e911b8e9b786e310d121de37c932090d7006c33f8311061e0984689484f8ac61a44182885e907b19e433e8673268120a60f5906e8f6f187c3db47db81ce4432062c5ff01891f262f792ee8f8f18249a645fb8bf64cd20fcc46b03f1164e2f085928f831a3c9a140c7881a031a314c6890c51137e08284de803b1ab400e4043808e010a3dbc5f52325133e37784ce8cd31a2c33447598d16462a399c68924051bfe2ed93228dc71a2c8fc46bd8d164492328c6a123a518a635091dc89cb1d1432c42d980720b62037c05100dd00c62f984e4800f006c201824f204d000e21480070ece0294001800d00611096212837906ee29aa312d1712115181e1bd83128ba7006c1e284891fe6103c05484468b9f10a462f45ada67220f483c4589890613b4170457f8a42422a2b5d08f08c22e948ce456985da4052285d389146d07c60f89092852b0a54142926e89bf061c928449d82fa046a246c27503164f1a238c08f258111be284818d08562772234c4c70f3d115e0d4812a884b43644d943cb8eea1fb405f800d0795108e1d683e507790f7e01980eb0eb10e1e0da81e0869b120c3589040865b034431c839921550c2600d86390d6e0f7c2cb8f7108d208947f5848d0262137a17fc5410a8e2942170c69709650b7e01a8033182d0aae23f85350a3e487a04dca2f146a1874515840708d617cc16f8a3b0de215047ea888d100a212c17086af03ca18cc50782ab0ba64ca404d8a3285c328d451585f308d6187451d8fd5111a212c32085991002101c51b874725de28cc3058699212e10c41db842f0a320c4c170837b141a02844cd42e194464e2450c42df945e1ce439e8a39146e1a1c3e4938f14610aae5078a2304b61bd451a8a2b0be6101c30e8a3b074e15047ea838d111a2ffc427409b8be611ac20386950c3a1cf451d86f10a823f5444688890d5e0794400880510961d442eb85e30a16174c21882db05ba213c04d8a0d0cbe0a841bd8365240228e2154c51f1335079630e884b100a11ac0f2427990821f4c352833926de0cc410fc59925cd07e6203861d08a901de7b98a2c80eb1ac434b904480e717d412b82dd04f101c60a2812a8083184c14d82a103ea084a01fc01b009e40d201ec185023500ee30386270b5a194a018c03908520fb4858401d8e7a1cca00dc01d003601d40fc80310b3209a2018c073127a1b8c018890100ee187c4a289330d1e17c401d88d506ea0b747e7403b803a01c403a807305fe01dc10f82a8806300c449a86e305c20b7c23585f3120200f401f80410dde1a3c15587050e0600ec2168e67063a35da01dc03d007600fc613831d18dd0aae23585f30c4a101c0fc888110f2201442586450c821664155845707924c3a155c46b0be6007400d807505560abc999822717a90bde16e91bc85971a3c9a240318062253416582c712850b2e16f801d11de0b8418482cb05b60b742f889010d1600ec01f88d505360bdc1b2860f0e0a24ec43f859b10824dbc48a430985c2240403b801d128a23bc49589150be20c1e1c3912285f733c41578e7885c301cc49e42cb80e624f416382df120200744a188ef0be21a3c00e801b00ea187c113891506721a9442b859925d90b1e356873d1a610aa61bf92e880e72404018894d00ea01cc163834d05be23044a182cb0b3215a4170892b0552194432582f711aa4edc89342f7807600fc82f42a985961664154891520c242a49b742e18d660b82165c6b3003a006c03a82ca85c317dc00e88ef0c52448a16fc07712890b2e1139046858f01d400e801b044e4162154c2c7055109a611392ec84b324c438942558d22445a0fcc031129901de2b5832d04aa07e400e807300e201d403b825911f60c241d585c104d2))) (q (q (ReplayFast.packedGroup 6 0x48543ed41f183e234ea3edc68f24010c7672e8d59063a3afa3b5c035007200cc61243418d3a082c25b93a511490b7e1a082de813b344c68e81431a69000e1f68003013a314a2cecc591c6e367c47f8e34813b246c6548cb3008e02743ad8d831016109c23a434ba3c6390462d88ff1b41039e650834b116e1dac07381e90f3a1e843bd811b1a46342466f434181da302216fcc0901e203a462d427392e2380c65e82730c7e316c70a8da101d20d042ce8296800b32841fa8005131632c40018c04800b303416f80051a550b7e84987da840f037c16f82071c8a385411e8c7085bf0b7c69d4c19806a00dc0198c1884e737fc70e8e0d1a860c6c1394cd79b2e32fe0d48ba50c7e356a655ca0f05ba28320fdd2ed03f63dfa5d2c1a9035e37ca4cac1bd1b4125c67018cbd1c0e32fc62848e38cea238a0d8cba512e231ac65581b1036a37924b8c97119ad1f86079808f132a1f826cbc1a9035e37926c1c1bd1c6d35f645585ea813b011c0a1809d106a35f401c8427252d35f671b8e350a12152a04ec143013a465c6fd4d7b80f61704359862f0b2e1a741da4121803204826bcc3b521c242fa63ecc7d197907c67008e1503e237f2667cccf1c1245fc7054c7d9c66380c63e8c709aef18ec04d4c6b81da31aa65eccbd1a7529465288c6a9ab706bc6e04c35835e3732090cc35024132860a38ca09aa304147cf4d4f8df21cac4cbc3530d0525e64bc8e3b1b4234ec4cb8e4492f318fc4bc4a5181e229426a5c24f1385337e6bb863f1af1331e69d849f1c8125e64bc83e71c7d32fe0758cc6842b08543414235846a08f472c4cbd9a6618fc6a14c7d92f218fc66343419c0634ec6fe831b068122de6e48d591dae3b3472e88b718f931be1d983e081cf05346d88d4918de399c73580470206039c1f8823d249d31c671982971b4104b606a83af227d019e033806301de08d411e8e6d1b6e39a46388cdf22c606c40964cb39866000c6cf4ca998be000c71a405180a209040424c359a9636b418e8dc491cf239c18c831b1bf10b7e61a8d3f05be32a468e8c171a6a32cc6a14c3581ca03bc6544c0d806a0a5c3ed831b1b96330461d93d7008a40b23edc297006a30d465f8db3085601143ed8756840f037c10380190efe1da465e8c0d1c32314c9eb8cd0997b392466d93d718c5081e06f82071979352e18c831b1b5d34e60a4814b1db934ae01a923e8b1b254c2c64d258112453a689c149028e04fc6cc4d0987e2465a4c0c3ed077913f63bf876925910d2e6a78eaf1d4e3a244c08dbe84870594121889d09fa0d2a49ac04d126933a606e80df009a02124c1cca1183e309460a8c2f180a08f401c83f1008e260a4c0c23d130131d663a8f3907d63c8263ac3f507ce3ca2606c3f5047a0a5a604cc0901ce03bc63a4c0998a203ac70340df981a037c07580e51811037e62d80df19ad303607380ef01c23032291c5090a450f0645284b702260f02663ce071c1a365c1fa829692e336840e28e42840f011401a8c331b5236946cc8207029225c2659d3d707ea011c0a1823d205932ae6638d0b24b63432650c14d0282347a648c04d01e60212636cd511a9e32ac8bf8d5298d740bc23b8ce891df23bc5158a3714623d4c7e986e08137026c5164c69946e166c5194bff8b4e03525ead0610d1a45925e3c2dd15552e9669d8d23036232ca571c0c901fd2a760a18d2c930f373c0dc8cf88c2f15cc30b4781828e261a1a0c1490f020d02528c0e319ad270e9d2808488d3014c1fc808483c3348c6bf8d81028206a4284846903c235ec3cd83b51062112c2a549919a5636344c88d91028206a41da850903c2112c8f6879a93771be409b872b23951dae6c18f311e6a496c6f3427398c603a46ff8da918c608cc139876b052d26660fe88a4932f0fac14b43b5931e0f841da84b6932b490c06b4993808e4f3a4c8cd911a5611a46be498d94f60b74553498b836a06c46944987829604fc6d149858282053c69249838362077a4c0c3f1052d25fe0ac81368dd3461437448ff820e06f447f48fd885623f24bdc439155d25e66a182971b5125c64b8876692ef0e2c1c68a9a92eb31840c58e28846325d4118823b045a39ea118c9751ce208c47474975845e08f411c8e7492e7466c2114971847a4bfa4b7d101005d132e35384ca92d70abc0cb9254918b45544d9464d830e062c60b42afa0aa19320d5c1ab037e06b40dd8cbc835723140d581a91989002615780089253249449481a9035e332a4b4c9c1133605c44e64925925224924b3c1cf228525967a580a2885b10b44b28ca3084e32424b2c42908563c6a216cf15192e10b479949639e4e11442268d0892c308d411c8e5a92bf061463d495d846643ea1e0c3c1005d256635389b887130e244df49579c9606246a2464189de157a217c5f3109620042178fb10c81103e2078fca905b0974415c60f0bd517fe7b78f5106160e2c8d743b98bfe4e8a006c523105a20ac3f38791077200340bb41f583ea083a4aac3f327a9254e0a5814f02a234d24a6ca2f147614dc518494585020a3c93742a5889e0a948e183cc9287472c9104929835624a2437c46b10dd21d63af8874927b05bc514493b830605f46c54939830a05fc69c493787e613a249ac0f7010924ce76f842b1da924c64988c9f031230b2498c185031a362a497c051048a) (ReplayFast.packedGroup 6 0x27544d989b713620c1c4e042859c52389c2378c5485070b744d5425f84be09fe0be817f184d097e62d8185198d081e943863f18c507861ad835d12dd06c67208ef3032e324a0d5c9ad05ba26c20cac687055504866d481bd1c99039e95381aa80130cac00440df99ae266a057c1a91ab502ae0be817f1855000e2a78002815325ac32682ae805b266c002ca2306e228e2001c245005a3dcc39c84f909ee13ec2aa8635089609bc37c871d0006001421090030152468c2068615211e02ac7f491c70442013464891c90bd60edc25083af0452069c7b081d105120a1c141825f070a00bc0808345013a02bc2cc80df1236249206fc345250e030c18c831701de18f40f387a10f860b8c06f86910ada20e481f887f10e21f0457b91ad16f5037e5888af1060e2dc2061cac902de2afa057c345013a019c4d98319062e03bc7cf87a307ea2642033c19502420c64567859b15950016001802d1ee613e427b85550c6a18ec8e792a708c211943598f61083202bc03d80dd01f600148cc8067251607cc45592370d3a26ec08092710e3a1a744c483b71316030c48089291f3e0c740f040c3824206c44778a1306d2288a002c003005a18d49538465083202bc07d807b0bb613dc7b0873909f2155431d8293000a037c2e040058d6618d423287391f860dfc10384f903aa1f82001c02d000618549724003805a001400186b30c7613ec27b84f901ce117c13f82810536485c860894101860d02140c24f126909fe073845f0c6a1be413f8281126a0904976428185363e8c976427f8d3a183c4c491911056447412e890681cf116c1478ca88007001401680030d6649cc0e890f480071acc002873909f213dc27d802d0aaa1be431d80e70502117c4a2858b06fe0b7c37c8635050a30642cc927306ca3dcc27c84f7089609bc38e863b243a444c1a98fbb04fe46542e0809d04520a544cd8003035230d40f8c9d319c226ca001c09d03e2000c2ce429585be138428a8295035e0bac518847f145d0bae5078a3914260bac30f880a85d72e2451b8a33145628e45098a19145e1a8c2b18733084e133a14ad07d0b3a0d2c02383ed00d2203c23a84270b9d0a0620c845b217e16a449a8c6f0f15039e01680050e72155437c930f128a0a5422d837f05be49cc27c863504de1be490e83531f761b7c8ca828104e6039c65f899a85030b7c94382810c7e0d2c6cb8c68800b00b427c84f709f618d431d846108ca1acc9d28419000a32a4975824700ce021494582eb0f1d001627b802d0d661ce427c8555000a0dfc103d21d21e9001631a84650832176c2308f610c760014033878b19ce037e34e8581092a353c1bf4067a1820d0490b400584de1acc9458f610c6a119406f86f906fe075488983530f1e0d148ca8fc31386081c4cd81b31b2e2e94033800493870754140892918d125d620692a6924b27544e089b3224626c2480c92513350ed606d82a18316317a147c45f08c24bac123893484c70da41bb8b16824331640ca402d89f2091401640db98aa25d4711846f1c4d00b606d86f90c7613ec27b938f005a1a7430783b502421acc9d2862f261e16a42cb89c3051e0a8414d826318dd0a3e3078091015646446049077120220aa090c4f7005a1a741da84fb01b61acc9d2862f1ec24c3c2d48597010a03ec52791911f4100b62aa84f709f618ec0168121051e42fc4c783e1004e00ac1d9813703aa232c03d85c10fc31f844c1c9291335232e11080ae8fc34a1c0ea8c630c7e06c4634428f8df24a9c3f08f650e52232c21b911883d305f46b24121805a13dc31d82830522339c147402d8aaa13dc27d80db04de18ec63886b30c5e42fc4c783e1005600b491b81370536339c80b92ed013a090449a8ce9040e07a43ce90290ef604849228982832b32c40ca8193033636320cacf01032a35b2658ce2b1a8606847244ca98bb643da650c5d7266130264528c0898e332a46388ca1182e068c69f4ca99952065c0c9819b185532a696c819503323082650c1a125a2317a638cc5525a234da631cc63030605f46c64c63997a0624724409d99420272140c2811a8606146314c6fa1820d02142c28521c931b60c28c5a81b71ce406d49bb82b226ea617c15f213d036e06d8245892e129427d812302163dfa06dcc2f01b60a4c144829909ee1be431d837f0d6618bc7b085eb06a6164c8ca82451af21a742e04c2f89ee036c14c8289051f1be4976930f18de3e4a145c61508890a060be8d8d032a066461740db8c764e3c7b0872d0e56036c14084f709f61be41bf839d04c20e6c1a98139232a110c145824b0f1e35ec4e1428b8aaa1be431d878b1056170403d80d918490a0627b84fb0df2352c145828f0502339c6bd82eb0bd61a7401090e10b16459c96740db9ec2155427b84fb0c764bb4987898f07c2110c015837f026e0e741cd80db1252026a62cc63f250d30964948d76981b0e3c81c4bc7978e29fa604c69d272a00ba545c69d2375262e7fe8226865f371475e832f1ced1e2e2ed878a923717c42f78b7091cf3a34672917f1d1511de0a3814d1ab10c7638e8477063a18fc4738f9f1b1a36448bf8cb891cf1c747268e4922fe336a18ec47718da3e7c667431791ce34bc69a83171a6d0c6618c831d1aca0c6c73148ff8292493a18cc31d06320c5c6a448b78be217d4545480b8be2)) (q (ReplayFast.packedGroup 6 0x614646497992f235040c28c6092f305f40bf8c2c8407222c3e5888d207e080c2b89387064925c697a8dee92df481c06a496b96264e24579496395d60ce4562495f809a014c230495785ea0e0a469c31106ae234a4a0c8ab08c90bc61cc82f885df0bbc178808485eb0bcc17a808492770e7498a46c38d862222431cf6d0e0e21e44108f5110c523ce7ae88f2924b0f64017491f8f66265c1bf42bd85860af42cb491b83823352156cd03055a0ac467142a587ce0a92483c95f1aa9240621c93b912f50eb61d683e5079d23d63fa83ce91df103483a48e3a02a0772118c237047a08c47d18e5088af041c22b485390a62f3c0e18bca8c9b193431f8994870f03841c3401387ce004a466c2411fad16360a3858c918f181491248c581ca23d222bc14108ad0bfe29d82fe846b08e411a45e5828e2612094c5e5025116ee315908e801716ec00544318be610c245bc60b20cd225634c90f2802703ac00948719bb206f47864853835e06b4600483b81fe114426740bd811a02f2405d1d920ea144a27ec0eb09f908862068220900f3cdc7a18eba8fc320ec2b747c38d3a475a3dac7b5123e27a42a089f28f6b27ec501853513e11e8e5cd87a30a7614dc5c747a3972a15045d047339f8e214c18045a98b52035236fc7b503cd16061578581239119367268e0b0c7e390a322c147023908361068a8a855f0abc0c1818d18c118f64eb8617939a14dc4e545cf8b9e06040c78e468b9f38a40c18efe8b8317042e7818f030234fa2e7c1870b83170469b81831ad117060c4817d1c4d167674f8f050c7e3bd22c9c593127606246a045939b1605f47234581979e060c60142af993e05fc72340ab81560abc0c68189182d002e106800a8adb476c32245158bde17d453d44cf996a061460740df899e06bc06f44cf9b4a06f472344b7986606f463044a1894236ac0de8e4e894306a40d78df4892b3194725817f194511be0728475100e1dbc8b04463893e15721adc35b1e3d000e0018f568227044c707445b92c6343c7934445841616021e0c0e501e233b2090cba502410ed607480eb1d61096612c837e86db051c0a68d6086b7114c685434b88d627221a0c17f02fa307a13fc27f18da34ea057c0af25ad0c761b6837115010bae06a929508c50aae15589570306363a171c13f0292373a14ac2951eb10abe0c180aa855705f44ab42a1830a061c645428f8bae4dc2143cc6b14a10a1679981891b0908be1178e808337066c290819b0a3a297a141c2c110f909ce0d882a11c4d09ae0c0817d1ad9097e2528c2e848731ec653863f192d081e6aa8d950c7e36120cbc28d254502ae0558894832716c4042411382fa355207fcd7f030a324a06fc1a91bdd036e843843e8007000c25286f91ec21cac61740038e72000a033c35704da09ac1e0400381b6019c001863b01be3d1417c8139200e0e042aa811101523d84160898281bf036c87a800301be019c0888f7301b615541c080a912d1037e00180670222153c27c80db0aaa18d431d900701be103484892e5088646c42f683b70942125498e86b32722353c1a280a91362266c0cb859901fe02bc83f898d084a2f5207fd2d7062e0a0a06fd00700ce13e427b8555000618ec06f8f6101fe19cc33a869d02260e0c85f91bf06c20f6c13688c681ff1cac31a81110a9e1be407f804d070646fc45a84b70d06185c1ac83111af903fe27d84f70c6a1be407f846108ca1c6c497894100a6176c2f48415083216a4096937511c6266206fd00700ce000c08880db0aaa0b7c2a78f7309f2081c12181930942037a121d15d04864bb20c9d0070006019c08880db0aaa3dcc2a782071ec21cac4c1804d055e22d44cd84b719ae380c0c982730f1e447206fc0df18f909161c18360832f335c139419385be25e44b8409b8326026c60e81971a99064e7028c51033a34ca06dc0db00ce000c088d0150c6a11948d184190165036e2aa806700063dcc2a784fb0e72044412f88cd116e07540eb80d1073a0e0406d8286822313ec2a78193026e0444087828f088612847bf41938a9e1ce42aa8067000607540eb80d1070a0e741c080a90326103422285ed1249064e0018739116e155403381d7073a0e0405481d501a20e144924191881a184422240098286002204dc191032631ca033c24505d613dc2a7809b0c7613e400186b300ce0a1489490bf00f64544954428580420aac84840678c7613e4171854f0c5e1acc14282eb0aaa000c04d901521124c3c9c892a9004e00ac056923924da45740338982850b1554001809b202a0a140ec802b00520e7c9548e9685d71554001809b202a02cc011828524da405461242e38e720abe0018382850b25fc0ea425f8946110a06dc0db036306040c1817f190d036e06d8285031e0ed20cdca430a3e28f206dc1b101b6066c0d18c5a81b706c40c180da840f18ec943820720fe4ea428f825e8137091404d42aba47a164a14ac17d02fe307204dc4f9013618ec2a784f70886263c1e290be81373d842a7855500061ce41c18c71116e13e431d829505f23ff41cf809a852b153c2aa80030e720e0c638828f052a22dc31d84f9013723144ea809b13a626cc4d689b713821a2c80d429587063ff44d8899b070627544e489cb135a10942a182dd1d3d0a3e7b0854f0aaa000c39c838318e222dc1ce839f050f) (ReplayFast.packedGroup 6 0xb1c7b980c7073e08fa063c635234614b406380cd04423d840e785590946316211fc23f0d0e0dc417785fd0a421c2c43c8f6f02de2a943ef8aee85df05bc59e423f82de2d9a108c211032a0da400d809e842306541b4821100363dcc4498b0c80371d1411f801a842306541b48f7304221b0c11fc0d1112e257c3a2882917764094177401b92be20a427c88df23f6006c46e421188720e8c1b888690bfe0e2c801823f04b6188c10888910bee2bfa2ffcf730bfd21a64af87451052237c7b545ff87460dc42ff86c382de1b7a2ffc95f0e8a20a446f83811e0e3ba429b897687170dc455182110bfa2cea1b4c36916320da40ca8f7327190da60ca836916263dcc4c24369832a0da45868f730c360e2c4448751161e147c40890d71612400c588438b8c3621a21b4cf7306d20dc42ff85f106e208443848a910a3e14849528b8286d31a9c361816f254a0e2c1b448bb8d421a9c5964893961e32c458a4869a0ae2c3a13ec6a104f91f7627c90a68d8726241b885f104224d4a1b4d38d06e205bc5b28b3d0d863f1a0cac19506d2158639f8f5686d306549c783690ac24d9c58b45618c5a4e3c2b0886916662cbc592851f0fba1d4c441937f11262cac59a8b370c0616cc9e94869961e2c3428f894f161515860b785610e434e3c5b5456182de4e3c5a58b570a820dc41bf85611e0d0e2e1c58aee8ac31d1436f436986d22c5c1b48ca6877313ec2b04369a71e22ec1b483b916662cbc5928b3726fe2caa1dccb0f0a3e0ee458f8b2d0a7616f41bb8ac08773147c54f85bf26c22c8a1b4c16f06d24e3c4c8436982de0dc49c78b4b0c420da45598ba104b60e3410883b90d0e1a8439085fd0bee09f44348b83173a14b454c4369954a1a9c2a0836895332b544848ae114de0084864820b190922ee45d819486d30da40b78ac88b7b1e647dc9136847f2adc1998a98832b32cc0ca938f161a05bc5ab4195847e16f49c78b8b162617c45878b15032a2c2a5c6cf61070a09e455f45bd847e4e3c5c58985171a16f41cfc39f1ec116f61b88687240221e47b785bd0fbe4d4a2dec5f106e22bac2de8aee971b17c41b88b510b7a2d9a5c5c73d1ead1b0e29086c29657147c3ee8753110644da593c5250b9313e42ab423f847e4e3c5b08b5f0b922e7c5958b8d0a3e0dc443145c98be217245938fe3163d17262e4837117162ebc5d0833315f917261b88b8b175e2bf435485c8975f147c4314b8b82de2e2a2ffc8790bfe2bb211fc23f196a2dfa4c8c991175d32d69bf8b7916aa17c49c785bd16d508fe11f8cb3962e329e9c79366847f08fc9c78b130c36329c4448fdd16161f745874ca7a0ae3f54590423f994e4e3c11f8b7516ca32c63438914847f0dc42f8861b02de2d2c11f8b66995306246b54ca78d4e4e3c653816f0b930e2c18583710bfe3ecc2e488790d1e1a343848add0a423ebc56a4ca7a71e05bc57746258a42189242dc19908610da61b4885a990b18542e9431590821a2c2f7859b062a232211fc541047d09e6182827898df11fc29a8c851f3918363068c6e890315942408860991b19ec3734c858ea64caa243c48721d131f634d852b218d31ce6368fc498e31a3c3124c6f878a1a749184c6d870a31a2635c51f0d1e4e4a634d22b119d319677e8dd709863c1a0f2c5f303c9318e0c1850c91b3028420388d8982f1abc34a91f486830d0460b4c61a4c2048a62fc181030e350a135c26b1c55089611288aa98b71bf46174c5986fe1702479cd6f02fa38b242dc38d11e6216a62bc0ab0e2202a2619c51d11d9309611191c098470dec15c49278812249a0c8c5330321243e4878ec4927324e462b817d1845305e69a818518a5303e716817d030635bc24f8f0298031a04600400981c60022329c5db0bc2194a11acd63030a3212118c2350462397c1198e8e848717c48a44207840e061412144118df6176c2f0841125592e5e0de8d9a9417282c5cb8e2e981317943c08d3c91ff08e407188fe846308ec1184c0191720d8a5ead3811fe92f3e06a820d08d12f3651c8a2f146228ac8318a128b6f4b1c9cd44df89be2e940dd8cca8b6b16dc2da8084891b123475d44df837e2e92246cca51b263c1c77184df226a12325e5c5db0bc219525ddc5ab1141282e5cb8a0a974b34040dc8dda90e337bc0dd887097373c2c0dd8dea8daf05140a581511a3d06b60d693988d9b1b5c36686828bbb17742f186548da706f40e18d9c8d931b24369815725552e5e0d681a91bb52e5605e922325052e3e23f88f0845b08b473f4b89972e45821eac5af0d5e0f548614b05831a3152222c60f0889282e0dd8da6940b19e425745919dbe3d0435d8f3a872f16642c8439193620e5c1c849b98d4e1aa44dc46c58da21b1434141199416046450249bf80fa4dea1c8c9a9072226fa151c2a324712a2e11282d294a31a2c5284a818d0e443a528c6a123be1afa51ec6890d7d270e8fb86549297102428e894a937729ec1b989ce86cf45541b38a6a871f2c4c1c78a3493570e2c4db4999884a2754540837315a10c764cc831d14e60de458b4999938226b41b789d4932f18247f749958bb6178432b4991960a4e24599498b979a05fc5dd4989962626160b78b6493072dd45798339159925fe65281851b25142e50c850b14451b7e04f8b0f15de0ccc5b342e985d203b436f497b9ae2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c290809f10d218141bc938f16ae147c39087068c0b18c47fc8fe916ae147c3028aec90d31a1c3478ada8c0b2a8c5638c71167514863a3809f0a42147c9c985bf0649148645d8221271e148443c8f5111d23fc455245218c0a148428c9208844318c47fc8fe910d20884474d377153508865528b6722e208821a8c3db0e8a2d6c3a2863106a2033606688cd8a3e4e4c3478acc819b22ec4748889019a1d447f48529119a2b7a474caf31fe22aa204dc017017218ec3a3809b07b70e64108c0d10422076204dc0b9002e18ec3a385f101362d841ed8379271e2d5c28f87090e4321e47a88aed0e333fc455143db96c218c47f4927907b62a8c28f85f10e321c0c43c8f511fe22bb238cc68f0d1a2b5a1edc8bb16c20f6c06d83931545036e74980db15290f6e7b98afc81b73fc4066cf7310d1026e05c80170c761d1c2f886310dfa1c841c182f9084a4e3c066851f0e1221e47a8933716fa3a7c0008e9d0aa6153c74d84c31b7a341409b809b00f2036c08b40cd8c760be431886af0f624ea438c800120d2423c06683db237e00ba390c6311fd21c8493c881111d51aae57c86ab11d1204628f861b10224e4c3478ac291d7147c08f847f15f21aac2f886ef0e1221fc474cad30cb62dca390c6311fd222ec7b9871990d22a94335d37716d50ee610580b8802f02e41058016864b1a3c567420b873a3d8200bc72116fe02e400b820b064a0e6413392bd26010c963908b5f0e421c6405c80170732099c1dc93010a3a1a9c23f86f316a62d1419286a708fe3f54445922706062b4430a86f31192252436d8b7087731c64390894f16a50bce32d8b70802f1c8400b8b7e80771a5c88a40178e422d7c3908719041619ac474850517220bcc46e83830a3a11fc5a98b4508164d244448fdd18c606340c789490c4e00ec9c1900b25b6093c46d801718a90bce28e8b451292189c01d938305e60bd446d83b88cd71c6439088e90a3a1a9c23f86f316a619ac192cfd5111a222c81f8189031e2ddc3e58ad1168a2dec57b8315060a0c92335c51d08fe1bcc7ea88890d4e2b445a28af71f5e19aa474c7190e422ac49b08b5291bb2ab41c98af691271a1c9a2437986ee0de453647218e321c845b08ad30a3e31bc5aa47218e321c845a48baf06ee2b1a390c51f129e24543478ac48e331f7c39080b9271e2d5c4498719271e22ec5648fd511121d4483087db11ba2d92449c8bb112518965c28625160123367af87db15191486302852115aa3d7c54246058c0a43fc8a68a6e8d0b453489b912f151118369c78b56841702e4342820b119a2dfc56883830de62d7c5a9847f1faa1a9c2058621111225445a291bf15ee1834335c84f16e1082e05c8685119a082c5bf8b5f16a6102c310866a8417082c34246db8d2e13e42968021078a23aa105c6f316fe2d7c5a9894915a211fc7ea86a7081618844458889216a25443e58519168a18540c48af7060a213c5b883250d3a00841e2908916f6082c36d88e8919b02e4342851f119a0ddc5628ad3158e3db448a48cd81721a1428f88cd16aa2b4c6378b60919b2ebc5628c6b16911a16342938f16d24e3c5648b5716d62d2c53c933d1ebd1a1634287df11770d941bb890311a22b22342c6850fbf4e3c5b44685917614a44668b6b0a521a143a387df11121d4483088dda6222d8a413d13721fe2b82342c5290e8a209c83088dd0a3225dc3e0920112122b74342892c92ef25f45d58695125b00841e284f90416321425748dda1fe24fc56f48cd917614a45a548bba71e2dac449c719271e2d5c7ea886991121d445f18b3c904f21e47a887df9faa2d5a38cd38f16951b0e35390c48cd7063c85a43258d160c8c192833903fe0084583460586f20ddc53745d38c660b52063c68715ca1a3c5d940b9818e09ec05c8b1901722c3430280c704b202e42e98719161229cc050935f0a5e3d1c58785d70a6e1474361460581722c3405c8b19018e096405c85d3018e1d0c05c825926be19ac5898b0f12962c222ffc0eb252d174e5868bbf0c0a1f7c3a18b1908fe14dc45d86130a5e1bcc5898b15267222344458889207e3f742e985fe8fbf4d7c587471986fa1c62361c117193d19ae308853125ca405431890688c0b184c8b4442f85ba2a8a12cc0c704b209ee39c8f5684b302e406383ab1626031c05c8b0b04b20e7c2178b1901722c3405c88bb0a76187438f888b111a40fc0638ea10de614bc23f8b150c0a0df212bc5f505ba095c13d46058c22174e420892d157e1a2c18a8b110042432410585d2885f102c30e8605166e2c74597846b0a3a0804413884b085e1f2459a46058c3a14ec45d871f111a1814425840b0c3a2c6c596846b0a3a1f242178b288c0b22ec29d861d0e3e22247ee847f0bff23c45844259a6ba2c3a05cc0c704b21ce405c852f0756155c00189848b6318143a1871287ab4ce45ae439f8a5e0e363a085c887171d0404f4259818e14bc34d838b04b249ea1c5c0c70e824d7436143698d421aa4581419584b60e3433540c7818e065458b42ef991606347814265919a093c976423f84ca2a2a108c6390d5e1ec431c83d5047e236a0cecca31e0606746c74195832a031c108423f844616c494d42119ee64daa063c195018e0842110c6871ea61c1c28f8b3c818f031c11082c715ce2c5458486870a42422c5c6887e8443) (ReplayFast.packedGroup 6 0x244a209c15523990f6e0ad929287ab0a846b743b9830a361a1c5c6b303c9080e348820286f30ee4037437383fe16647e043678d16242a00bc0b9002e0e7439c92a086a345541b38abe85e74ea45b242dd8c563fa2155d14705660aaa13bc263157e0dc4568411f8bae15f2066c5ef0fc10286227846e80df005c1d5801701420d44857806f0172213413b80cd01b61a6c91d8f470bda172416e838b215e0bcc08f851d16822b0c5a18b3f231a2ba208fc11f215e1bc41bc83d5159a2d6c9aa837315e50f564378fd108fe1ffc47c8b5c87172d3c5a4894b16710b765a58ac916ca2d9c83982dd16c64eec310868b0fc10de63788ac316762cfc57486a706e711fc412820085e70bcc53843518a5e005a16ecb4b08d62cf2066cb5516c22a0c5b5853508fe48ec5a3886f07562de2050c0b9002e01bc06680a084234ce41088b6681434e3c3a0874305ba154c97b8277013e036c750914701420d4216ec27725ee4e3c3a182f90e82027c06d82dd01420cb674f81811c150b7629885ce819b005c05c806f05ba033419642f19abe32040cf8ede819b07ac9ae87110e1e1c343a18277019a0dcc95d8023024604dc47182f101b6354c0c48eb486e7036c1a8c931071631e40c68eb4819b07ac3a0874304ee1bf406691472576008c2098123023e04dc22088e3076e0e141cc80910c323f14446903f068a036c1b4898321220d421b4cd5f03123b7a066c5550e821d0c13b81eb03da1bf406d89311a0a048c011926109123e6406b84af0d3e07741db83850e460d14446903f06d2260c30d80cd149e0d421b4cc81031a3b7a159c0b3056602d2108d33707a9036e06d853b0a6e2d22066c0cd04210d465e39079131902860508210865b0b7405c801700de4d7438887410e8609dc1a2832d1a0a0da41a8837306f10e2e17c8f4518c10de668281d686e7260c1cc82f106e60de40c1817f18ed0de6704818d18a10dce5e38117055d0da66828277044a0d4680a81d48143188c0504225a55e060c112432d802e315c80a81d9002e1d043888345063e1d0c4c180b907320bc49438bc7022e164a18fc31f030605f46ae431f9c32062469a42dd8716005a112c18d18a508564738e88822f258c29d822081b74d445a540a1814203369d482dd01b502865ad822516c901be00b80b907560334318935f0dfa027c13b806f05f2045c10880a10429045e31886110a6241a47c590152361028604f8623022e036c0508b5b044b30cc5a040a1868a028416e8ae915862cec5a183390a6e3a3210ac2f9023e1bc41a2822115922d9453c8b5715de2d9c9bb8759060a1a2c1b993a91116222483988b717ae3a3425e885e819b18c437e87410d26134c38a88c70f9e1abc1ed8117109a08545578a69151e2aa45518aa5152e2a9c37886a90bea033210ac2f9042a1bcc1128b79159a29f45a0892716d9089630f8225063e29c40508ae8863f145437986a905e602845618b3b167e0336182837308fe158c348887481430b7437980a1176e31e4066853706e62b1a179c6a90de629ac53b8a7514f60c1429b847f0ac61a443b088f0844b1bcc5698b4715064eac5b9421585f22b245b58b6514f22bbc59e8b63060a4eec96e86f10d524ea405085630d22319c3dc886108fa0852108caaf15522a8c552894b1541036e5418a77186629d200bc01b002e02e490e867b073a4c12066c0a108121eda04dc62b202a41ac08b406f873203447de832d04823df40ec401b8036005c05c806f01364e3c06d83450de22d7c5688b7b15ee2da4556833908fe14dc7f88be50d7a222a04dc01b16fd01be00d801700de026c2d58b76813702e400b801b00de2dfc30d8b5f15a22bdc35386f10c620f6c46e8f7316d211fc29b87271116204c32d8b710d2a169c264406f8e8a006c5bb801b16be02e400b801b16fe2b441ed86310d4e1d143ef933708fe14dc4458af70de20c140379279253e0e0c17c907f0f1e2f7472b8e9f063e2182037caad0de23fc4179888a8037006c04d80170172033403788cd01b7257c1a8406f917601bc4af80db068a08847638211070508865648aef06722d9a108d2330441036e7fc838311a101be45d806f159a036c08fc6a706d1036e1bc8ac918da4792037c60d10221a9c34788bb0f82479443c83851ea231a49bb8aa504ce49847de832d0c7201bc11240cd813e006e00b801b023e033400b80b907b621a400b86050e421c6455d40cd823e005c05c86310d5e1ec406d821115be2b6406688b3244d08463478211019a2e7c55a85290c4908461cc8c6916c9036e05c80170c621abc3d8811f0422036c1cc8c691591036e45d80db157a148454940db91761bf420b852918d2219c46885eb070a0e0c30780db1571084645d868f0f8221e47a8860d0c3617c4361838518d24ddc1088aa4823f005c05c83db002e026c08f85aba44a41642d58609112e4c5c32c411f802e047c04d866b11d22b4c3558b6091d30e0c17c8b7d1d451aae23f851f21fe21fc31886ef24f21aaa335cad3155e2de43e088791ea23dcc33548cd8a3e1c8456785bf158d1c8628f868f21fe24543904869919a2d6a408cf7316c91c6638c88890ea21f04563460590222454347868d20062b2a290c3931d260de63478f731591026e00b80b912be026c1a8d261065a08961129004813702e400b809b06a2)) (q (ReplayFast.packedGroup 6 0x39f214cc4f308ce226c37542359b1e061c781422f8cb2256a0f0c4eb0abd007e27690708017002c00f8745068901c611e822e803f01c415d8379053205ec005801f05ce0b74027812f1a0a072c0e689310d561d143a1827308c20f4c1ec830912ae0bd40f08329133208d2173c071057615541bc829902f6002c327801f09761c8416e804f025e07343a2874304360b9c04d8999068e15f2173c2ed05ea452c1f182770a620ca41108ee50a123b9a16ec37905320b9c15dc3790b1a0a662a98298822f47bc08b42998532002c038864f0c920de416e80a918ae1ecc1c182ed0a9e0aec027812f07ae255a15dc1d509b2251415d42dd80e2002c00f837905ba013c09783a303b20ba480a92a705ea0f4c2dd43a38532002c038864f0c921d143a183a30dfa0a221d1c00b00e2193c00f837907460dfc13b82ed03ce179404d8347854609cc5fa428981f60a2216ecf6903ae07541749015254e0b741d143298872027a193c32f06520c9c6dc42e98ad23d92144c43f255901c6005874300e10a1e21b92ce80e30a1c1bc817b00e1038e33990ec80e30a1c1bc807101c60a241bc828701c60b9e2aa86730e4243b2172c6950b110a2668281cd04ca4c1208bc4db0ce61a044574071850e002c1bc827706fe01c408b87450e420d143558515045b14241104117850e01c41bf80e304ee002c00f80f90e8a0d1411682e51a0a072c2be82890442027c28e851f08722d145bd8ee720d6045a172c37f01c60de407c822d2456002c0f588e303ba4a9c1738fed1ec908b61bc81cd26c9038e143869080e30dfc13b82871d3a08b414383790976007c74e80711dca002c77f8745068a240487382731d8501c60d381cd039e0e8c6e98cfd054e041c07192570ee61e2403885551df108b61bf8277001618ec00f8379097606c42e08e271a0a03b46e984570f1a1f140ea81d7202a0e8c13782a7059208b417242e78c5a46e42da87e4851340748438fcc850f0a24295828906f20d1c20e841b1eaa0a1c005863b034e0b9c02781311a0a00bc3a285530a9e09fc1a280a912f20a541a0814d07060dfc131826f24c611440e882e920c90b9e245854f22f90a26144935b06f10a2614385530016007c1bc82e712f21d141a2828885cf341424f82c38d6e400214cc72106f10a261398340850f14b40058379239e4a9c143871107060a4c144837f0aa6153c0ea81d902620d4c14c84dd083610745e5802f03fa162c35b921285330a1c3888379003e002c29687b3254e154c0ec81d51a0a153c1c1829905ce191c048872726b6120c161841f0766135a173c2870e22002c3ac8382850f14b495391cf003e0de42a981d503b204c414388d10bca0d1c37f83a30bd217843329198850f154c1bc852d254e0754682800b0e8a04c40ec854f0e86146400f82870c8e192c9ad84830586135c4b786710166162c3e3876107b90b0e3378677096a4c1c04892cf1f1a46d41d14287868a05340f482870c7622842ee878106c209dc1d181e706860a9c31682d30442027c139826307e619543f2923d1d3e218c30182310586251c1734781890619d47cb896f096917b60c385ec8a9b120c2a64761a37e0e8a3acc6270fc9104620883468ce312d433880908bcb481482844f58bca13d2135c26b189d1c9e14482990bd5002e1bc800b0e4334149b2471987e6018238ac95f124a1182339c66f0ce6136a379c0e508a24582264c4c9190d1ba676181871ab9002e1bc800b0b120de400f93ad0e8d1b0e54b882315551aae942818d0312307a335c6a125e509ce3358220836309cc0d8818f16091a5668285a48d230de42c6c4eb0ab10d6e2c6835a8cd7098c29d809e8b1b11342288d0689eb1e0460481451a390fc62c684f51e5a0fc4788465b8c7e11ea32cc17d02fe30a2135c17d02fe306a0f4c26b03d116361f98658829b16344a9814c868747fc71242c3806a00dc6a3400b803e002c32d40a781f60b0c956400b8e8214b41bc86b109061a5c1a18553254e19ac296834306f20d3435884830a9a497c06a85a5025e04c4276800b016a105c60b400b875e03548e7800b232211a4053802e8687007c1a1865b8a5e1d1a1a1c5530a5a0de43588741201e0d3434b8131025e341492f80d50cb6002c1a18bff0dd119ae48f81d88cb70e0c68280a8829b385c0a4814d1a7919661f683f51e3118960c9929a89eb0fbc1fb8f128013002475e44f389ea13cc04245af9c4205f46b141938b5e064a30cc6191a6e052c7124619829e051c6b341e983d2388a302cd21030a30f22f6c1811a69002667d8dd1001239f22bbc1871a6509ae0c081871a75007e1bc887b003d030e62f826a803f0de4923801f1ec20e74061454d9a0a127c26d401f8e72007a18ccb4306722ba218bc3f3095909962758ffe803f17b4682837902621cf43028f61073a07441bf85c10a9e007a131c96316a1079e6ab817d1c21007e1ce837f0152098c1a28379261a1ad437c871d0976069c241930904ca0a1c0f3878f003e4bb43418577242d079e4878317063216340f3879b10621534228860d82fa32ba132cfb701f60992302cf61039a17b61bc85cf8d6a403a2d5c73d068915f676181891aad14c67618ec124d2355a290c485096514566b58185191110fe07d87a9087d13260c28d68897b35840c28c828913056c84f441780f6) (ReplayFast.packedGroup 6 0x5ac5b4861b26f21c94444875121fe2b2213fcb7f049b07f4117c5f121662b4a0aec15d213d07f643c882114762d845b59253168d007600e80c98e7a157a00ec6972062032400e85250a32059e4eb81218c36039e4e689c711da272a00ec01b003a02e2064c6ed0a4a1464073855f0e7a1a5c818883d0191046606789fb0a72280a067c53f0a8a27ca064c697206208bc06483a50499032634b9031045e24a4090816723c2300445a838506ca09fc1d487b5070a22e42cc868101920b2406788a503fa07fc12588d50b720464295819284ff275c30d872511121d4449f826b9402278c47689f8824319f434b90310dba1b241f889292392048428d824d8c7a282a090c121045209340578cd705be18fc6d08297197908be4d1899d134e26844d485370539039e37680e70abe1cf451d867d0d2e40c411791e10d92048449491c904fe0c6431f851b049a0a52117c6dd0e7a1bb433e8697206208bc41e892923920e9418c422f8dda1a0433e86972062300441e814d0d7224a48e4876b045e09fc1a083f309d2206c1d482c910ba09ac16f80492765090e31c92a7032e11842c582d281cf1bb4292855f01ce1bb434b90311079039e30d86972062039c298850d032714fc5d140e78d2e40c428c80e7032647842458242896b14fc256c54516ad122e1f884f50ad2143409c8229049a14fc2a2876b045e0b7c4b684ac8487146460088b5070a0d9412184b48327039c36e81670325039e38e83a509163034073448b8e3a00b44a684f2832716642f8871d180222d41c283a906ca13cc49f888110f2212c7a88301096a455c16d813909162b8c0c945698a363002279c93f09e621e47a8900910861aa450d453194be295c6198a428a2b29547ea8a4a859f157c39e8b788187030c0f480a90a2a18fc20f82ce8a5724fc43c8f511f8e455c4ac451b824224a48ea80af19ae193228ac0a903d2030c144863f059d143609c897889e724fc43c8f51203e211c57644b58c36455c25a8fc481cf039c49c442f885e29da276c1af172d13763a3855e89b74c0c0bf8c8889b344dc52043e387c6282a18cca0b0da606a40db8318896b1a9c50d44a58d421b92245c5470a8a2bea233c6a10d4e2952148c6a10d7d06b614881c3052206b40df8cd885230a440d7891a852306b471740a7a5460a4405341a3834604e4193445793360e544db44398a8e15144f343898712271221bc61b0c4227aa211c67519190dde51c83771425107e14892a282734a9c4948139122204ea1eac3ed07a9106e1fa865a8823185436d41958c4606521fec52d149d068619b81a087c706bc36943dd8c1221aa143c093050d04a63a08128847f18cc11f429d8a363f24804865d0812199c14e850c87b31bf447d43d787d2264a1eac42901d64ad4404847a86df23d43a7408386de020a1e9c00313a10ee6080813687671fac21143a3801607ba1bcc16b02d22c3a1abc8a509650d1e1dc8c98865f191c3258090865732ac51a4329830a34b2193ca13146e0ce450c43199b3a05fc61f4317862e1a943548a64862f287c3508a2085eb05bc5184273a47609ca0c0c8f3030e06046a242ef8c1a334a173ccfb03723742171c189031a3082167c2cf030215da167ce0502fa3532139c69b215e42ea10dc00b145205bc52d401f8d4247f4360400b86f2002c00f821b0b4a09cc03a4299a4be2ffc1a64273825e1d7211ac4a518b5086e1a2801e80833ddc02041e78cd6027a0d1c5ed03cd06861718a9c803f007c00583790a5e4db2094c6b109de447a08bc319158502661cc82671f99007e0058379003e068c027809909de119c375824f07fa236c320409986f2002c094893b03463414098801f05ce072c0e68c69260a498c08b821b06ae0262094c379034604bc027801f001609cc07e812909de469414c412980160de40d18273039a4c5400f80fd04ee0dfc6828ec71e0e0f5411a8ee9025210440d042738016068c682837f04ee23ca0c7c6e9031e15f200fc00b06f20b9c13986b109de007c23386eb0dce072c0e6858b0cea4c54167930506fe09dc4808ee8855b3b846b0819f190509ce1bc82f5055a0b9c08b837f070609841bc800b1276068c0988d05039607346349263013325fc25e827301321c52156c2e703d60c9c08b8383052615441bc837f001607b40d381a3039607349828057055a3b8c7488d611dba3b6467c8e61006a34e41f983c1011a11444ae80be855b3e5c340867512c212ec29684b5179e162c16782ef006a052418b82ad0d850c5e02b8ced1d623acc072831685df35d436141a3a6ca0de208bc00b022e341411a82e7022e073416e8d0500160f541738117039a07b40d183b306bd068e1bc82e703da045c208800b039a4c5413b8f071d8e3ba409481a184e64014194411785ce0cbc1958116833b06741d181a3034230c208bc379068e0bbc275899904c2045a1a3c37903da13ac1e94235868e063c11a432b86f20b9c19785510016069c08b826113320caa1e9c1170767098484343a39916067c6b742ef80160bba197c37900160cbc9b643479ade0624781432f84ee0b9c1bc800b034e0cae2a884bb1bae3bf44aa8ef6864f048c296802325810c265bd8ad106722bda08bc4d900a6045a17ac00b26d90ba6167890085cf0de400581e085bb09dc8a5899885770c9c1978dd10656))) (q (q (ReplayFast.packedGroup 6 0x3d8400286350df20e84016809b254e04440538f850b160dfc061821a805b118405b837f005904e609c809a8183009c2af873d003a129c24c84a91ec2353c0548345034502ce7d68030804f007425485250166009c28c800b06ee28e42af87470c760edc060888110fe2004420816709760c5c1a28327029a28ec51b86870d7e1b041fb84e310361fe45158a31175e17f4370938b2261059e51d8167145e16fc51841679482285c52e85cd14a9030689784d88167002c00e84a90abe1d1435c80270166001451d837f03d200b41a18619126e20543b780e5074a16bc98f838f145611ac06040b3803a129c292855f0e8a009c28c86fd06ee28ec0598157869a169406a843302ae305a059c94d0166298c52d816715e502ce2798294804f069c00e84a9004e026c95383a50359026e1bf80a8804f0074254852504861bf4013860904c2026c059862d05da46d43f283b1050e420414f40b384c2157c0d380b3075206b41b1887d12de3e5a059c5250e8a069c0fe83d102d612b204dc2610c121bf40d3862b07ba265c982841507520bb490389c2804f1bf404d862d05be02cc05a9307004e01f414b409b834e026c1d481ad21aa4c0204dc09b05bf0e0c05442dd834e0b7c5b5853916c10a5e30183c684870a5c292832c8327064c12142978a4a14640b58aef16ca2dac300868f159100b605492a705dd0076016801d0e7e157a0fcc379018f0bd4511402d8a4a00b44ea81f9005a0a5c06342cf93a627049c489b6852f120c136c9c7242227347f089c883f300b44ea801d0abe1d14016851903f2275c31e89d3052e17f454087cd0b7e272a0fcc55f0e8a033e06789d7059e1ed40fc826c859f18f425289d30d0e0a5c84588791ea21c7c31192591361033e4eb89d3052e0b3c06789a10a6e268a167c5fd08ae2a020fcc68703f21e64444875121160a5e1a089dc84db27844ff8fe113d907e64f489e7210627620cbc4570e4504d64d78375136900b60058525026a0ddc0168135065a0dc40cb816b161d065e1b282cf21b904d62928135005a065c2418a3914622ebc9088a2c832f28ec09ac525018e07e40168519065a04d40b58b3c826b120c89788791ea205ac5b386a1265a48445a540c783f2027a016c525032e036c00e81f90a4a04d40cb8519018e0d9414b826d00590a5e304826107b109b69bf82970325031e0fc8525032e1464063894c849b289c52e93891439031e25a80c704872ea429c8bb0832f04d400e855f0a4a07e428c819703fa090c1b2802d02720e9a121c243049907f60fe836506ee0b741d481391d0907f6292851903fa0936126846707ae145434385bd09ba29220fec1390dfa149428c897909b6054c505835304da07f20cbc01d026a157c29281f9032e09dc1f043a792f23a140a983a714150f865e68519048704e41bf84da832f146437e83dd04c20d8c1b0836503fa09b44bc92a7032e228412183a884db0e1428c84ab09361a0c34f872311123f7413683d71486295c5c78a5e87af22243a88755104d09b61c2872311121d44136832d82d62da2136c16b104d07f65bf80c7818e07f43834135803a157c29281f90a3204d41c0831d04da0cb41e887a317220bfc34384dd164205a4524432d863a0e0404d80a902a613b44a6426d9df63bd49818eeb09b62fd4077803902fa02cc05a92a3013635ac013832f00fa0cb40a98f0507c2375411d83d71ddd04d629281f90a3204d44cc82df04d9122e52b853714bd0b7e25a894c84db0b7c5d48bb10a72299a09ac1f90abe13d44cc85250a32122c13688890ea21a1427492a7016602d40118079026a24a4233ca4d0c4214c2136c4e9254e02cc05a802304da01e49808135070a24a4233872289d3146427444f5803a157c28c809b133213a61c184da81b7036c1e844dda72605ac523448b96fe0b7e0fe8684852f0dc45868b0f0b7e2c52126ca67049a29820fcc01d0e8a157a00ec1f9003a0b7c2af800b26d1007600e829713a9007600e8519052e0b7c4e98687268a21fc7b08385136e0fc613c89b2868327942df89da852f002c0fcc52503f20d045d68297140d0d0600e81f90a4a14641a089fd13be26941f893690abd0fc65ba8a090a7e16fc7f090db13ea27ac23e9210868307e42928b6503f205ac51a42df803a13720fcc01d05be275429289cd09ba274c4cd89c70a320d0424186b5201e4424818869d03f214f418cd211139107e6343934511024c241e4887f108220140fc831886831a1c9a288791042494c4e542df803a149416f8b6905be05ac51c42df85be13742928b670a4a2bbc28c8687268a21fc7b0838504f22b2216fc51905be157c3a3816b0d0e4d1443f8a191ec20e1413c8a1286330c649088aea8633484456291ad16990b7e0b58a36859f19d433d854d20610a56533861b0a6109365328a452106296200ec01d13a2002c34b824d206214941678b7716ca0a54579424d93a208bc126852515e62de45b28295052f05ac531429582ce14dc29f8a5282cf28d48ad8b40803b00740b386950a4a1464090824d13ad09fe7ef829d13b1059e00e824d0016059a126c6970df21ab40ae88e482cf00740b3822f8d62442480741678a4a14640b385250a3209344a6822f0c3628bc5188c33145508be52c8a6114ce291487c822e849b09fc25a8b6b0a7209345d4427f84fe) (ReplayFast.packedGroup 6 0xfcc75d8bdf014a49fc67683c108a202340e080bf0ee620640ae84e302a23a4205ecd5502ba00d40a58e91030e3a8c14989610eb502960088dc3009e138400280a50396442448340a598f633b448380538022370c75d8eb108a20fcc88481a709523aa4214846e80233ac405e8eb307e6039c67680a51c1e059c2ae800500a63aac26280110af502f605e80a508c5039e02680bd014a157424f8004817b355408180a51c1e03bc0b3817d1f3d02967588107014a154475d8eb3037a130c1f9857a814b155c05e8d5502b63ae40838eb11d7606f428480a518f603e40738eab0e36068c0d084bb03fa07a495341fd9d72142467683c107462e520f4c3fb1f22023c25188ca83473ac45ef844b08a233b48e490151eca073c12e8c24834306f40838549106620d43c487f90eea04ac032805d250611d46768421254d039e0de810707ce11342638549106620d43c487f901ce04ac676805d23524a9a05eceb90aae04fc0838189023a1e0c41787790f223ac40b18ebb037a142492e8523014a02f42638421084e31ec6768eab227a3aa407c84690b522f3a052c3b5031a022c21587630149065e284818d01161e52067c4c3019d05ce1b589c082cf06bc75d415d81f2002c7c34157864e3b8a0a9c00b136505363d786b102721d142ec904d12461a5c35884ef02ba40c209cc7450fb904d69b989d4826712e42884091812202b2097c127014504b6002855a82430a2421f841e81671ce48cf40a1800a156204dc5630b36175203bc6a720ae14dc23f8886806301dc34d852f0062002c3898613247642141d584f709f613e427580a1092a2e9c0f7809b00f603748ae80f5137e10b410b80570462128c1e380d5055a3064015845b18ea488414282070342408a050c6130555026e03b869b0a5e00c400587130c2648ec84283ab09f613e42758495174e07bc426807b01ea26fc10b88970136036c0018b87147e14f45c0409b900e39bc5434077875613ac1e9852f0d3600c438985db210a0eac27c84eb09c2145c4eb863d13a2274c4fb89ce80634e3c01880771399020e0ff889480ef00c439c83ab09f213ac27089d113a6275c4e59337111621044d98367136d00c6005873909f2027c39c85550a5e13ac018935d025900c62758083006213ac041873900ee030a041c4f9146e020c04d85550d360eac29784e1146a28ac518861b13ee4ce42898f73146622342ed8405145a2004425846b1e5e216c721408381361ce42aa852f09d6048429480db010628c204dc739025e002c51d84eb09ee14bc1d585550e7204bc099800b0136184428281210166164c25184411f2210142c08421014228d204dca3b0a6e0abc2c982b3066a28ac619861b013502862aa861b216a060c8f18cd91c7a38c40504133801604bc2758a2e825f141439c85550a5e13ac096c1a70186020e0d386f7055e47240d380830b25048637b84eb0322472408f401b802e006a08fd0030a5a10342b58465112e3e3c2ef85e3025a4a3a088c00b1361039e072844f0795033e0a28103228103261f190b90359030e16e894c81831f4c05140b387a20bfc29b853f148d029e3048f8c81471a9489640058a5e001204dc16b1279020e0a9892880631504517402d8dfa1a5c81e892b0b49009e95e89ac803b24744db40058a5a026c002801d076e146424c80270abe275439e89d310f6029c3438703110220049b489c700620c62013c01d0a4a026c00283b70a32009c016855f13aa272c59889cd0e7e029c4e989c70d0e10249cf888110021b8421a80eb0d0e4e7c440880111ae21e443f808b0d461a1c23f88a7138226dc0b9830b061a12047b0874d070a1d9c04180a2805b032404d4027803a129c24c85250136001428c80b30abe082c013898f0c5e0302013c73f0df218d406180d50d663d847bf9113070a353c1878311268e0d644d8802d115622c405b882b0ae60be49768219004e269c83f80ae804f1cfc17c8027084a22043de82b726d210bc4cd859d0a724ea2061c63501831acc7bf930f0b2e444c88140b3803a026c37c873d0d5a0b1c398906d131e0c3c74b40a78be217f44ef409b800a026c167801d0932149400280a713ae275428c89c70bfa27347ef8318814f1494002851913ae029c4f18a0113f214dc23f8fab0ea6223c2af8745266e281a053c0050a4a275c2af87450c7a271c4e6829d13a1026e00e84990a4a001428c809b014e275413689d6814f275c25280cf13c628044fc826b0a6e11fc4a786231f5627bc4d8875324b2223c0cb409b803a129c2548525000a0edc28c80a70abe026c1a685a507f203540978299182e105c44e883f023e189204dc74513ae026c4eb863d0e8a02cc92c89b10c46039a059c0c113ba27f44f989e90166210a060c4370182171c2f890b513e903067ef827f13d5029e00e84a70dfa149400285190abe1d140ab89d70242274204dca070c3609aa049c6a10d5226f2013d0210d0a442c09a40058016007425384990952149401380050d6a157c8078f610e5a21dc087930901aa0ebc37c813300f2024c1d09211013602d4143882c81270c3c1a9802f0152024c7dd80b4805b18d44a040058a4a0304013855f0e7a1cfc00e84a9000a3d844c786f90e561cb41d08597261e0af41628401218242fc2b985eb050e02a43c58380800b149439f84a90272)) (q (ReplayFast.packedGroup 6 0x272404d80b70d6618bc88982fd1362266c4e980bb0a7a07940d289d48177266c7ab8341084202ec2a189cb06a6273205dc0bb1ec20e14203861d08b2274c4db83f1100502de21089c1016e26c431b86b31eae490c1a083571336272c2a181e5110205c44ea81351ea647c44ff40b78be63d841c289d5224626ca04dc17b01361ce493d409b873e274c0bd839f13920d2c29780cb0de20c4c34d82b9080e18742f989cf016e26b4344859b013609c406640cb819649ea0bdc69b0a5e0d941cf89c9069609ec05bc9d7016e14ec2a089cd02f6272a05bc9d313ae1a84203861d0be61e64155888d05b60644400880510960a9c22c84550f924c4c05b83c9139e16642cf860b1f7e10c40448e39047e1efc111826f041d06460d589b1184606544e0416d9356270208fc7510fb5032e39c89d680fb067c00c4073820e139a033c04d077e110a00ac0152499003e0188073066a1a6c37b821104aa4a440078ea10c22134c243866d06ca451403e8067023e44fc2b580db03a6266c193836880fb0cd4039821104aa003c750869b06ca19b426985b10062056c1df81ef07fa064408f89bf01b616440e9899b064e00ae0c68c80801f01cc948833504aa1a6c2d880310dee003c682848902b6048c33d867902ce07bc015802904a601ec07a8273078e083c1b2870f0e821ce47df807d023e160c06d90770bd6099c1aa816d03a6032c51d400f866a451c0399291042200c41a18bd5055e182c007836523e6047c0e9899b064e1aaa03ec33500e600c434d86f70912056c091816703de00ac014807d00f603d410783c708c2161c7df425580624eb468282c28423105c7c341d38d3616c404f821102d6115c4e889ad136626dc26a868b06720c148c6888b0ca2074c4e7421196ca4de41108ac914f22bbc26a86690d160c144458b630ca2074e3e5860b0b324a24190411f946e274c06bc16b16cd032e19582f9146a283c506894d042222343dd8eb5031a095a059c11f01b502861a2899b064e0c7c1598224810707740eb80f501ad01ce1d5807300160284041852f1ecd020e041828481430e744eb40838016020c05989d68107002c1bd81ab05f200443a08739013d01ce005835906f626b4005807324c20e6418b92270cf60c0c93183650d361bdc4d989b701061c440188741068612bc1448d0509120edc12a81d3139e032c0504083801619ec181923b13661a6c0188f470a5e42141a184af0bae273c08a80d5072e17ea039c28506f6002c4d882f9035626b44d989b70bea186c1b280111fe222343dd884b05ee01cc04189ce86b3002c4e892f7001626c40058359072626da1acd2f700160abc750869b24f64d6401887410a5e06ac4e384af01263d3c18982530be603542eb867b072e1cca0b6c99b07222e9205cc3590c6e108439c873d0e7e0d5c58a8b13162e2c344e08687017215fc511888102da2c3c7b98b0b0a860e2a1abc34106ad0d6631b86b30e5d0d5e986848309d61ad484d829686a712142758297221215d213ec99d04fa29121a6c63912090d0e01890a484fb002c50a8a41144a09f45084279870a09e2128cb650a7e28d201fc251007d0d062a9854f009902861e1802e809b0134050412d809a04b2002c04d00090cb60268356863301342084317809a3002186c04d11a5019e026806685ff013420742f5809a237a177c04d19090b7e0268854800f013400342dd809a3e52162c04d119d0af602688c0856f013493b42af809a22d2156c04d1e990216026850080db0134456402f809a00ba035c085009b0ab402688c2809f31240dc8c10809b0134036806b234d0136027804d125109661ce8258855b002c45442ab8c3615b214fcdeb0372344214cc6cd25390a5e8d090ed0962135c34e80d4852b0d6c7924293a59a06a461a428993a60ce44d942858016274213fc00b136d09b680c870680374d6c136801b13a109b6136827f0d66490c14485f1050a26c4183815285132754142d35b003509fe136827f1eaa2bbc0b789b684ff005c4db426d84164d6c00b89c084d7002c4e0425d958e2bb419c8b5c848722644e3423184ee05ce4ea827702e609dc4d9421b885217fa10bc1bd1b89081e70f81af1dc507fe5b78acb06722bc20fec239047a190a0f6c171138107a66ea81a91c51077e8e489288347060c3cf41678cde2812099c9730239044e1f381de81cf24844cf8a030a7a27c2070d1c522c102f68ec8132814b002c08e405381c22e241c3401180a6157405e8eb309d63aec75880111b86014c75c850901ce35540c48105014a069c0e58ced0782023422893cd017d039e00892411b8502f6270855700a7014c75985511d62127c6aa81131c1e03bc0b38d5080a700446e1804f09c2001475d80530976130475592410022370c75883f31d762f7c6aa814b020a039c63d80f924fe015c67683c108a207048b0846f0ee610843be80b5017a0472073c0350022370c75d8eb102aa0ed40c280a5034e07b40e5805719da11448b091790ee63aa43ad822908d1029600891451b85014e05280111b86013c270800501ce31ec0d1910900a6072c67641a39d620fcc6aa81a1820a499a073c0111b86013c27080051d620fcc75d8bdf24fe33b41e08451011a070405f87731032039c6aa815d8296138a073c0111a0a370a052c0111b86013c27080051d62) (ReplayFast.packedGroup 6 0x545dc803301161d243bc805b177a03d4035804b23022f0202dc0371786041c0dc8050809715942b380371786041c00a8bb90066011c045874b0f5a2fb4075803d17d201645f783ff00aa01ec114875700960fd45fb401580b22fbc01e8be9029e00f45f4805917de15445f883ff05be03e401b8bc3020e011c02a85670aca00d40c4811d002a1e0c043882f00b62fcc263852317d6108406a80b10b52083202dc037178649745f9405980b200dc5e181bd17e5016601b8bc3020e2fb41f98037178615ec01b805d17850146072803d17d200dc5e1804700aa159c2b2874b00a21e1c225844f02562fac25d898e80a3159c2b28f62807b2fb401e85650ac6260201ec05b0079012e01b8bc30ace057c16e892f17c2463c5e9403d80b22f2403180390fe6012c5f780371786011c02a8069007a017c5ec403d806e2f0c02380550fe600e4034822900962fbc01e8bc102be1fac5f68051177a24d42018bf7277a08dc5e98bd1057e1e3a028c04b17de00f45e0815f00b22f243f387670fd21fd401c807117d6014407d8bb901124ad424f819917e101c62b28070807b1fcc02c803d179101c622783cc80bf08e411d8be123662fda02ec4c317e5016602d805880a31fcc3f880371786011c02a856307f61c6c114806901ca03c45de8bd90502014415e824717ee2f4c5f0805f17a1016e1f68bec80b30644025cbf30fd6205c01b8bc300aa130c271403780aa15942b1803717d2012c5e08109248212ec02c8beb230e2fbc1f7890c80b3012c5e09241097600dc5f48563075a0ecc3fb404b80b200dc5f480390ace1594082804b03962ef4022808d0e921fa402d404b80b200dc5f48055228a12ec02587f7102e0eb45f584d117de0fbc271404b80b2041401b8be90072159c2b285630fd6050c5f784d117d6012c1f2874b077602340458421177a11c45dc4059809a2fcc0ac805d179249045e0817d026e040402c81a7006e2fa402a807117d61cd42258053177a07440688be706ba3d84480407180aa158c099405d806e2fa42b28563097613445f583e524e901665e4910917822fcc0be80fc807b1e0c8d5403780b244245f6803717b2158c02e8155228a438c087803d101a1e9c0388bf704760fd431f85a080e300a45e08bb501c22f8411c81490af22f4201ec05900ba438c0878023005245140aa910917822ed43bf807117ee03845f0857917a2046c01e818917724b145f840e1891e0a62038c81b00b201748a284bb22122f0401a803717b22fb4078805504760fd407084e317dd017602c9109178200dc5ec8055179205f402e87a127b5017602c8bed0aca1fb402e90f5097613445f987ef17d501763f6805922122f045e4817d006a2fb401b8bd900aa15945f783f300ba2fac03883cf27a22f8202ecbed17de0fcc3d3880d0ff201648848bc1006e2f640788bb500ba12ec4c7883d268e48642258be108f208e40a381490c762fe45fb8bd10d8a430202ecbef00ba2f0202ccbf317da03b45f783f3034e00dc5ec80f100aa2ed402c8beb027607340e58be7177a0ac422888c508de1dcc3bb84211032203c06a84790d3a18fc2718bf70976161c209413b81da013202ccbed01da2fbc1f980550aca0162076c14f020a03b45e4817d034e00dc5ec8bed01e23e7a076c1a717da00dc5ec85670aca07340e58be717e62ef415282b1008a02345f588c5230e1dc408081090e9600d45e04071847203b402583e900e2404c25d877f0276040432240fd835e266a038c56507d20dba02ed269000a2fc201bc05d009a01745e493c317c22fb402a85670aca05641ff803717ee093c14082ad177a03ec0228bb9006602240388137248204045e080a9002901c62b284bb09a22fcc5f58d2523861fba01bc15901de01542b38565047a0fd401b8bd1048e01ac49a80fb177a2ee40228033236e022407083b90e9100de11e803701c249045e0814922f6127202ed3c317c2158c07e8bef07fe001c036814117ee01c41238bd317a2017487a9241039a072c5e08be7177a0c6c15a87a480bb00dc2b1805d01c2017c3fd40fd81fa05549e18be117da01542b383f3032a01440358bd30452093c123804917ee2f440a38037108a212441b80690f560f7c072821d17722ef4153808f0396034a0cac56508020fe45fb8beb028e21143fa8b9917e5053e2518bc082870fbc0a141498ace158c18d8208828f158c35d823d07ee168a0a1c5650ac60ef20a0c24100d903862688beb0096015402e83eb0ff9018e0778bec80bb159425d84d117d60fac1e7405b8aca158c4c08bec80ab01545e481411786051c5e08109029e2fbc03285650ac649048c384bb09462fac93a8be880ab0174032856500aa2f840a8814902862fbc5e08bc3221249045f981a7039612ec2688bbd17d6114c070405580b601545da85670aca06545e0814b027e04145f78bc300c621143a4808d01162ef493f8bb880c746cc5fb806500c6158c10285a2832b06546828bc2832b05140c8cbef0aaa2fe20bdcd73037634a2066cec9038a33c205dcba5038206f466240b7a70a0d82056c1ab13a10096844824b0a660f14305820f247a07d41be8025005202dc09180791e8a02b4147844705a20b4c1cc88ee816f00c4258409b9392026c05b938f13aa02ec4eb40cb8a8e150c4fd40bb9fc2273205bcb8b0696)))) (q (q (q (ReplayFast.packedGroup 6 0x624602402b8016154c94886d9056e24c401b800b000207bc07a92910db20adc02c8d050216036c015410b831a304206dc00b031a046c62440378016154c00081ef01ea4a4436c82b700b200dc76f81291a0a25c419340378016154c2aa802f03de03d494886d9056e2e9c085803680bf002c19340378016017c01b80db23b2030a06dc00b23e2036a01bc00b006e3414091810d22f900de05292b912f60ac40e48037145a4bec507410b8016154c017800103de03d494886d9056e016402f806b0d56098c00585530aaa476444b92e5006e030a035c00b0aaa00bc00081ef01ea4a4436c82b7174e3414091810b00524e3c031938f0aa61b6431884650bd20e9400783610e8e0e0c9038213265d018e16180da80bf002c225829500d602f4682936501b500be0058f570e72154c2aa871d000207bc07a92910db20adc02c802f1a0a4e3c031805f045a002c0c68c491822046e0dc832680bf00ac07a805f02363b4202fc0f50236372402f8f78823706348bf8c0a80c734140318edf1b963b4c38c8eda80c7002c193804182d60882017c00b0d5624c41848327005e0704052402f8a3e4e3c110400180b2239400581ef01ea4a4436c82b700b22e9c0178d050246042c086869700021ecc35783da801314bc06340018052002c86e83a50082000400482271f4a0b5435785e70d05002617482e70011010613b83510e820102017c4f900164a4436c82b700b22e9c01780630aa604ac08e8693023504ae03185530019018e2ab874100c604764cc80ff04ed00be00592910db20adc017811d0253154c498411d80b213e434b811b8d5e1b9a017c00b00b200bc08d811d0252030a08ec05909f2002c2a986eb084607bc07a837f0706047406d84610b160d341d49304823b154c81e411b805e154c593402f89f2002c0f780f525221b6415b8ba70aae1d041bf8383005e1624061402f84c2144c248851109260b142f0841d0f160ea416981f3005d044e8d8828b048904262a9897e800b127c002410396f2149c12840ff84c247bc65082610536483c07f83608137026c4e340ff83ee48da07ec2171d8903ee0c9848b14cd03360668dc681e730341c440ef8e8a14642e440ed8486275205ac1ad03b2266a048c0b5087a0242070c5291399037e353847f219a21e438485c30b8e42d2063c0310aad02b617c80ad002101ce0de8072817f10bc5ad40b38c9e0a8a058c67f0619029602e84ce811f07e44b4405f8986017a044c68b18b9005e00b8258810f002c1bb407b81e2106a038c839062901ae02e883a80d3011447f4007800e155a031c2e309910176005805d2392300c02e800b2392018c5fe81c30df61bf4063406380ba002c7c091c880bb0174031898b00d2428c086810b068a1b3c916812c80d3018c4c58225001601742ac825f2212037c2ae86c7064d018e02e815b01ea0e8a02ec00b126202ac07a805b00c6017407f40639a4e0614623405d815607bc0b1834707e63e1c35581bd00e61ae4193405b81ea072c9da4059882e0e8a028c41703dd0036028805918ca014477e80591bae00346b7810300b615ec02c8dd7037a3c1a02dc0511dfa0fcc77b405180b2375c0068d6f0206016c716805100ba3e7c006805b03010176031805b80b2375c78381bd0aa23c1c02c8dd7001a35bc02e87790f0a21642638ef107f6016c78380591bae00346b787790f0a21642638ef11e0602f428489cc80b7002c02d405d80b2375c0068d6f020604fc052899b00b715440b1800d1ef60672006cef700b601a42a8800d19fe039402c8dd7037201a402e8f031e0e14248bf84510e3a2e5400584970a2202cc38b819a801b01a402d85511e063c1c28480591bae06f40838bfb09463bb41f68427001a063400591c9191501a677e83f300d1017602e8eed09d63bf41f7806980b2375c0308f0680bb128c02e405f837a065a02ec4a90aad016e231812c80b3016c02e80591c5a017c034924127ba35ba034c05900c738b40d78f0680bf0164607405d80b2078202dc12d00b30164084923480b3016400580591ade05540f780f90541016602c805b09763bf477b83f3034235ba02dd14500b23c1c0e592411ade041477e814b19fe069c77b80e508a245843b9877d0149016678385511dee3c0c275850900aa069c0e5800b19fe0234072845122fe02fc38e87710f2605dc0828d6f139218f424b850e80ab13ac87a405181de3bda025c14b006a0fcc9e0403d89fa460201bc483052d005601e8be900b22fbc00a8035029d005600a8bc917da00dc5e181070352012c5de808d00a1012e00a8bc9006e2f0c0d48bed01de00f45f480550b961744025808701162ee4079805b00c61e4c02e81a3277e49ac25d879b1062017c5f5898f17e6112c284854b112205e202fcbed002a2f2402a93bf0f361fd4077803d17d201645f783ff006e2f0c023856507ce044c1e6822900be112c6488bd91eca059416082bf0575017601e805d17d1018e00a8bc90096021c0458bb901e6016c01b8bc303522fb4077879d2791016e01e806317d1012e00a8bc9006e2f0c0d48107007a2fa402380550ace15943a5879d00962ee4079808f00b6018e0c1805d88762fc202dc015179200dc5e181a917da03bc9e4404b82fe3e6a00ac03d17d201645f783ff17da00dc5e1804700aa159c2b28163020e) (ReplayFast.packedGroup 6 0xb618e802c8053002c167401b89de4ada001c0290e72000c00d8b1700424e3c0b88b6880371ce40018af700522c5c18586f500d61a949b1873f0e7a006c5a9861d271e2da4205830902a60d14345807316be11fc29a8f6117ca0e143e8821f0dc501ce0a98b170dea2bdc98684830b9e2ab494c81250262096c05187d50fae4ca44398b7126de1a742cc81fa80071cfc001828500e6000c035802902a609ac124887f04f23d82039c27f000700a4001802115ce05c49c78aee800701ac1a0873f0052000c010817102d201269c789cc8007000c9c78b0e80072c4c2f880210d0e3d841d080b9161201240018b0d0a72049c03c84b1221201cc6f74079876e0f14588859b0fc601ce28f89c080931a942e784eb212a442458884b10b360edc55f8339009101ae39e8029162a01ac9c78b6680d705bc4e9405f87c60082014c05f0e7a00a4020c00b03e100a6014805f0e7a0b14020405f80e601ac014805f21c6451408786b523d20d8a02fc06b0e7a0d1403980290aaa1cfc1a086f900f2017c2f1872906c619d434084890965017e16290070e3a1cdc98e86b504c2017a03cd00701ea03640698635012a4c72039c06b00e600a42aa83410e723ffc982407380d607ac39f8739003600a48038d05113e020a035c06b0b5600a41a08073063e02d2039c0290e721be498286750cf630bc026406ba00e16ac014873f068201ac92582250ab201cc27892b10192266a039d0f500060f8c51a406b80520d0439c86f903ae018c92093050cea19ec34091cd02b212ca031c4eb009901860de81c11991017e17c821505e60cac05f853900b333dc0dc8dcc805300a4026839d00420164014839d0e560d0437c823509d602ac87a81de80b300a402684eb00064da2014c39d07361cb41a0873d0df2155436c90eb0052259c8f8804100b2266c4d889c925be273202cc00100f2056c25886ab031e0244143872680830c9c02081f080530e6c1ce802925221554396873f06821ce437c8fff0962017c03c913300b2492c069886d012e02541b0845f02260e0c30780d480b312c4834889708ca0bac95685e908321a741968059237d017e1cd839d005215541a084b10db24a44396873903de2e9c15b80f520d2118444b846505d60ebc2f484190d3a43bc19682af00b34c941c140298db21cac39f873d0df2056c84f812303de1a7401489bf04d101461f98b92808f03fc13a89ac807711f410140358ece4aca016c3810019009600e802502da275a00ec01d13ad00960b08051070a1d741a2926104ce428c1b1867b0d0200ec1a0855505c100860168021146a009434b85f9004228d43a28025806a1c749c78a31008e14ec0124047808e0d14193805906823b7a02cc34502ad011e4cd8021146a4e3c518851f008d01268f590ac806b28ec0108561146900b60108a35005a158451d402d804228d41d58a3909f228dc34384eb145e4e3c5188915133500860168879004228e42f8803500921c2201ac021006900b6010802d006b4e3c51882a9147100b67a88821006a28dc9c78a31005a28bc99b820114760b1c516402d806a28dc0108a390be24e3c518935b145a3f7c51d873d211a4c5401683a0806b008402f887900b2284c02f803510fd017e51c86870be24e3c51882a90e05016651d86a1271e28c47a8933922d60096061935b14590086297838d004214bc06387390a1500869c780210a5e1a6c611800f0141008651b869b0c7614cc7508c2306ca28345098a19064e17d434586a50cd228cc8018021211228b401285990c3a32ac42b4049810e266a023c3ab147100d67b08279143100be43f888b219d00ae01581550aa631340b1802b0aa632740158553194a00ac2a98719192d00ae0f5802f02b6058c024802f133600ac649815b014a30ac082803502aa311c0b08c7f005e04f464f80e507e6011c22884c300e60b5c19d9098805700bc0aa815b133600ac0c48c2707e601844984049993230a40c4899a805f00bc0de8c9500b2058c0ad802f037606f408381b9008e069c0b0807f185a24c464d8c811822323c02b8c79047203c4940402f80b2069c0aa816102b6058c09e807f182a311461d8c4710ca1dfc3c1881f005e31240e18c3f0fb2312c02b8c390472310c61c803507e603c40ae901309820124620858b186d00be0178c0680b3055402c8553189901660de805880af40ec02b915280b3154c6524057a3aa0b04304846c805f06e40e08c488057311c0c48c14800300bc0158001001607bc94886d9056e016407a84bd00be015c0e0897e80af32ec0c28c12805f00ac000800b03de03d494886d9056e01645d38d05005e015c0088063199a31346e78de90066063411c8df10aa212a46fa8ded1bc211441f981510435018e02f8ed91906063477085511dc61c6476e402f801600ac0f780f51a0a00bc0e081bd199900be017804583723462017cd051be900ae00581ef01ea00ac0228d0500d600bc01bc1c3017500be00581ef01ea00bc2aa855300560114682938f00c6225c94886d9056e4b94035803700022e9c0cd800f1e9e0df488d827d0a3a0932022c03700164a4436c82b7008a06340c48c26808b00dc0c6802b00162e9c02c92910db20adc0f780dd01ea00dc06d8451008a15540858c1d1852307c11c81510382458445f8bda8217062401b40db831a)) (q (ReplayFast.packedGroup 6 0x1cc04f93a0812302440708147014a008406080ab1a0a02ea0a3c0c1004e0d042e040c18156009c0608091028e154c0008eff02b632a20a3c0a5004207040a3414982aa00020a3c0ab004e029401081bd000205540ad8cc3178a472430241179e1e06fc68c40e181560032013c02712d2029600581530156270405a80e10df24c3435a89b1014a26da070c00b012e27040a989d7123226da052c0970d1e0c1c13685f70bfa14644e780e1138d027e0418041814a027c020832703e205ac11080fb1ee6491c131825d1faa22243a8857f0a52045a017c8e1005d031e063802e800f001c01740ef81de00ba056c63b0159050e997802e814f029c0174139827200ba0a0c14d005d04fe197802e8133026401740b3816600ba09ec997005d01be037802e82770bd40174137a40e00ba09ac87b005d04ce970802e82631394017412b8b1e00ba094c73b005d04963f2802e823b18ec224411ba03a00ba039c63b00e504563a2802e822718b4017410d8c1200ba085c2ed005d040e32b802e81f71a1c19240c59b8206e467540b1884a0312037c30f0161019e0e086f2802f005c0374053836a014a017c9d100ce05ac01740ed8dde222c44488610ea2171438240e58dde3d7c90d887880cf0a14010403186ea00c2017d38f16c9003e01786ef001e218443c806681c3120c1e2869d0f8630bc85e40df86363372054c44b08a61cd4767408786ca021a002d1c9017602a49d8800527620d948e481b081a743d4026402381ea072c01140bf800602fa011d0e30046034a06ec99b117a0e5445140db89f20d1206cc22f0b11031603f800c817f1acc69840b58072272a030c06112e1019e32f90fc8073019c4eb80971382009c4e6803913a24cdc4448751049226ca01cc0670976009c31e89cd13ae025c05f80df01de0b3a013c0271ee600e44e84027816a1abc01340b5859e019e9c789cd00ce07b44cd40398072026a033c00300cd00b600189d6804f1d1404b802d0272272401389c6805b00b406c80ef139e02d417a816109fd02d634682c713ae27044d680c5136d00b605a812d0a060bd401640b58272271c04b89c9004f03bc4e080d9139e158c34680b50bfa1c2c44088791f6a4cec4eb89b10c424b5401340d98b66221206bc69d078a111417784ae819701fc050800c8193138400f40c78c4e4b848238595131e059a060c0ab01220032022c0451be902fe05a89c0817713b40f44009801203ea05cc00901d902d600481348157002411840a580120c22050c009133101ce0048072812f00244ea4095896e06bc0d48c48812300241bf40898872032c4f84087801204d44cc914b1381020e0018f5680ff00241c140718a3e2daa016c0090059019e004800b06fe05cc006405f9b12061464d403b83ae017a01cc50501c1003e3788f5121e21d7a004c00f001100c60a98020805340dc375911102cd001e2ae8995000e194a007c74300061d0404f8029001e019c0188b7516b60d3c56682850042040c1ca8847024e0304445403180ce003c3a0800303ce027c1a0861b0062182c34c831306ca00ec035871f111601fc0108071010600e406b408382d62b22038c071136501fe0a9800b00e300e44e9406b8186002c31e403b80061d0404f861b00ce00a40f3803b1f8e31cc1ca802080770d04018831306ca00a430386990c16000c3a0809f0c36019c4468801109600ec53f89d30a523dcc5a188d916a100ee446884b1002222c30d803914d626cc2948f7315862364562403990821f2c9b7928d011100c63a0834500ce003c014800303ce027c1a08031111a222c01d903f0f9621045b781ff15962d6403586c109c21a6c19a807116c631f429083b7022a00e2038c6f10a6e11fc5f286bc8063000c3a0809f00ce079c7e383950062008201dc067001e00a40018741013e1bc40f38341111622244208083257e01c41b2837b0e1a002c010839500fe2b3c53f83050076213a041c88b1082204c446884b207e22242f786f101061a242cd9079235a15bc1809313147a054c5648ac7046603c419e8021018611fc47b812705b21332041cacf16ba2d9c23f884e80ff223481f918900fe41e2038c9b3235a274a033c0030e82027c3a18af30c36003c5768af50de2079c55c806715e2020c577905708fe01c44454083936e002c01085450b5a27dc03fc3b709c231f2033c0030e82027c3a18af30c36003c5768af500520d0430586990c0e26dc538800b0042151499c888d1002212c0338af31ee614a457588d915d1019e4db800b004205ac577403980722b2c83c8ace807300e45b7857114fd00e6182806b067241e44dd83228063002c0a980290e821d0c1a089cf13a2274c8c683351359003e0149247068200c4007855880531d040018743068200e4033896b06260d94305809f00520b3c0108c0d09aa222c3e5884100fe05a4573407f813e0ccc55f936f06e6022201cc0030e8200e4033cb1500520b3c0b480208073000c3a0809f0de2079c3a1834112d601fc0418021181a18a426a91d11a364624446888b04720fcc07884e1207e41e41db80390d36431c85e84b1095e1b7c23e807100ce021c1998b0d11ee2c22043c917067d019e1a0806681071d04001802880ff2c449c48af080f30ea41af85b70bc617a4232401186820042039c0030e8d01ae344868b1595) (ReplayFast.packedGroup 6 0x4f149d88013003e00f436b8043006a007407482390066379469483f327b100766a98eb51d5a10ac00e4033847200ca01acd5f1daa24cc00e403381d200cc0298d8b1b0210ac028803480a703a4045807f04de259201ec0050076472407a81ef0056004c9e293b10086154c0088d93020a3b8c11c80e91e6e4a046c9401f800a00ec8e480f503de00ac00993c527621b6402b804300423a7c07e8dd50472041c02b8e9f01d235ac9408ef48033007c0794013810600f400286d9252200ec01080130aaa0214277806d01ea006436586d51286011200cc8070261004e01d800500ba004c02a910900bd004e01e8f3f06820364002803b00ba326c79580eb1e7e0d0479d842b25661db440787670efa00f408a92910d5e004c05e805308ea4be41f68f3d1e2e1b442d38585131e250c06a8deb20d200649d88d8880a70f241a0844b0c3a263c22189d7167601dc4ee4013807a1abc002803b00ba326c07592b30eda203c36c929100423c8c1f3801308ea3444225805b278a450c5cd8c1705920b3408e90c2807b00f404180531e5500f6041803c80ab00ec002802100ba37ac02f81b92762344201ec0050076014c79f834100e63cec02a805d1936022c075842b07aa4acc78b876d101e11ec239806507ce112c791898f058600f48848d8880bb1b649488021056e47240aa829e80ab06240c68d89077e326a029c00502c607bc07a92910db201b42aa80db05be008408b8045074a4424000807f0919008e00286d9228a214481e400980b64ec4071800501ea202c010802300120172026c02100464e3c0044047800a00840a480c1005900260108009096a01c2011c11923b2022200fc02304ce007a01dc6fd0df6023a002c021000a1bf437c83a510a500160268021000a015449440378002032a002c0632392008404880d30076025401b80bb000a014c02380ae80a70a0c16080f7017e01e201bc091004201fc000803709f2156201bc341094100760a5803c801f35cc0df8cb6800f00dc26f400184c2027c1a28001000e002c105800f00a60074765834103ba07641b18d050aaa3ffa029c09f0002003c08d8073068a001c00581a7054e09bc67c845d190609848a5828d0ba5003e007800704160004634800b00a6016c037801d01a2019a037c00104c2001c029836322963414007820b001631a41a2809f014a3b2c086806f068209943da4053800e082c0058001068a027c029808d022200740538eca811b003c003820b000231a400581db00cf1ed40f080730216044c04c4053801e001c105800b000231a4130914b06c619ec029801d01a2403c3da4053801e001c105800b000231a41a2809f014a3b2c086806f0aaa457c3da400780020d1404f800f0042001c02981bd1b8d014e0e18020800f003c01081c304c2003c04f83450002001c02d8021035e384a003c021000e007c02992e319e1014e0e481b719a1007e11590e2800f03340e481c7198100061a2809f000e341400f802100024ec41494001803e00840038d05068a027c00781b302b60004060802d130d007e0038385068a027c0078261069e069c00583990222007c029815b02460404188836106ca019c0058153271e00b40499319111226dc04b89d3139a1d4418280fb226e141c076406799f202340644053803e001c68281d4803f003c10581cf009a4e3c275806a800f0e1404f80a31366031c10583990222014c0e881cf000e01cc4eb861f13a61a2c9a5801e800f0d1404f82610dfa09bc03380071b9e387c09e87651eca320a003c5e1021a0d1404f86fd04de019c6e78e1f000e040c3b281211905019e1a2809d001e069c04f834f068200b4033879b0ef2078c6cc80191a69019e3c2879102f214dc28493cb1b95014e06383990222028c0078385068a027c1a780cf03aa03840078345013e019c0968e1f01520db40294067811a003c0d38345013e0d3c1a081290f2e1e4c3ba879d00ce385423b838681c30d1404f80a719f1033e0d381cd01c232b467c8cc10aaa033c67940e1811a03841a08555024a019c3b88793025305e40ba8509020a3572092ced11ab2033c6e440e1811a358408280c982ea1e5c3ba80671db1031e01080a3001e020c4eb80c18a7e15144e580aba48e2732053c9b3013e00b431189d3009a1a2c06440a3801600841a2809f0dfa028c1a08207097a05248e489868147002c0108345013e003c05580a7038a028c0a4831e8157002c1a2809f0dfa472435540a799ea062465640a39b96062468f400f801e002c01086fd013e0d14051800102b605546e681b919ee472417883411dc5028e007809f068a386c0058021052634140be8d5e801f027c1a28ee3014e020c04f89b304c201cc007811302160e6404c400f805a024c088801d2242222c3e980a3001e08649d789b68147188c52889d2801f00b400e8111068201cc4e98599136e448444588410d16024c36084e10fa61bf418280a3012e04cc4e584bf001e4e3c06381290171029e04f89b3014e01cc016809308ae1c8c44587d31082274c34582910b3202ac4db83050662086409940ab93660084053802d13a6115c049872311161f4c4e5812f136d029e1a2809f1dc502660929263068a027c00580a704c202ac0a180c10132498417f92a6818342dc088801d1d0e0bec4ba8f648157092c09b8212814b))) (q (q (ReplayFast.packedGroup 5 0x1c0de80050012003c01d91c900b64ec407a81ef00560ca4041938f01864d6c073400f8012008400381bd038233340048023000a008400381bd0382003a004c007000a15541a080030012004403983410042004c03085a500060d0402680068027011c0034011800e004c9c78010802702440108007037a070400292cb0002003c03f80a100b6027c10b401182560504061400f81221b64965800100fe028466191bf19de44240a4820f195e037c4d94007800a001c0aa910925221b6415b8033000a4a4400381550db20adc008800f070a442400984e10106006404b89d7139a007414e927d138e222429683fd0ea246c47ff80b7139d0076002800f0106001c008914521c60ea40a0810f04ce000403f83608033001400392472289004600e8005000e442494881550db20adc019400f800a001c01d91090022003c8e48032801f00440028007221200840078189003e06fc00c8f0c803f004401080072212003c0c480051a2a00662a981168023004400c8f0e80233d84003800500420d0400f8f0d037e004468a401f800a001c8848013003235cc78483f324d212ec8a24019800a3d840038155174e44240098021037e00940088ceb1a1a03c467b8cb70472041406e9280802300640104007802600ec0028021008600447b080072392007c01a803d007200940dd8dcd1b8208e4074804502f604149408de4808b4ec40024039802200f47528ddb004200ec00391c9003e010c009800527624f1401c817b1d9221c403e82390ef6012c784403d8042004401d80072392007c0098005174e056c0bd803910e221943bf876911fa37940dd8f088073004401080050aa637d40dd8f0e806b0084008803b000e472400f8005030a4ec40bd401f989206ec647401d816a491c0474011802600ec00286d9003e0d9401a91c901ea4ec402b81ef0056062c0088275135a03fc04840118022007201ac01f000a008401a8187031600f201ac005006a008200fc0050042007c0288035806a154c0224035802600140108061008a00e4027805307e603ac21592b30ece1db4407877d08f6219403980350d72056c5d380c500f601540a8814500b21b746f94055885603ac9598767103224da029cd0d0372379201cc0130076001401080f9077e3e1c36b803500b221943c1881f0fb2014c0dc8d0d1a2e0fcc49b92690d7200e40398001027e4aea029c8650f06207c0828ccb1bca0fcc49b926900d21ae401c80c500e600040594051803e00140108045068201840c68189007b013c1df8035996e06e4694401f800a00ec8e493b1003e00ce0848930803f001401d91c901ea07bc01586d900ae) (ReplayFast.packedGroup 4 0xc01380070282000438e807f068a02840208ec48007001c00189d6800f020c4eb8007002e02d40048385073226c44dc931911121d4404b89b305961f6c28c8365257e004a004c097000e005c05a80831396275c30d86a7136600246398889010e047a004c01713661a3c4e5808313ae1a9c31e80870691001e04b808313ae00640108545108622243a880070012003c1b2800c8013008400b8009268e26dc22b8ddc801f005c05a800921be42840564007803200842a2884311121d440068365000d00363ed89b2800f008400c8385003600240068701136e003c28c85451086222c3e9888d207e17c44d9800701620c1427c83192256273c19b80288037151442188890ea2222c40987d3111a212c353861b0be20b2c38188930cc2198c4db8127099644ac26683e903fa207200cc9cb002f005c0048483207a01d40408417007e006a00bc007001300b44d98017012e1f6c43c8f510d1e0244041861b00120d044db8e930d52115c8048c7305ca01aa00bc019005a005c04b401980120d04172401786824e3c009c9cb0d4e024405082610012186c3788365010626cc03589cd0e3e13e414e847f1116271c06b89cf11920c0c1b0400f81363dcc05c40098122000403980ca80070014001802f026a3d8400b80b4800f00dc04840058042)) (q (ReplayFast.packedGroup 2 0x2cec7f089e680270454414813a801f001c006800113661a3c07793930005000600480b5000226b2006c9b7271e001c006813901de003c00489cb139a271c7fb8753110644144d9400f8012185c001400d93a601240d38009139611fc343826f136600c403f801501c900260558003001214ec9ad89c88013) (ReplayFast.packedGroup 1 0x2002c0024001812e000400380108003000c003938f001a000409c80ef135a26cc34780130012003c4ee933f13d10026004800313e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27390 : (runProg 6 (evenMask 217) (s27390,get4 s27390 0) p27390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s27390 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,(R Z4881 u78 78),Z879,Z879⟩,⟨(R u68 Z1860 68),(R Z6592 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z7417 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3877,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1104,(R (R Z5125 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u57 Z2097 57),(R Z6836 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),Z7595,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R (R (R Z4262 u32 32) u90 90) u96 96),Z387,Z387⟩,⟨(R Z1234 u96 96),(R Z5477 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2285 112),(R Z7006 u111 111),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3177,Z7764,Z3177,Z3177⟩⟩,⟨⟨(R u13 Z655 13),Z4642,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5659,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2611 u113 113),(R (R Z7160 u104 104) u111 111),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u51 51),(R Z4965 u91 91),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1924,Z6738,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z7444,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z248,(R (R Z3988 u78 78) u90 90),Z248,Z248⟩,⟨Z1126,(R (R Z5235 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u106 Z2176 106),Z6879,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z7650,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4346 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1310,Z5534,Z1310,Z1310⟩,⟨Z2368,Z7043,Z2368,Z2368⟩,⟨(R Z3233 u64 64),(R (R Z7822 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z671,(R Z4742 u78 78),Z671,Z671⟩,⟨(R (R Z1600 u91 91) u96 96),Z5793,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2689 u51 51),(R Z7196 u104 104),(R Z2689 u51 51),(R Z2689 u51 51)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4999,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u104 104),Z6757,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2880 u64 64),(R Z7475 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z306,(R (R Z4070 u32 32) u96 96),Z306,Z306⟩,⟨Z1163,(R Z5331 u90 90),Z1163,Z1163⟩,⟨Z2194,Z6906,Z2194,Z2194⟩,⟨(R Z3075 u64 64),Z7692,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4456 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),(R (R Z5594 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,(R Z7079 u111 111),Z2418,Z2418⟩,⟨(R u112 Z3302 112),(R Z7849 u111 111),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u13 Z720 13),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u106 Z1743 106),Z6129,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2718,(R Z7235 u111 111),Z2718,Z2718⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z5035,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6790 u111 111),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2917 57),(R Z7521 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4166,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1192,(R Z5394 u90 90),Z1192,Z1192⟩,⟨Z2242,(R Z6958 u64 64),Z2242,Z2242⟩,⟨Z3098,(R Z7729 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z589 68),Z4502,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u77 77),(R (R Z5624 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z7127 u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,Z3359⟩,⟨⟨(R Z780 u48 48),(R Z4846 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1813,Z6493,Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z7271 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R Z4900 u78 78),Z888,Z888⟩,⟨(R u53 Z1879 53),Z6716,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2783 117),Z7430,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,Z5135,Z1110,Z1110⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6845 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z7637 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4284 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5509 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u13 Z2299 13),(R Z7021 u64 64),(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R Z3182 u64 64),(R (R Z7784 u104 104) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u13 Z659 13),Z4683,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1565,Z5696,Z1565,Z1565⟩,⟨(R u115 Z2648 115),(R Z7164 u111 111),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z4975,Z970,Z970⟩,⟨Z1937,Z6743,Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z7450 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z264,(R (R (R Z4000 u32 32) u78 78) u96 96),Z264,Z264⟩,⟨Z1131,(R (R Z5243 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u106 Z2180 106),Z6886,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3012 57),(R Z7666 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z514,(R Z4362 u91 91),Z514,Z514⟩,⟨Z1347,Z5553,Z1347,Z1347⟩,⟨(R u106 Z2379 106),(R Z7050 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3242,(R Z7832 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u13 Z706 13),(R Z4750 u78 78),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5816,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u115 Z2696 115),Z7200,(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z5004,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1976 u104 104),(R Z6761 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2894,Z7484,Z2894,Z2894⟩⟩,⟨⟨Z317,Z4107,Z317,Z317⟩,⟨Z1172,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1172,Z1172⟩,⟨Z2210,Z6913,Z2210,Z2210⟩,⟨Z3085,(R Z7702 u111 111),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4464 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5599 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R Z2423 u48 48),(R Z7089 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3317⟩,⟨⟨Z725,(R (R (R Z4827 u32 32) u78 78) u96 96),Z725,Z725⟩,⟨Z1765,Z6309,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z7242 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2029 u111 111),Z6795,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2922 57),Z7544,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4178,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6976 u104 104),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3102,(R Z7740 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u13 Z602 13),Z4542,(R u13 Z602 13),(R u13 Z602 13)⟩,⟨Z1506,(R (R Z5630 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2560,Z7133,Z2560,Z2560⟩,Z3376⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4851 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1827 4),Z6537,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R (R Z7282 u64 64) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4925,Z913,Z913⟩,⟨(R u117 Z1905 117),(R Z6728 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z7434,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R Z5196 u90 90),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z6862 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7642 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z7028 u111 111),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3200,(R Z7803 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z663,Z4714,Z663,Z663⟩,⟨Z1570,Z5723,Z1570,Z1570⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7170 u111 111),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨(R u4 Z980 4),(R (R Z4983 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1947,(R Z6747 u64 64),Z1947,Z1947⟩,⟨(R u117 (R u115 Z2844 115) 117),Z7461,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨Z277,(R Z4018 u78 78),Z277,Z277⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨(R u106 Z2184 106),Z6893,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3028 121),(R (R Z7677 u64 64) u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z532,Z4407,Z532,Z532⟩,⟨Z1363,Z5564,Z1363,Z1363⟩,⟨(R u112 Z2388 112),Z7069,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3259,(R Z7838 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z710,(R (R (R Z4771 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨(R u65 Z1692 65),Z5837,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2701 115),(R Z7209 u104 104),(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z5021,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1986,Z6781,Z1986,Z1986⟩,⟨Z2903,Z7501,Z2903,Z2903⟩⟩,⟨⟨Z327,(R Z4126 u90 90),Z327,Z327⟩,⟨Z1177,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1177,Z1177⟩,⟨Z2224,Z6935,Z2224,Z2224⟩,⟨Z3089,(R Z7718 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4468 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R (R Z5605 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u112 Z2493 112),Z7114,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3331⟩,⟨⟨Z748,(R (R (R Z4834 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨(R Z1790 u51 51),Z6361,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u53 Z2732 53),Z7248,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3862,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1081,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1081,Z1081⟩,⟨Z2046,Z6804,Z2046,Z2046⟩,⟨(R u121 Z2931 121),Z7567,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1218,Z1218⟩,⟨(R u112 Z2275 112),Z6983,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7753 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u13 Z615 13),Z4606,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1510,(R (R Z5641 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2585,Z7141,Z2585,Z2585⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R Z4858 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z6553,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7289 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z4953 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨(R u117 Z1913 117),Z6734,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,Z7440,Z2806,Z2806⟩⟩,⟨⟨(R Z225 u77 77),(R Z3978 u78 78),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1122,(R Z5213 u91 91),Z1122,Z1122⟩,⟨(R u106 Z2167 106),Z6874,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2977 121),(R Z7646 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z452,(R Z4322 u91 91),Z452,Z452⟩,⟨Z1300,(R (R Z5520 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2348,(R (R Z7035 u64 64) u111 111),Z2348,Z2348⟩,⟨Z3208,Z7810,Z3208,Z3208⟩⟩,⟨⟨Z667,(R (R Z4736 u78 78) u91 91),Z667,Z667⟩,⟨Z1593,Z5731,Z1593,Z1593⟩,⟨Z2666,Z7191,Z2666,Z2666⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3757,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4989 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z6752,Z1959,Z1959⟩,⟨(R u117 Z2848 117),Z7466,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z290,(R Z4038 u78 78),Z290,Z290⟩,⟨Z1154,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1154,Z1154⟩,⟨(R u106 Z2188 106),Z6899,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3052,(R Z7684 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4438 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1398,(R (R Z5587 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2414,Z7073,Z2414,Z2414⟩,⟨(R u112 Z3293 112),(R (R Z7842 u64 64) u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u13 Z716 13),(R (R Z4804 u78 78) u91 91),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R Z1734 u42 42),Z5989,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,Z7217,Z2706,Z2706⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),Z5028,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,Z6785,Z2001,Z2001⟩,⟨(R Z2910 u104 104),Z7510,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,⟨Z1181,(R Z5386 u90 90),Z1181,Z1181⟩,⟨(R Z2237 u111 111),(R Z6943 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3094,(R (R Z7722 u64 64) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,(R (R Z5619 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z7122 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3352⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4838 u78 78),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1802,Z6453,Z1802,Z1802⟩,⟨(R u117 Z2739 117),Z7261,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1098,(R (R Z5119 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2055 u48 48),(R Z6826 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2937 121),Z7579,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4238,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1230 u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6991 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7759,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u13 Z622 13),Z4626,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1520,(R (R Z5649 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2602,Z7150,Z2602,Z2602⟩,Z3412⟩,⟨⟨(R u65 Z849 65),(R Z4874 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z6565 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),Z7401,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z882,(R Z4882 u78 78),Z882,Z882⟩,⟨(R u68 Z1864 68),(R Z6692 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),Z7423,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3878,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1105,(R (R Z5126 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6838 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7604 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5478 u91 91),Z1235,Z1235⟩,⟨(R u112 Z2287 112),(R Z7008 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3179 u64 64),(R Z7765 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u13 Z656 13),Z4678,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5672,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u115 Z2644 115),(R Z7161 u104 104),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 Z950 115),(R (R Z4966 u32 32) u96 96),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1925,Z6739,Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z7447 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z249,(R (R Z3991 u78 78) u91 91),Z249,Z249⟩,⟨Z1127,(R (R Z5238 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u106 Z2177 106),(R Z6880 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),(R Z7651 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4354 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1311,Z5539,Z1311,Z1311⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7047 u104 104),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),(R Z7824 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z672,(R Z4743 u78 78),Z672,Z672⟩,⟨(R (R Z1601 u91 91) u96 96),Z5794,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2690 u51 51),Z7197,(R Z2690 u51 51),(R Z2690 u51 51)⟩,Z3475⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨(R u68 Z1004 68),Z5000,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u104 104),(R Z6758 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u64 64),(R (R Z7476 u104 104) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z311,(R (R Z4072 u32 32) u96 96),Z311,Z311⟩,⟨Z1164,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1164,Z1164⟩,⟨Z2196,Z6907,Z2196,Z2196⟩,⟨Z3076,Z7693,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5595 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2419,Z7080,Z2419,Z2419⟩,⟨(R u112 Z3304 112),(R (R Z7852 u64 64) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u13 Z721 13),(R Z4818 u78 78),(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R u106 Z1746 106),Z6193,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2721 53),(R Z7237 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z5052,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2026 u104 104),Z6791,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2918 57),(R Z7525 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4167,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5405 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6970 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3099,(R (R Z7731 u64 64) u111 111),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z590 68),Z4506,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u77 77),(R (R Z5626 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7128,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3372⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z4847 u78 78),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1818,Z6517,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7275 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z4903 u78 78),Z897,Z897⟩,⟨(R u53 Z1885 53),Z6720,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z7431 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),Z3883,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1113,Z5136,Z1113,Z1113⟩,⟨(R u121 Z2121 121),(R Z6847 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z7639,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4290 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u13 Z2308 13),(R Z7023 u104 104),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3183,(R Z7788 u111 111),Z3183,Z3183⟩⟩,⟨⟨(R u13 Z660 13),Z4686,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨Z1566,Z5717,Z1566,Z1566⟩,⟨(R u115 Z2649 115),(R Z7167 u111 111),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z4979 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z6744,Z1939,Z1939⟩,⟨(R u117 Z2835 117),Z7451,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z270,(R Z4002 u78 78),Z270,Z270⟩,⟨Z1132,(R (R Z5244 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u106 Z2181 106),Z6889,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3015 57),(R Z7672 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z515,(R (R Z4370 u32 32) u96 96),Z515,Z515⟩,⟨Z1349,Z5555,Z1349,Z1349⟩,⟨(R u106 Z2380 106),Z7051,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3244,(R (R Z7834 u104 104) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u13 Z707 13),(R (R Z4752 u78 78) u90 90),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,⟨(R u115 Z2697 115),(R Z7201 u64 64),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3800,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z5009,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,⟨Z2896,(R Z7485 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z321,Z4118,Z321,Z321⟩,⟨Z1174,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨Z2212,(R Z6914 u111 111),Z2212,Z2212⟩,⟨Z3086,(R Z7704 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4465 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2425 u48 48),(R Z7094 u64 64),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3319⟩,⟨⟨Z736,(R (R (R Z4829 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1787,Z6316,Z1787,Z1787⟩,⟨(R u53 Z2726 53),Z7244,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z6796,Z2033,Z2033⟩,⟨(R u57 Z2927 57),(R Z7555 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6979 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3103,(R Z7745 u111 111),Z3103,Z3103⟩⟩,⟨⟨(R u13 Z603 13),Z4590,(R u13 Z603 13),(R u13 Z603 13)⟩,⟨Z1507,(R (R Z5631 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2576,(R Z7134 u111 111),Z2576,Z2576⟩,Z3378⟩,⟨⟨(R u112 Z791 112),(R Z4855 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1828 4),Z6541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7284 u111 111),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u90 90),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1907 117),(R Z6730 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z7435,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3943,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R Z5200 u90 90),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z6870 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z7643,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4306 u90 90),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5517 u32 32) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z7030 u64 64),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3205,(R Z7806 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z664,Z4719,Z664,Z664⟩,⟨Z1571,Z5724,Z1571,Z1571⟩,⟨(R u115 (R Z2661 u113 113) 115),(R (R Z7171 u64 64) u111 111),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3753,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4985 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,Z6749,Z1948,Z1948⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z7462 u104 104),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4026 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1141,Z5277,Z1141,Z1141⟩,⟨(R u106 Z2185 106),(R Z6895 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u115 Z3036 115) 121),(R Z7681 u64 64),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4422 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,Z5565,Z1364,Z1364⟩,⟨(R u106 Z2391 106),Z7070,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3260 u111 111),(R (R Z7839 u64 64) u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z712,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z712,Z712⟩,⟨(R u65 Z1698 65),Z5872,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,Z7211,Z2703,Z2703⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,Z5025,Z1018,Z1018⟩,⟨Z1995,Z6782,Z1995,Z1995⟩,⟨(R Z2906 u104 104),Z7502,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z328,(R Z4130 u91 91),Z328,Z328⟩,⟨Z1178,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1178,Z1178⟩,⟨Z2230,Z6936,Z2230,Z2230⟩,⟨Z3091,(R Z7719 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u68 Z574 68),Z4470,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,(R (R Z5606 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u112 Z2496 112),(R Z7115 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3337⟩,⟨⟨(R Z752 u77 77),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1796,Z6409,Z1796,Z1796⟩,⟨(R u53 Z2735 53),Z7253,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3864,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z5102 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2051 u48 48),Z6819,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2933 121),Z7568,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨Z2276,Z6987,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7755 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u13 Z618 13),Z4610,(R u13 Z618 13),(R u13 Z618 13)⟩,⟨Z1517,(R (R Z5642 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2598,(R Z7142 u111 111),Z2598,Z2598⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R Z4868 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z6557 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R Z7290 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z4957 u91 91),Z938,Z938⟩,⟨(R u117 Z1914 117),Z6735,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R Z7441 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,(R Z3982 u78 78),Z228,Z228⟩,⟨Z1123,(R Z5214 u91 91),Z1123,Z1123⟩,⟨(R u106 Z2169 106),(R Z6875 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7647,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z461,(R Z4326 u91 91),Z461,Z461⟩,⟨Z1302,Z5523,Z1302,Z1302⟩,⟨Z2356,(R Z7036 u64 64),Z2356,Z2356⟩,⟨Z3209,(R Z7814 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z668,(R (R (R Z4738 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨Z1594,Z5751,Z1594,Z1594⟩,⟨Z2677,Z7192,Z2677,Z2677⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4990 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z6753,Z1968,Z1968⟩,⟨Z2859,(R Z7468 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z301,(R Z4042 u78 78),Z301,Z301⟩,⟨Z1158,(R (R Z5318 u90 90) u91 91),Z1158,Z1158⟩,⟨Z2189,(R Z6900 u64 64),Z2189,Z2189⟩,⟨Z3072,(R (R Z7686 u64 64) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4446 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1403,(R (R Z5589 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2415,(R Z7076 u104 104),Z2415,Z2415⟩,⟨Z3295,(R Z7843 u111 111),Z3295,Z3295⟩⟩,⟨⟨(R u13 Z717 13),(R (R Z4805 u78 78) u91 91),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1735,Z6016,Z1735,Z1735⟩,⟨Z2707,(R Z7224 u111 111),Z2707,Z2707⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3830,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z5032,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2016,(R Z6787 u104 104),Z2016,Z2016⟩,⟨(R Z2911 u104 104),(R Z7511 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z333,Z4146,Z333,Z333⟩,⟨Z1182,(R Z5387 u90 90),Z1182,Z1182⟩,⟨(R Z2238 u111 111),Z6944,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3095,Z7723,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z583 68),Z4491,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,(R (R Z5621 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7123,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3353⟩,⟨⟨(R Z756 u111 111),(R Z4840 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u115 Z1803 115),Z6456,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u117 Z2740 117),(R Z7262 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1100,(R (R Z5121 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2056 u48 48),(R Z6828 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2938 121),Z7586,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4242,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,(R Z5455 u91 91),Z1231,Z1231⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6992,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7760 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u13 Z623 13),Z4634,(R u13 Z623 13),(R u13 Z623 13)⟩,⟨Z1535,(R (R Z5650 u32 32) u96 96),Z1535,Z1535⟩,⟨(R Z2607 u113 113),(R Z7152 u104 104),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3413⟩,⟨⟨(R u65 Z851 65),(R Z4875 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z6568 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7403,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3684,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z885,(R Z4893 u78 78),Z885,Z885⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u117 Z2781 117),Z7424,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1107,Z5130,Z1107,Z1107⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6839,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,Z7633,Z2946,Z2946⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4266 u90 90),(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨(R u57 Z1239 57),(R Z5487 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R Z7015 u64 64),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R Z7766 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u13 Z657 13),Z4679,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1553,Z5676,Z1553,Z1553⟩,⟨(R u115 Z2645 115),(R (R Z7162 u64 64) u104 104),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u115 Z956 115),Z4967,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1931,Z6740,Z1931,Z1931⟩,⟨(R u53 Z2822 53),Z7448,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R (R (R Z3998 u32 32) u78 78) u96 96),Z250,Z250⟩,⟨Z1128,(R (R Z5239 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u106 Z2178 106),(R (R Z6882 u64 64) u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),(R Z7657 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,(R Z4355 u91 91),Z493,Z493⟩,⟨Z1313,Z5541,Z1313,Z1313⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7048,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R Z3235 u64 64),(R Z7827 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z678,(R Z4747 u78 78),Z678,Z678⟩,⟨(R (R Z1602 u91 91) u96 96),Z5795,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u115 Z2693 115),Z7198,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3793,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z5001,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1974 u104 104),Z6759,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2883 u64 64),(R Z7477 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z315,Z4086,Z315,Z315⟩,⟨Z1166,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1166,Z1166⟩,⟨Z2198,Z6908,Z2198,Z2198⟩,⟨Z3083,(R Z7694 u111 111),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4462 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5596 u32 32) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2420,(R Z7081 u64 64),Z2420,Z2420⟩,(R u112 Z3307 112)⟩,⟨⟨Z723,(R Z4825 u78 78),Z723,Z723⟩,⟨(R u106 Z1755 106),Z6196,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2722 53),Z7238,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z5055,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6792 u64 64),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2920 57),(R Z7528 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4174,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,(R Z5416 u90 90),Z1205,Z1205⟩,⟨(R Z2266 u42 42),Z6971,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3100,Z7737,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z592 68),Z4530,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R (R Z5628 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7131 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3373⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4848 u78 78),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),(R Z6521 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R (R Z7280 u104 104) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z903,(R (R Z4908 u32 32) u96 96),Z903,Z903⟩,⟨(R u117 Z1900 117),(R Z6725 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z7432,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3884,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1116,Z5168,Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z6852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7640 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5512 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,(R (R Z7024 u104 104) u111 111),Z2316,Z2316⟩,⟨Z3197,(R Z7791 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u13 Z661 13),Z4690,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1568,Z5721,Z1568,Z1568⟩,⟨(R u115 Z2658 115),Z7168,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z4980 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1942,(R Z6745 u111 111),Z1942,Z1942⟩,⟨(R u117 Z2836 117),(R Z7452 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4006 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z5245 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u106 Z2182 106),Z6890,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),(R (R Z7675 u104 104) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z517,(R (R Z4372 u32 32) u96 96),Z517,Z517⟩,⟨Z1353,Z5556,Z1353,Z1353⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7052 u64 64),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3246,(R Z7835 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u13 Z708 13),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R u1 Z1663 1),Z5833,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2698 115),Z7204,(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5010,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1982,(R Z6763 u64 64),Z1982,Z1982⟩,⟨Z2898,(R Z7486 u111 111),Z2898,Z2898⟩⟩,⟨⟨Z322,Z4120,Z322,Z322⟩,⟨Z1175,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1175,Z1175⟩,⟨Z2215,(R Z6916 u64 64),Z2215,Z2215⟩,⟨Z3087,(R Z7706 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4466 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2426 u48 48),Z7108,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3321⟩,⟨⟨Z737,(R (R (R Z4830 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨(R Z1788 u51 51),Z6336,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u53 Z2728 53),(R Z7245 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z5079 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2034,Z6798,Z2034,Z2034⟩,⟨(R u57 Z2929 57),Z7562,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4190 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨(R u106 Z2271 106),(R Z6981 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3104,(R Z7747 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u13 Z606 13),Z4591,(R u13 Z606 13),(R u13 Z606 13)⟩,⟨Z1508,(R (R Z5639 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2581,Z7135,Z2581,Z2581⟩,Z3380⟩,⟨⟨(R u112 Z793 112),(R Z4856 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1831 4),(R Z6545 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R Z7286 u64 64),Z2753,Z2753⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z4940 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1909 117),Z6731,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),(R Z7438 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3959,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1120,(R Z5202 u90 90),Z1120,Z1120⟩,⟨(R u106 Z2164 106),(R (R Z6871 u104 104) u111 111),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2974 121),Z7644,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,(R (R (R Z4318 u32 32) u91 91) u96 96),Z440,Z440⟩,⟨Z1290,(R (R Z5518 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2346 u77 77),(R Z7031 u111 111),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3206,(R (R Z7807 u64 64) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z665,Z4722,Z665,Z665⟩,⟨Z1572,Z5729,Z1572,Z1572⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7172 u64 64),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3754,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4987 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,Z6750,Z1949,Z1949⟩,⟨(R u117 Z2846 117),Z7464,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4034 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1146,Z5281,Z1146,Z1146⟩,⟨(R u106 Z2186 106),Z6897,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3037 121),(R Z7682 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R (R Z4426 u32 32) u96 96),Z541,Z541⟩,⟨Z1365,Z5576,Z1365,Z1365⟩,⟨Z2412,Z7071,Z2412,Z2412⟩,⟨(R Z3261 u111 111),(R (R Z7840 u104 104) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z714,(R (R Z4796 u78 78) u90 90),Z714,Z714⟩,⟨(R u65 Z1700 65),Z5914,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R Z7212 u111 111),Z2704,Z2704⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3827,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,Z5026,Z1023,Z1023⟩,⟨Z1998,Z6783,Z1998,Z1998⟩,⟨(R Z2908 u104 104),Z7504,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z329,(R (R Z4138 u32 32) u96 96),Z329,Z329⟩,⟨Z1179,(R Z5355 u90 90),Z1179,Z1179⟩,⟨Z2235,Z6937,Z2235,Z2235⟩,⟨Z3092,(R (R Z7720 u104 104) u111 111),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,(R (R Z5607 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u112 Z2499 112),(R Z7117 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3341⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u115 Z1797 115),(R Z6425 u104 104),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2736 53),(R Z7254 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1090,(R (R Z5115 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2052 u48 48),(R Z6823 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2934 121),Z7576,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1224,Z1224⟩,⟨Z2278,Z6988,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7756 u104 104) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u13 Z620 13),Z4614,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨Z1518,(R (R Z5647 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2599,(R Z7144 u64 64),Z2599,Z2599⟩,Z3386⟩,⟨⟨(R u65 Z843 65),(R Z4872 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R Z6560 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u51 51),(R Z4958 u91 91),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u117 Z1917 117),Z6736,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z7442,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z242,(R Z3984 u78 78),Z242,Z242⟩,⟨Z1124,(R (R Z5222 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u106 Z2174 106),(R Z6877 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7648,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4334 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1305,Z5531,Z1305,Z1305⟩,⟨Z2357,Z7038,Z2357,Z2357⟩,⟨Z3211,(R Z7817 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z669,(R Z4739 u78 78),Z669,Z669⟩,⟨Z1595,Z5790,Z1595,Z1595⟩,⟨Z2683,Z7193,Z2683,Z2683⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z4994,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,Z6754,Z1969,Z1969⟩,⟨Z2875,(R Z7471 u111 111),Z2875,Z2875⟩⟩,⟨⟨Z302,(R Z4047 u78 78),Z302,Z302⟩,⟨Z1160,(R (R Z5319 u90 90) u91 91),Z1160,Z1160⟩,⟨Z2190,Z6902,Z2190,Z2190⟩,⟨(R Z3073 u64 64),Z7688,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4454 u32 32) u96 96),Z546,Z546⟩,⟨Z1404,(R (R Z5590 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2416,Z7077,Z2416,Z2416⟩,⟨(R u112 Z3296 112),(R Z7846 u111 111),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u13 Z718 13),(R (R Z4810 u78 78) u91 91),(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R Z1736 u42 42),Z6061,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2709,Z7228,Z2709,Z2709⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),Z5033,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2022,Z6788,Z2022,Z2022⟩,⟨(R u57 Z2914 57),(R Z7516 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,⟨Z1186,(R Z5391 u90 90),Z1186,Z1186⟩,⟨(R Z2240 u111 111),Z6949,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3096,(R Z7726 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z586 68),Z4498,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u77 77),(R (R Z5622 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7124,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3355⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4841 u78 78),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u115 Z1805 115),(R Z6481 u111 111),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u117 Z2741 117),(R Z7264 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1101,(R (R Z5123 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2083,(R Z6833 u104 104),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7588,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R Z5473 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2282 106),Z6997,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7762 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u13 Z653 13),Z4636,(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5651 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2608 u113 113),Z7156,(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3415⟩,⟨⟨(R Z859 u113 113),(R Z4879 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1854 68),Z6588,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7405 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,(R Z4899 u78 78),Z887,Z887⟩,⟨(R u53 Z1874 53),Z6714,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),(R Z7428 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1108,Z5134,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6844,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),Z7634,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4278 u90 90),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u57 Z1242 57),(R Z5497 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2296,Z7018,Z2296,Z2296⟩,⟨(R Z3181 u64 64),(R (R Z7767 u64 64) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u13 Z658 13),Z4682,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1564,Z5683,Z1564,Z1564⟩,⟨(R u115 Z2647 115),Z7163,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4971,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1935,(R Z6742 u104 104),Z1935,Z1935⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7449,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z257,(R (R (R Z3999 u32 32) u78 78) u96 96),Z257,Z257⟩,⟨Z1129,(R (R Z5241 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u106 Z2179 106),(R Z6883 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3011 57),(R Z7661 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z512,(R Z4358 u91 91),Z512,Z512⟩,⟨Z1346,Z5551,Z1346,Z1346⟩,⟨(R u112 Z2377 112),Z7049,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3237,(R (R Z7831 u64 64) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z705,(R Z4749 u78 78),Z705,Z705⟩,⟨(R Z1603 u96 96),Z5815,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 Z2694 115),(R Z7199 u111 111),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3797,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5003,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,Z6760,Z1975,Z1975⟩,⟨Z2890,(R Z7483 u111 111),Z2890,Z2890⟩⟩,⟨⟨Z316,Z4090,Z316,Z316⟩,⟨Z1167,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1167,Z1167⟩,⟨Z2207,(R Z6911 u104 104),Z2207,Z2207⟩,⟨Z3084,(R Z7696 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4463 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5597 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2421,Z7085,Z2421,Z2421⟩,(R Z3312 u96 96)⟩,⟨⟨Z724,(R (R (R Z4826 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1761,(R Z6224 u111 111),Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z7239,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z5056,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6794,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2921 57),(R Z7540 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4175,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2267 u48 48),Z6972,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3101,(R Z7738 u111 111),Z3101,Z3101⟩⟩,⟨⟨Z595,Z4538,Z595,Z595⟩,⟨Z1505,(R (R Z5629 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7132,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3375⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4850 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u4 Z1825 4),Z6533,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R Z7281 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u90 90),(R (R Z4924 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1903 117),Z6727,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R Z7433 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1117,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1117,Z1117⟩,⟨(R u121 Z2125 121),(R Z6853 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z7641,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u111 111),(R (R Z7026 u64 64) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3199,(R (R Z7795 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u13 Z662 13),Z4692,(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1569,Z5722,Z1569,Z1569⟩,⟨(R u115 Z2659 115),(R Z7169 u64 64),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z4982 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1945,Z6746,Z1945,Z1945⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7458 u111 111),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4014 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,(R (R Z5246 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u106 Z2183 106),Z6891,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u115 Z3027 115) 121),(R Z7676 u104 104),(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨Z526,Z4386,Z526,Z526⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7068,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3258 u111 111),(R (R Z7837 u104 104) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u13 Z709 13),(R Z4765 u78 78),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R u65 Z1689 65),Z5836,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2700 115),Z7205,(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z5011,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,Z6780,Z1984,Z1984⟩,⟨Z2900,(R (R Z7487 u64 64) u111 111),Z2900,Z2900⟩⟩,⟨⟨Z323,Z4122,Z323,Z323⟩,⟨Z1176,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1176,Z1176⟩,⟨Z2219,Z6934,Z2219,Z2219⟩,⟨Z3088,(R Z7717 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4467 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R (R Z5604 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2492 112),(R Z7112 u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3323⟩,⟨⟨Z739,(R (R (R Z4832 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨(R Z1789 u51 51),(R Z6340 u111 111),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u53 Z2729 53),(R Z7247 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R Z5080 u90 90),Z1076,Z1076⟩,⟨Z2042,(R Z6800 u104 104),Z2042,Z2042⟩,⟨(R u121 Z2930 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4202 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1215,Z1215⟩,⟨(R u112 Z2274 112),Z6982,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7751 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u13 Z609 13),Z4598,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1509,(R (R Z5640 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2582,(R Z7136 u64 64),Z2582,Z2582⟩,Z3382⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4857 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),Z6549,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z7287 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u90 90),(R Z4949 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u117 Z1911 117),Z6733,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2805,Z7439,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z214 65),(R Z3973 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1121,Z1121⟩,⟨(R u106 Z2166 106),(R (R Z6873 u64 64) u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7645,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z446,(R (R (R Z4319 u32 32) u91 91) u96 96),Z446,Z446⟩,⟨Z1299,(R (R Z5519 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z7034 u111 111),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3207,(R Z7809 u111 111),Z3207,Z3207⟩⟩,⟨⟨Z666,Z4726,Z666,Z666⟩,⟨Z1573,Z5730,Z1573,Z1573⟩,⟨(R u115 (R Z2665 u113 113) 115),Z7190,(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4988 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,Z6751,Z1957,Z1957⟩,⟨(R u117 Z2847 117),(R Z7465 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R Z4035 u78 78),Z281,Z281⟩,⟨Z1150,Z5282,Z1150,Z1150⟩,⟨(R u106 Z2187 106),(R Z6898 u111 111),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u115 Z3039 115) 121),Z7683,(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4434 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,Z5585,Z1394,Z1394⟩,⟨Z2413,Z7072,Z2413,Z2413⟩,⟨(R Z3263 u111 111),(R (R (R Z7841 u64 64) u104 104) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z715,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z715,Z715⟩,⟨Z1712,Z5981,Z1712,Z1712⟩,⟨Z2705,Z7213,Z2705,Z2705⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3828,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z5027,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2000,Z6784,Z2000,Z2000⟩,⟨(R Z2909 u104 104),(R Z7509 u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z330,Z4142,Z330,Z330⟩,⟨Z1180,(R Z5384 u90 90),Z1180,Z1180⟩,⟨(R Z2236 u111 111),(R Z6940 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3093,(R Z7721 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z580 68),Z4482,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,(R (R Z5617 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z7118,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3351⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u115 Z1799 115),Z6449,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u117 Z2737 117),(R Z7256 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1097,(R (R Z5118 u32 32) u96 96),Z1097,Z1097⟩,⟨(R Z2054 u48 48),Z6825,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2935 121),Z7578,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4230,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6989 u111 111),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7758 u64 64) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4618,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1519,(R (R Z5648 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2601,(R Z7146 u104 104),Z2601,Z2601⟩,Z3390⟩,⟨⟨(R u65 Z845 65),(R Z4873 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z6561,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),Z7400,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u51 51),(R Z4963 u91 91),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1919,Z6737,Z1919,Z1919⟩,⟨(R u53 Z2810 53),(R Z7443 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z243,(R (R Z3986 u78 78) u90 90),Z243,Z243⟩,⟨Z1125,Z5224,Z1125,Z1125⟩,⟨(R u106 Z2175 106),(R Z6878 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,(R Z7649 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R Z464 u42 42),(R Z4338 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1306,Z5533,Z1306,Z1306⟩,⟨Z2358,Z7042,Z2358,Z2358⟩,⟨(R Z3232 u64 64),(R Z7819 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z670,(R Z4740 u78 78),Z670,Z670⟩,⟨Z1599,Z5792,Z1599,Z1599⟩,⟨Z2684,Z7194,Z2684,Z2684⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4998,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,Z6755,Z1970,Z1970⟩,⟨Z2878,Z7472,Z2878,Z2878⟩⟩,⟨⟨Z303,(R (R Z4069 u32 32) u96 96),Z303,Z303⟩,⟨Z1161,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1161,Z1161⟩,⟨Z2193,Z6903,Z2193,Z2193⟩,⟨(R Z3074 u64 64),(R Z7691 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4455 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2417,Z7078,Z2417,Z2417⟩,⟨(R u112 Z3298 112),(R (R Z7847 u64 64) u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u13 Z719 13),(R (R Z4812 u78 78) u91 91),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R Z1738 u42 42),(R Z6100 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2710,(R Z7232 u104 104),Z2710,Z2710⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z5034,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6789,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2916 57),Z7520,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4158,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,(R Z5393 u90 90),Z1189,Z1189⟩,⟨(R Z2241 u111 111),Z6957,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3097,(R Z7727 u111 111),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z587 68),Z4499,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u77 77),(R (R Z5623 u32 32) u96 96),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7125 u111 111),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3357⟩,⟨⟨(R Z779 u32 32),(R Z4845 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u115 Z1808 115),(R Z6492 u64 64),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u117 Z2743 117),(R Z7269 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1102,(R (R Z5124 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6835,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z7593,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4254 u90 90) u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1233 u96 96),(R Z5475 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2284 106),(R Z7000 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3158,(R Z7763 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z654 13),Z4638,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5652 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R Z2610 u113 113),(R Z7159 u104 104),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3417⟩,⟨⟨Z864,(R Z4880 u78 78),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z6589 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),Z7409,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27390 ok27390)
