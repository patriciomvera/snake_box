import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s32011 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 981883680853491740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 8486466146488078221370) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 140752723771472) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907596) (lf 1080989262411497500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 1144037459110920276) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 6789122476433113088020) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 8265123224305089069100) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1022435872199081998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 1153018272636338212) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 119855693643860) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341883) (lf 8043699249423435006004) (lf 8523341883) (lf 8523341883)) (node (lf 193520556703776) (lf 1022418281489170468) (lf 193520556703776) (lf 193520556703776)) (lf 3227913))) (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 1135009369000722460) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 98964972404764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 8264925065921484406828) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 9298167939321234718810) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 140752253517844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980840614172431630340) (lf 963869285229969460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 9298239971626505338924) (lf 12416508055) (lf 12416508055)) (node (lf 15101272279) (lf 1022431474555158548) (lf 15101272279) (lf 15101272279)) (node (lf 140753059381432) (lf 1153022671488221232) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12819112079) (lf 1144037459580928096) (lf 12819112079) (lf 12819112079)) (node (lf 4228325425) (lf 8855401024664405458996) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474209) (lf 124809335062566) (lf 141302345474209) (lf 141302345474209)) (lf 3277077))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 1026933971449659420) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1144026463994544204) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 7231916387398939181068) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 123151744991237) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 8043618180232095678508) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579089) (lf 9372081021903331885156) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 1153009475872096282) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 102263641767994) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1044959918186889238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153060609606975708) (lf 1153049059767681072) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830173) (lf 783720896249823260) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 9371981916323250487348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022425979412856888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326241))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3020251149) (lf 1035945568885194780) (lf 3020251149) (lf 3020251149)) (node (lf 121510062301325) (lf 9298140911126400680014) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 7674638246268285353998) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 837764097616855084) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 8043708252224643252268) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153022670414479392) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 112159112200268) (lf 14563942553) (lf 14563942553)) (node (lf 8389091381) (lf 9298239972726016966702) (lf 8389091381) (lf 8389091381)) (node (lf 1843415) (lf 1022407286104293408) (lf 1843415) (lf 1843415)) (node (lf 17249067233) (lf 8560226107782356140102) (lf 17249067233) (lf 17249067233))) (node (node (lf 88253503491431971867082756) (lf 918829986595848220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 8265069188806141919290) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1044959921273897028) (lf 1908841) (lf 1908841)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1080962874132037660) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 138003475005528) (lf 893027) (lf 893027))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 1135033558256893980) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197967) (lf 1144040757645852756) (lf 13893197967) (lf 13893197967)) (node (lf 17114718383) (lf 7969714097152671875092) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 963865986829303854) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 9298140892434703007788) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384919) (lf 140754333843470) (lf 14564384919) (lf 14564384919)) (node (lf 17248985273) (lf 7305793448880598712356) (lf 17248985273) (lf 17248985273))) (node (node (lf 1946378253) (lf 131950321729620) (lf 1946378253) (lf 1946378253)) (node (lf 1564859) (lf 8043708256622689763380) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 1022425978070679588) (lf 17248821469) (lf 17248821469)) (lf 3178765))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 963882476215304220) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 9371981919621785370682) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 6493947545257412608012) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017453136398098436) (lf 102263641554972) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858317001) (lf 9298194960918998990938) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347153) (lf 990879889018322966) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954128022) (lf 8043591159733843034158) (lf 104465954128022) (lf 104465954128022)) (node (lf 1008925627905540248) (lf 140752723279892) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 7674728336952530599984) (lf 1007707) (lf 1007707))) (node (node (lf 12819062935) (lf 1135032459349426276) (lf 12819062935) (lf 12819062935)) (node (lf 466977) (lf 8855419039062914973748) (lf 466977) (lf 466977)) (node (lf 141302345375905) (lf 1022418282294476848) (lf 141302345375905) (lf 141302345375905)) (lf 3227927))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 1144027563506122780) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 9371909871923351961676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 1153025967607234572) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 125353386082332) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849709) (lf 8855274919476792344620) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 1022398488668962828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 1153035864151556122) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 1008908577555300357) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1080959575597416494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 1022407285701640218) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141422) (lf 1153030368606601272) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15100813465) (lf 927836086473162780) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 7600977394952135344186) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1044959920468590648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3441009) (lf 1384583) (lf 1384583)) (node (lf 3020201997) (lf 1008926169741606940) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 9371972923417646891086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 1153025967741452302) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 94566926155820) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 963864884029325356) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 140752723214348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 1153030366995988512) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 1035940073407561804) (lf 50031738724379) (lf 50031738724379)) (node (lf 434221) (lf 837768492375031860) (lf 434221) (lf 434221)) (node (lf 14698602703) (lf 1022421579755667488) (lf 14698602703) (lf 14698602703)) (node (lf 17248952545) (lf 140752254074968) (lf 17248952545) (lf 17248952545))) (node (node (lf 125905692565667) (lf 981880382318559260) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 9298086856935755857978) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 927843783054671900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 9298140900131284402234) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 127558584336488) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1144052852273938460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 9298140915524447191126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856913489) (lf 990882087907393556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 9298167914032467279916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 972895731106496662) (lf 1022407285298987028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248887001) (lf 8560081975002093977638) (lf 17248887001) (lf 17248887001))) (node (node (lf 1946329101) (lf 1035945570965700694) (lf 1946329101) (lf 1946329101)) (node (lf 17114325179) (lf 963869282075836468) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 138003474579492) (lf 15101272225) (lf 15101272225)) (lf 3326221))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 1035940071326973980) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 927853679062138956) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 990876589812301836) (lf 1859787) (lf 1859787))) (node (node (lf 774698310208405636) (lf 113258757996572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 8264952087519248678956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595529) (lf 9371972933313251541088) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1153022669743390742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1252013892092182534) (lf 1135006071070359604) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 7896044228741662457902) (lf 1515577) (lf 1515577)) (node (lf 1558312547386998810) (lf 1022407285433204758) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056411) (lf 990900781484392496) (lf 2056411) (lf 2056411))) (node (node (lf 1564827) (lf 1080990363332509798) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 8486511179185817124916) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 120958091026480) (lf 1876195) (lf 1876195)) (lf 3162395))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 125351037141020) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 9371981929517390020684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 140752253452300) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 138547391594524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 918828887621337132) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855446076609772716176) (lf 1022407284762116108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 6789194540624220913696) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 1026922978682372154) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 9298122879135705120814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520908) (lf 1022424877887946778) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902529086) (lf 990906279982137406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 1008900880973791260) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8265060181606887161914) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1022431477373730878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227943))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 1135026961187029020) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1008923970718318676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 1026915282100977708) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1080958476085788716) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 1022401787338113038) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 990910676015448096) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627475) (lf 113258623828046) (lf 12550627475) (lf 12550627475)) (node (lf 1024045) (lf 8412553066105004310580) (lf 1024045) (lf 1024045)) (node (lf 1761487) (lf 1022435873407041568) (lf 1761487) (lf 1761487)) (lf 3260675)) (node (node (lf 125906229502117) (lf 1080959575597105180) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1008908577555513402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960214593576) (lf 140752723689542) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1008908577555300380) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9298167921729048674362) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 140754334580840) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 94567060045852) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 7600842279266732589100) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 9371972927815693402198) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 990896381558767636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 837768495797583924) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 9298185928430976794668) (lf 12819308723) (lf 12819308723)) (node (lf 103971162662587912732344344) (lf 1022421578950361108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753864818904) (lf 7010591507102250238000) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1319067) (lf 1080983766262743130) (lf 1319067) (lf 1319067)) (node (lf 17114325167) (lf 1080962874132299828) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1022413883576811558) (lf 123709890961617) (lf 123709890961617)) (lf 3260687))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 113255335444508) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 1026932871938080844) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 7674566187574735667212) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 9060384796) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 7527109346167288709164) (lf 3288719405) (lf 3288719405)) (node (lf 123709085556937) (lf 9298240000213807661152) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 7010483408616565243930) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 918836587491065914) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 8855274920576303972398) (lf 1515689) (lf 1515689)) (node (lf 14832853147) (lf 1022431474689376278) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 1153035865627951152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 1135039056419192944) (lf 1564815) (lf 1564815)) (node (lf 14161584323) (lf 8486529193584326639668) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (lf 3178785))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 139646433132572) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 8412679181188222074958) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 7674566188674247294990) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 139646432673799) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 9298077842039919706156) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 1022421578413490188) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1153018272367902752) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 1135009369739460666) (lf 10805780629) (lf 10805780629)) (node (lf 483357) (lf 9298140893534214635566) (lf 483357) (lf 483357)) (node (lf 17114603739) (lf 124809334964250) (lf 17114603739) (lf 17114603739)) (node (lf 17249067261) (lf 140752253861950) (lf 17249067261) (lf 17249067261))) (node (node (lf 8338730055520019054755) (lf 1135001672419213340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9371864826031473524794) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166999238) (lf 1022425980218163268) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457327))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 1080987063388209180) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 1008926169741606996) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6493947549655459119124) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 1135001673023848492) (lf 14027071633) (lf 14027071633)) (node (lf 3825639461) (lf 8412679162496524402732) (lf 3825639461) (lf 3825639461)) (node (lf 48934106488855) (lf 1022413881966198798) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 1153049058693939232) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698373275) (lf 1080977169192976462) (lf 14698373275) (lf 14698373275)) (node (lf 8389042205) (lf 9371783757939645825076) (lf 8389042205) (lf 8389042205)) (node (lf 1843297) (lf 140752723378208) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 918833285130780700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1144016568389894202) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 124809335406672) (lf 132506789404841) (lf 132506789404841)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 10847144904496058220550) (lf 1008905279020367900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 140751448006736) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 1135032458745249820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858267791) (lf 1144039658134208596) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 7010483405318030360596) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 918829990421299246) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 8412697176895033917484) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384979) (lf 124809334865934) (lf 14564384979) (lf 14564384979)) (node (lf 7986798679) (lf 990893084097576996) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830107) (lf 123154228576340) (lf 2214830107) (lf 2214830107)) (node (lf 8523341871) (lf 8265060178308352278580) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401054597152) (lf 1022421580024102948) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260681))) (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1144016568389681180) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 9371972912422530613306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 98959536390151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 8412499018511429255212) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 9371954915616207143002) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363505) (lf 1153049057888632852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840616371656237060) (lf 981883683739484212) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819259559) (lf 9372026947921477763116) (lf 12819259559) (lf 12819259559)) (node (lf 14564384921) (lf 1022435872601735188) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 7969849220534656024624) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 1035953267547095140) (lf 1319055) (lf 1319055)) (node (lf 4228325409) (lf 9298122882434240004148) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441489) (lf 1044959919260631078) (lf 141302345441489) (lf 141302345441489)) (lf 3326229))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 3154468899) (lf 1035941170838618140) (lf 3154468899) (lf 3154468899)) (node (lf 8043708269824413548682) (lf 8412679180088710447180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 990888684440387596) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593105863934074886) (lf 123154228576284) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91882494582086001678942224) (lf 8264979109117012951084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 9372026979807314968678) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 990888685379911706) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 963872583764852794) (lf 5972893719) (lf 5972893719)) (node (lf 4228341787) (lf 9298086850338686091310) (lf 4228341787) (lf 4228341787)) (node (lf 123709890977997) (lf 140752723296278) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606910172) (lf 7674701319752812838968) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6509830169) (lf 810742494416699420) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022431476971077688) (lf 128108474179749) (lf 128108474179749)) (lf 3178789))) (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 3288703013) (lf 1080981565829988380) (lf 3288703013) (lf 3288703013)) (node (lf 130306155323533) (lf 8855446074954330406990) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 990888684574605326) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 837764097751072812) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 8412643133699505373228) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1022435872064864268) (lf 14430134419) (lf 14430134419)) (node (lf 1126034062429536434) (lf 990896382364074016) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14564139161) (lf 963882479369502796) (lf 14564139161) (lf 14564139161)) (node (lf 3959791645) (lf 9372026949020989390894) (lf 3959791645) (lf 3959791645)) (node (lf 17114603727) (lf 1022408385615937568) (lf 17114603727) (lf 17114603727)) (node (lf 17249050865) (lf 140752253927494) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274378863047984037892) (lf 927837185984806940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 8412643141396086767674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 140752723673156) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)))) (node (node (node (node (lf 286727) (lf 3440975) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 1135006070465789980) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 8412697184591615311930) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1044959922616074328) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 1144040757645852700) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 1135039055815114836) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 990879888884105236) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 981880385204600878) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9371927868729675431980) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1022399588717477908) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 990899681167441956) (lf 16443580633) (lf 16443580633))) (node (node (lf 18143888187405) (lf 138547391594580) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 8265069185507607035956) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 1022431475628900388) (lf 15101304993) (lf 15101304993)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 981896874993221660) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 9298239979323086733370) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 6789095450437302304780) (lf 2056431) (lf 2056431))) (node (node (lf 95117487743115) (lf 112155286536199) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 810742496564248620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573325) (lf 9298239996915272777818) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347121) (lf 1153009475603660822) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 98966046916740) (lf 1035926877187244039) (lf 98966046916740) (lf 98966046916740)) (node (lf 101167016493206) (lf 8855247898978539700270) (lf 101167016493206) (lf 101167016493206)) (node (lf 1794139) (lf 140754333892628) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 990899681972748336) (lf 1007675) (lf 1007675))) (node (node (lf 1269911) (lf 1135032459483644004) (lf 1269911) (lf 1269911)) (node (lf 401441) (lf 9298140896832749518900) (lf 401441) (lf 401441)) (node (lf 9445746396616225063072) (lf 1022424879364341808) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3277079))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 117653516222492) (lf 11611234467) (lf 11611234467)) (node (lf 12248998395249496195084) (lf 8855446073854818779212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693613) (lf 990906276626694156) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 126452897726492) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849681) (lf 9297996777246626889772) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855378520966094717072) (lf 1022399588180606988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 140752253567002) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 1008908577555300359) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 1144009971320127534) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232520908) (lf 1022408385213284378) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14093884496544902529086) (lf 990906279579484216) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813457) (lf 94563637493788) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 918836584202731578) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 140752723574840) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3457393) (lf 1646727) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1026940568519524380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 9298194954321929224270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 990906276760911886) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 963864887183458348) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 981879282807242796) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 140754333827084) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 7969930276531855818784) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 1080976069681348684) (lf 50031738707979) (lf 50031738707979)) (node (lf 434205) (lf 7896044232040197341236) (lf 434205) (lf 434205)) (node (lf 1794263) (lf 1022424878290599968) (lf 1794263) (lf 1794263)) (node (lf 1157564759124345056) (lf 140753059414120) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229436579) (lf 1008901980485435420) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 9371873833230728282170) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 124809335324742) (lf 62129454227497) (lf 62129454227497)) (lf 3473729)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 102260219002908) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 9371927876426256826426) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 17181728988) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 6641611587432091074604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 7010555462912068419604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 1135002772535476270) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9371954890327439704108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1022408384810631188) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 1153018272770555942) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805797015) (lf 1080981567239487574) (lf 10805797015) (lf 10805797015)) (node (lf 1564847) (lf 981883680853753908) (lf 1564847) (lf 1564847)) (node (lf 17248821457) (lf 1044959919126413348) (lf 17248821457) (lf 17248821457)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1080976068271767580) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 7896134317226884448332) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 5637373957) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 8412526040109193527340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 8855473106447699329120) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 140752253534230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256777027746147745798) (lf 1135006071204577332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423310975000) (lf 8043618181331607306286) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765696388194831515674) (lf 1022408384944848918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 1153030368069730352) (lf 2056379) (lf 2056379))) (node (node (lf 12819030159) (lf 1080990363466727526) (lf 12819030159) (lf 12819030159)) (node (lf 4765294659) (lf 8855446060660679245876) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 124809335144496) (lf 1892579) (lf 1892579)) (lf 3195163))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 126450682986524) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531337228) (lf 9372026965513663807564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177957) (lf 5903633721598635327502) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 138547525812252) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 7896125292435443646508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728595) (lf 1022408384273760268) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7010555469509138186272) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 1035930177937129530) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 9371909855430677545006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 1022425977399590938) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067247) (lf 1153035866567475262) (lf 17249067247) (lf 17249067247))) (node (node (lf 11208532131) (lf 1026915279751708700) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 8486421110491804434490) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 1022435875420307518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260711))) (node (node (node (lf 1646725) (lf 3473779) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1144034160575987740) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1035945568885194836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 6789077440436839301140) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 1035922481221517356) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1022405085873045518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072821) (lf 1153040262600785952) (lf 2072821) (lf 2072821))) (node (node (lf 14698111123) (lf 963883579015348302) (lf 14698111123) (lf 14698111123)) (node (lf 1024029) (lf 8486340042399976734772) (lf 1024029) (lf 1024029)) (node (lf 2089175) (lf 124809335013408) (lf 2089175) (lf 2089175)) (lf 3326211)) (node (node (lf 6641602578041397330052) (lf 1135002771930857500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1035930175722389562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 140754334302278) (lf 132506789404901) (lf 132506789404901)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1026922976333217820) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 9371954898024021098554) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 5682263784414951669772) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 95666437472284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 783720898799976492) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 9298194958719975735382) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 1153025968144105492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801187861) (lf 918833288956182580) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606359) (lf 9371972904725949218860) (lf 12416606359) (lf 12416606359)) (node (lf 12691760790363645214744) (lf 1022424877485293588) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753864818872) (lf 7674674293757002055728) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10805764239) (lf 1135026961791287386) (lf 10805764239) (lf 10805764239)) (node (lf 516153) (lf 1135006070466052148) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 1022424878693253158) (lf 123709890961569) (lf 123709890961569)) (lf 3326223))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 963883575726948380) (lf 15637881001) (lf 15637881001)) (node (lf 14698537163) (lf 1035940071327039564) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 7969714092754625363980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43433863553039) (lf 117656670355484) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688749) (lf 7600896322462261133356) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 7674566195271317061658) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1761431) (lf 927843786745823290) (lf 1761431) (lf 1761431)) (node (lf 1515673) (lf 9297996778346138517550) (lf 1515673) (lf 1515673)) (node (lf 121510733439131) (lf 1022435872735952918) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 990910677089189936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771900466610318) (lf 1144046255673950320) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 8855464075059188760628) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 140754334122032) (lf 57731139018789) (lf 57731139018789)) (lf 3211553))) (node (node (node (lf 598033) (lf 3342697) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 981902372551442460) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8486466157483194499150) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 990879888481452046) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 139647037456412) (lf 5435957263) (lf 5435957263)) (node (lf 1080961228892078224) (lf 9371864818334892130348) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 1022424876948422668) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 1024059) (lf 8855446057362144362542) (lf 1024059) (lf 1024059)) (node (lf 1843419) (lf 138003474497562) (lf 1843419) (lf 1843419)) (node (lf 141304359002353) (lf 1153049060707205182) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351717) (lf 1144008871808172060) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 927843783457488954) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1071984270166999206) (lf 1022431477776384068) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 1135030259721961500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920481182758551622) (lf 1135026961187029076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 7674539170375017906196) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 1135001673158066220) (lf 14027202705) (lf 14027202705)) (node (lf 3825639445) (lf 8486466138791496826924) (lf 3825639445) (lf 3825639445)) (node (lf 12618104419557713788998) (lf 1022424877082640398) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 6789194542823244169252) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073868939) (lf 1135020364721520718) (lf 120409073868939) (lf 120409073868939)) (node (lf 8388976669) (lf 7600977391653600460852) (lf 8388976669) (lf 8388976669)) (node (lf 53332287299617) (lf 140754333990944) (lf 53332287299617) (lf 53332287299617)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 927840484519739420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 8043744288718243676218) (lf 4899528773) (lf 4899528773)) (node (lf 16175145189) (lf 138003474939984) (lf 16175145189) (lf 16175145189)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 10847144907794660253702) (lf 1026919677798285340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 140754334384208) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 1144039658134208540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448463) (lf 1080990361923141716) (lf 14027448463) (lf 14027448463)) (node (lf 16040911055) (lf 7231844334202947633172) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 927837189676056622) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8486484153190006341676) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985321) (lf 8560118002699601379364) (lf 17248985321) (lf 17248985321))) (node (node (lf 15944730714125) (lf 125353251864660) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 8412634130898297126964) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305049) (lf 1022424878559035428) (lf 15101305049) (lf 15101305049)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 927853678659469340) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 8855473085556978401338) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 990873291277369356) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 98965106622492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 9371729710346070769708) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461298454544) (lf 8486529214475047567450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 6789122477532624715798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 1008905281503756340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819161239) (lf 9372080991117006307372) (lf 12819161239) (lf 12819161239)) (node (lf 15101272265) (lf 124809334915092) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 990896383437815856) (lf 1024123) (lf 1024123))) (node (node (lf 1564833) (lf 1035953267681312868) (lf 1564833) (lf 1564833)) (node (lf 4228259873) (lf 9371909858729212428340) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 140752723427366) (lf 123709622460577) (lf 123709622460577)) (lf 3162391))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 1080977167783411740) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 8486466156383682871372) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1153018271025725452) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961593105863866925062) (lf 123151744991239) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526761) (lf 8412553061706957799468) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353681) (lf 9372081028500401651824) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 1153018271965249562) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 963872583899070522) (lf 2214797333) (lf 2214797333)) (node (lf 3959840795) (lf 963865983540953134) (lf 3959840795) (lf 3959840795)) (node (lf 139103322218715) (lf 140754333909014) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 8560145035292481929272) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830161) (lf 837764092583575580) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 9372026952319524274228) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 1022435875017654328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1135024762163740700) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 9298167932724164952142) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 1153018271159943182) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 918828890909671468) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 8855364991469339918380) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 124809334849548) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 1153025968949411872) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 981896877879017548) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389091373) (lf 7527109350565335220276) (lf 8389091373) (lf 8389091373)) (node (lf 1843407) (lf 1022413883174158368) (lf 1843407) (lf 1843407)) (node (lf 17249050849) (lf 990910679236673616) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044227608580) (lf 95663149137948) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 8486430117691059191866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 140754334285892) (lf 57731273498665) (lf 57731273498665)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 1144013269854748700) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 8486484160886587736122) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 140752723837016) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 1135039055815114780) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 1144046255204073556) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 8560009907512451268628) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 1026916381478387758) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 8412724198492798189612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134471) (lf 1022401787740766228) (lf 14430134471) (lf 14430134471)) (node (lf 16443580601) (lf 6789194543922755797030) (lf 16443580601) (lf 16443580601))) (node (node (lf 2214830101) (lf 139646903238740) (lf 2214830101) (lf 2214830101)) (node (lf 12819325103) (lf 8855364995867386429492) (lf 12819325103) (lf 12819325103)) (node (lf 15101272273) (lf 1022435873675477028) (lf 15101272273) (lf 15101272273)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 1008918473160097820) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 9372026955618059157562) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 7674539165976971395084) (lf 1958091) (lf 1958091))) (node (node (lf 112711552835723) (lf 112159246352412) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 7896017206044386557996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 9372081016405773746266) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314385) (lf 990888685111476246) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 98966248267908) (lf 1080962875541815348) (lf 98966248267908) (lf 98966248267908)) (node (lf 104465954029718) (lf 7600896323561772761134) (lf 104465954029718) (lf 104465954029718)) (node (lf 1558312547387064394) (lf 1022401787874983958) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072827) (lf 8560172052492199690288) (lf 2072827) (lf 2072827))) (node (node (lf 12819062927) (lf 1144039658604183652) (lf 12819062927) (lf 12819062927)) (node (lf 3825606689) (lf 9371927873127721943092) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 119852807913500) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 9371954907919625748556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 1153035863212032012) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198697611) (lf 131950321729564) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030833321) (lf 9371783753541599313964) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 1022401787203895308) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 1153049058291286042) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 1008908580172857402) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078634) (lf 8265105211006091182126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160135155916) (lf 1022413882771505178) (lf 123160135155916) (lf 123160135155916)) (node (lf 1720444884832141374) (lf 1153040264211398712) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 123156108083344) (lf 963864884028997660) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 7896125300132025040954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 140754334187576) (lf 57731273252903) (lf 57731273252903)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3482023) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 1035947767908483100) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 9298239990318203011150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 990910674807488526) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 981879285692973100) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 1008900880974118956) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 1022398488803180558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 990906277968871456) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404224881745549475850) (lf 1135019265209892940) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1024053) (lf 8043618184630142189620) (lf 1024053) (lf 1024053)) (node (lf 1794255) (lf 1022425977802244128) (lf 1794255) (lf 1794255)) (lf 3187075)) (node (node (lf 99517413531813) (lf 1026916379263352860) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 963872580610719802) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 138003474858054) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 963872580610506780) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 8486511182484352008250) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 17181925596) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 6862972516317008347180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 9298167937122211463254) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 990888684977258516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 8486529189186280128556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 1022413882368851988) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 8560118003799113007142) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805797007) (lf 1135024762768031830) (lf 10805797007) (lf 10805797007)) (node (lf 17114325167) (lf 1008905279020630068) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 140752723410980) (lf 15101206689) (lf 15101206689)) (lf 3211535))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1135019264605519900) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 9371873843126332932172) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 6789122472035066576908) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 8926167068) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 9298194964217533874272) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107210014928) (lf 6493974574551758274586) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253527) (lf 1144013270325116980) (lf 1253527) (lf 1253527)) (node (lf 12416622761) (lf 8264979110216524578862) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 1022424877619511318) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 990906279042613296) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 1135033558861054054) (lf 1237135) (lf 1237135)) (node (lf 13356277955) (lf 9298167918430513791028) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 138003474677808) (lf 1859779) (lf 1859779)) (lf 3244315))) (node (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 11745452171) (lf 131948912214044) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1080977167783460942) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 7305586271203111387150) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 139646432673797) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 8043699245025388494892) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839167571) (lf 1022413881831981068) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7674638256163890004000) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 1080966174076698682) (lf 12416393367) (lf 12416393367)) (node (lf 483381) (lf 8265123225404600696878) (lf 483381) (lf 483381)) (node (lf 138553499295948) (lf 1022431474957811738) (lf 138553499295948) (lf 138553499295948)) (node (lf 17249067199) (lf 990910678028714046) (lf 17249067199) (lf 17249067199))) (node (node (lf 11476967587) (lf 1035922479140667420) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 8855355991966666555450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1044959920871243838) (lf 131407277777063) (lf 131407277777063)) (lf 3309863))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 1026943867054456860) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1080981565829988436) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 7969669061156398088212) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 1080958477495304236) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8043744281021662281772) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1022407284896333838) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007269) (lf 1044956070567280672) (lf 2007269) (lf 2007269))) (node (node (lf 12550627467) (lf 981897977390645326) (lf 12550627467) (lf 12550627467)) (node (lf 3557138461) (lf 8855274923874838855732) (lf 3557138461) (lf 3557138461)) (node (lf 2089167) (lf 138003474546720) (lf 2089167) (lf 2089167)) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 1144009971319816220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 1080966172667183162) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022435876628267088) (lf 15638257893) (lf 15638257893)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1035930175722176540) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 8486529196882861523002) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 5903624713299868942348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 95666571690012) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 7895990184446622285868) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 9298239994716249522262) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 990906277163565076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 83417800140907063963435012) (lf 927840488210939956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308711) (lf 8855473077860397006892) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210438467608) (lf 1130511268542185492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753864687800) (lf 990893084902883376) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12819112087) (lf 1144034161046044762) (lf 12819112087) (lf 12819112087)) (node (lf 516145) (lf 1144013269855010868) (lf 516145) (lf 516145)) (node (lf 141302345474257) (lf 1022425978204897318) (lf 141302345474257) (lf 141302345474257)) (lf 3178773))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 981897974504865820) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1080976068271833164) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 990879888347234316) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 117656804573212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719401) (lf 837764094328520748) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353741) (lf 9372081019704308629600) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464106941382832) (lf 7969714100451206758426) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1677910037) (lf 927843786880041018) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 14698569931) (lf 124809334931478) (lf 14698569931) (lf 14698569931)) (node (lf 9445872513900345131228) (lf 1153040263674527792) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 1144052852743716988) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9298185932829023305780) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1022421581366280248) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244321))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 26941055131661) (lf 1008923970718318620) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 8855401038958056620110) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 7010501416418004992014) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 783720902088310828) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 927836086876094508) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1130511268005314572) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7674674284960909033504) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 1144016568994218042) (lf 14563877013) (lf 14563877013)) (node (lf 3959857197) (lf 9371954891426951331886) (lf 3959857197) (lf 3959857197)) (node (lf 15101255887) (lf 1044959918455324698) (lf 15101255887) (lf 15101255887)) (node (lf 141304359002337) (lf 8560226106682844512324) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894308389) (lf 810743593928343580) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7896134307331279798330) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 1022435875822960708) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3178809))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907620) (lf 1144037459110920220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920481182758551566) (lf 1080987063388209236) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 990876590349172756) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 1144008872278605868) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 1022425976594284558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 990888686051000356) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983751221386) (lf 1144027563976278094) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 918833285667848244) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 1022408385884373028) (lf 193520556769360) (lf 193520556769360)) (lf 3178761)) (node (node (lf 1368103) (lf 98961684070428) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8265105217603160948794) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1044959922079203408) (lf 15638241481) (lf 15638241481)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 1035926877187244060) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 124809335472216) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3506557) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1080990361923141660) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1135033558256894036) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 7674566191972782178324) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 963865986695086126) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8855419034664868462636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384967) (lf 140752723230734) (lf 14564384967) (lf 14564384967)) (node (lf 17248985305) (lf 1153025969217847332) (lf 17248985305) (lf 17248985305))) (node (node (lf 1946378261) (lf 126452763508820) (lf 1946378261) (lf 1946378261)) (node (lf 12819325103) (lf 9371864822732938641460) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 1130511269615927332) (lf 15101305041) (lf 15101305041)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 112155823800348) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 9298194943326812946490) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 5903651734897633214476) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017453136196747268) (lf 102258473926661) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403519221903) (lf 6862999537914772619308) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 8855473103149164445786) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347177) (lf 7969714098252183502870) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83572884127876) (lf 1026919680013271092) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465954128038) (lf 6862999539014284247086) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101272217) (lf 1044959918052671508) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 1153025970023153712) (lf 1040507) (lf 1040507))) (node (node (lf 10403111055) (lf 1135032458745249797) (lf 10403111055) (lf 10403111055)) (node (lf 466993) (lf 8265123228703135580212) (lf 466993) (lf 466993)) (node (lf 141302345441441) (lf 140754334040102) (lf 141302345441441) (lf 141302345441441)) (lf 3211543))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 3154468875) (lf 1135020364117164060) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 8855401037858544992332) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 990896381021896716) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745239183) (lf 123154362794012) (lf 11745239183) (lf 11745239183)) (node (lf 97318524526737) (lf 8486340038001930223660) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906966728) (lf 1022395190134030348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 990906277566218266) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 981886982408585274) (lf 3825410069) (lf 3825410069)) (node (lf 3959775259) (lf 1035923578652622894) (lf 3959775259) (lf 3959775259)) (node (lf 139103053766861) (lf 1022405086678351898) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 1153025970560024632) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164750401552) (lf 918828887084204060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55531042086981) (lf 9372080995515052818484) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 124809335210040) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941))) (node (node (node (lf 1253511) (lf 3408241) (lf 1253511) (lf 1253511)) (node (lf 3288702989) (lf 1144031961552699420) (lf 3288702989) (lf 3288702989)) (node (lf 130306960629901) (lf 9371954909019137376334) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 990896381156114446) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 927836090164428844) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 9298086849239174463532) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1044959917515800588) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 990899680899006496) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1026932874152804428) (lf 1269787) (lf 1269787)) (node (lf 8389091357) (lf 7600896326860307644468) (lf 8389091357) (lf 8389091357)) (node (lf 2089185) (lf 1022418281220735008) (lf 2089185) (lf 2089185)) (node (lf 141304224686305) (lf 140752254009424) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 99517413499043) (lf 963865983540641820) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 8855364999165921312826) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 1022431477910601798) (lf 62129454243913) (lf 62129454243913)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 918836583665713180) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8855419042361449857082) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 140754334449752) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1144046255204073500) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 1144052852273938516) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1035923580867362862) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 8855446056262632734764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 1022405086275698708) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443449529) (lf 990888686185218086) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214830093) (lf 981902375437156438) (lf 2214830093) (lf 2214830093)) (node (lf 140200551866543) (lf 9298086853637220974644) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821465) (lf 124809335046180) (lf 17248821465) (lf 17248821465)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1026932871938015260) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 9372080998813587701818) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 7969687071156861091852) (lf 1958059) (lf 1958059))) (node (node (lf 112711552868493) (lf 113258623778844) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 8043591158634331406380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858316945) (lf 8855464099248444571744) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419314353) (lf 1153018271696814102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 1080962874132037639) (lf 1237015) (lf 1237015)) (node (lf 104465551376534) (lf 837765193840148526) (lf 104465551376534) (lf 104465551376534)) (node (lf 1558312547387064346) (lf 1022405086409916438) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211))) (node (node (lf 1269903) (lf 1144039658738401380) (lf 1269903) (lf 1269903)) (node (lf 1441185969377509408) (lf 8412724202890844700724) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 123151745450012) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 9371972922318135263308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 990910674673270796) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892968591) (lf 131950455947292) (lf 13892968591) (lf 13892968591)) (node (lf 132503030833297) (lf 7600977387255553949740) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 1022405085738827788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056437) (lf 990882088712699936) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 1026922978548154426) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 8855401021365870575662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295962) (lf 1022418280818081818) (lf 138553499295962) (lf 138553499295962)) (node (lf 1720444884832075838) (lf 1153029269497610302) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1335331) (lf 981879282806915100) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8043699252721969889338) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1022424880303865918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211559))) (node (node (node (lf 1253509) (lf 3506545) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 1080983764853276700) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9372026966613175435342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 140752253468686) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 1026915279752036396) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 1022399588314824718) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564533) (lf 1153035864554209312) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404368996933625331722) (lf 1144026464464650316) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 368669) (lf 8264979113515059462196) (lf 368669) (lf 368669)) (node (lf 2089179) (lf 1022431475360464928) (lf 2089179) (lf 2089179)) (lf 3195139)) (node (node (lf 125905692598437) (lf 1035923578652311580) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 981886979388637242) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960348811304) (lf 1044959921408114758) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 981886979388424220) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 8855446063959214129210) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 140753059471464) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 94566925828124) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 7527055302971760164908) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 8486529212276024311894) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992432) (lf 1153018271562596372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 837768495663366196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 8855464070661142249516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348761) (lf 1022418280415428628) (lf 53332287348761) (lf 53332287348761)) (node (lf 15638143161) (lf 990896382766727206) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819112091) (lf 1035947769988956250) (lf 12819112091) (lf 12819112091)) (node (lf 2089151) (lf 1026919677798547508) (lf 2089151) (lf 2089151)) (node (lf 17248821409) (lf 140754334023716) (lf 17248821409) (lf 17248821409)) (lf 3244303))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1144026463994478620) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 963882476215369804) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 7010483400919983849484) (lf 2056363) (lf 2056363))) (node (node (lf 918828891648401540) (lf 5637373959) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 9371981940512506298464) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 6789122479731647971354) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237139) (lf 1144013269854748679) (lf 1237139) (lf 1237139)) (node (lf 1515701) (lf 8412553062806469427246) (lf 1515701) (lf 1515701)) (node (lf 14832853195) (lf 1022425977131155478) (lf 14832853195) (lf 14832853195)) (node (lf 1711436586065756268) (lf 8560226095687728234544) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1564823) (lf 1135033558995271782) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 9371954894725486215220) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (lf 3277083))) (node (node (node (lf 204817) (lf 3211625) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 138546787287068) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1144027563506171982) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 6493974567954688507918) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 139646903238684) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026328720) (lf 8265060173910305767468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 1022418279878557708) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 990888685782564896) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 483373) (lf 8855419035764380090414) (lf 483373) (lf 483373)) (node (lf 15101288663) (lf 1022435873004388378) (lf 15101288663) (lf 15101288663)) (node (lf 1153061709118554302) (lf 1153040264614051902) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12013838499) (lf 1080958476085461020) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 9298077849736501100602) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 140754334236734) (lf 128108608413863) (lf 128108608413863)) (lf 3457325))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1035951066443415580) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 1135024762163740756) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 5903651739295679725588) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 1080958476085460999) (lf 11879587985) (lf 11879587985)) (node (lf 3557187605) (lf 8265105209906579554348) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 140752253616160) (lf 2007221) (lf 2007221))) (node (node (lf 14698111115) (lf 1026933973798649934) (lf 14698111115) (lf 14698111115)) (node (lf 8389042221) (lf 9297996781644673400884) (lf 8389042221) (lf 8389042221)) (node (lf 1144037465285902542) (lf 1044959918857977888) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 837768490630152220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1135009369000935482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 120960238510160) (lf 16175145191) (lf 16175145191)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1080966172666970140) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 8855464078357723643962) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 6051198665889813790732) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 98959536390149) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 8043564137036567134252) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 1153035863748902932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980732527781374738436) (lf 98964972666932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308695) (lf 9371981911925203976236) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210304249880) (lf 1022425976996937748) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 134155989614776) (lf 8560118009296671146032) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1319063) (lf 1135030260326170720) (lf 1319063) (lf 1319063)) (node (lf 516129) (lf 8265105214304626065460) (lf 516129) (lf 516129)) (node (lf 123709890896033) (lf 1022431475763118118) (lf 123709890896033) (lf 123709890896033)) (lf 3195157))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 1008919572671741980) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 1153011673955860492) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 119855827861532) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703087) (lf 7896044227642150830124) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 9371981942711529554020) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818463007429755056) (lf 990879889286758426) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214797335) (lf 102263507550266) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 918829987132964910) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 138003474464790) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606975724) (lf 140752253747248) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214830097) (lf 1144052852877934716) (lf 2214830097) (lf 2214830097)) (node (lf 14161633475) (lf 9371972909123995729972) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 1026938369496236060) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 9298122896727891165262) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 990883187016384526) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 7896134299634698403884) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 1022425976460066828) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 990893083829141536) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 927853682350473292) (lf 12416458905) (lf 12416458905)) (node (lf 3959857181) (lf 8855473078959908634670) (lf 3959857181) (lf 3959857181)) (node (lf 17114603735) (lf 140752723329050) (lf 17114603735) (lf 17114603735)) (node (lf 17249067249) (lf 140752253911108) (lf 17249067249) (lf 17249067249))) (node (node (lf 55528894341157) (lf 837765192095219740) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 8043708259921224646714) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 124809335308356) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277113))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1035953265466703900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1135030259721961556) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 6493974571253223391252) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 9371909854331165917228) (lf 3557072917) (lf 3557072917)) (node (lf 103367511405016791359471638) (lf 1022431474152505358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 8560081973902582349860) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 117656670355540) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 7896125296833490157620) (lf 4228341807) (lf 4228341807)) (node (lf 193520556769312) (lf 1022413883442593828) (lf 193520556769312) (lf 193520556769312)) (lf 3211529)) (node (node (lf 10846892702916925472774) (lf 963869282075574300) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 8412679170193105797178) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 140751447810128) (lf 15638241449) (lf 15638241449)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p32011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18046e683a9074e35ec6dd86b112cd42be39986cf12ee42bc38e8dcd02c20ea46bd50af8bf60cfc8578c2106aa2ef2857c33f0bf642b61b6835b16e125de367871902c61c6a4b3c6350c561aec702896701ee02047db804d1be61244684847912ed42ae2a58e14a15301840f180070efd429e2cf81cc8f07147c0308783105942963c088751025428e167808092cf381431a8043007a11b46f28ceb088e259a850c04d05691f1e43a87c6a13f26b44d78080a13b03bc040509b82c6020284cc2c90d020ac284bc141029e13f284acf830dd2182c39b5093a06e150431d84e709ca093c1258032a1230bcc1789028a07f1cbc344903ea11f1cbc3418756a11b1604653cca71061422e43b8820a1132114407508782c608dc842c0fb0101420e3f787e490ab21b442a508185720a4a83fc3ed0bb141f634b82b7055941ee26c852ca0f303ec268907780fe0b6a83ac7330e7e1b541a650738c8a4002838c881107d3fc62d78ff0a0df1bfc3388748a06f18c436e8540a03b0f7c2e7477b8ef64072816c5e30d2d3dde256849090bf10c423448339066217c81b4f758e663dd41a88f7705e20bcc81647b190f21ec2836c78300c13dd6399863904ae09647ba506b89b213f2834c6570d69419e3358748a0cb218430e47758eea21fa831c4970d3141861758ff8a043094c810505f82ce0b5a803c72908521934803505d84a618ea82dd0290c7541664458830a03b1ca4298852f0c26407282bc7270e9d05ee399825902f60d4282ac3ed1ee5414e33a874e908719fc7e2477b8e4a2224446877b0eea21f441990528eef1ddc4214f8d8e663e32829c5310a5e182c3618736a0a309640ba904f87124062826c51509f90b5e39982eb07120d3a169c2d700ee0b4a825c13b065d4126418877b10ca1a62823c43d087200ca822c7270e6e3f7c3a5c7270dfe19c43a545d38b5e174a821c431201141063ad8756a07f0e3c3ab503d872a1d5a81dc22f0452171a81cc5b30b6e084281bc52d0d92187242ec77b10ba187241cc7771071408617581670e66408281ac64d20671c9c818873710fa1dec41888891f3540c621586750e4e1b043618749099a14b2817c881106540b6220843f006540ae1268fe98e660bac7f45029886e10cc01950278e9213362668832a04b198c13e502385821a5a810c38d06a5407e2f185d09fef3fdc447501d8d8e1d2280dc5b50b6e00ca80cc73305d60d4a80bc7010e914056442880590da2012809c5490cc21d0a808c645092e109c04f844ea01f1a5c806c87f1102219a3b6c76d0f2602fa805cf7d10c940263328fc4a00f22343ba883311121dec43e87370d8614b2802c66b20071c9c3a5500185821a627ffc5b10df2196c2e34ffd819e094c1c682b09ff7094c1584ff982760ca27efcfdf11113fb63938fec9fef21dc4294ff5848a0a427f9c23f05760a427c2cf850c393fc61ef85d29047215443688229fdf03cc16c4fed847e0e0c15c87511fba0a427f5c61d106e21b44304fe987120d327f3c4d509f51d2639387489fcb14b422788019062222c4004fe3848a0afc1484fe190623f7e445887c8fb321b43ec4fdd8fb221b4448478390c61e0a7edc2ef0dc604441944fd9876a0fc218bc0410452074c0fb430d861a1b5418b4fd781ee0732084c10b02121b8a7eac2e5069902c634080b70162195c04882550c753f4e17183289fa300fc37b812c9f9f045429f84e89f9b00fc0ad80809f97074c0fa4fc98dee0c427e3c0510492092c1084f71845608a413e4487890e3dc41fa83f309020ed42344f71881e10442344487890e3dc27e2c733049a18ea7e1c685086218ea7e0c051045a0202092c10702493efe1248665086a18ea7dec50d0dc53eee2088481099d3ee635684d09f6f014c20a80809df33be43498eee9f6b16cc39786e29f671f14059866504f91f1601e80b0800f21ec3e240018022001c000806107c21df43fcc8790ff112e625c80809f630934141827d06a202347d7c0f301653eb6396865b0df21cfa7d5c41f01013ea6082812a990b01d42944a8789aa145427d49b3950e26cc1c48c849f4f05cc0bb80329f173dec2be4ca7911620f2266c7751119131e263807909992c7624a8427089d26ce54389b3194e2c746424cc3892a160258ec179163926ce54389b302ce05a46618c24963b1ccc1b782eb163a09341a94cc38e660bac1b78b1d049a0d424d9ca87136632161ac8c249367330c17589b296bf16b4377864b1f1526ce39389b316be22343ba883319093e9617283149f4714542be4fa18b6217127cfc7a910ea1e5a7cec731086a15027cdc7270cea10ac3a486c70a591fb63968661086a1d1436985408ef31de43f64f9988321c627cbc2eb0dc53dee7be883c96bf1c9c7bd8b5e9f2b0f3c0194f9383da02027c8c73305d60d327c7c88d0fc322043f04f8d85d6094c1a64f8b83be17025afc38716bd3e26393883110661dec3ba887d111a1cdc303874893671ccc4d9834c9f0f1c9c33b823f0e9618744468f859102217a7c1c7291f03135c2964f7f8fd23df6445888893671ccc4d9834e990b14bc26b8c849367094c12b89b303560cbc194822d04213dee33b83830e9d3de63bb88929eef150437083509eeb150427284e700653dce2d98687041e177a7b8c3bb07ed3dbe21383df08f53db603a807b05b5) (ReplayFast.packedGroup 6 0x347601e80410592092413f4ceb88da337631c828292f724c4400c6f711f50a5e15c880080c7010c36789a900c623ec49881df052e23e24b9c62f0d750a5e03188fb126200f40208283049a25ca031c2970daa1bdc386893100e2018c14b85f7003a08444bd8326935724c44bdc38912e70d544ab48fb807e0104171833706250a5e14b80411b2a0a5c02186cf1352378c2dd8e1691db08546d148e5a17a0182430c29b05460d4a14bc2970dee2182471c061217a02a2468c67f09661ad2445c68104a60e1c15a488986d223e2430c8d106d624c2429c37d070626f4419c67d0ead20c633d85da852f147c14b89bd0cfa0e5c3ab4801847e0a4214bc0430d9e26a414b897b0cfe1ad424984b3095a1c64400806f00e614a2410c831111620f42be480192da1924393898b078e15a44cd84291f021c8e4008448852f0a5c4cf86750e4e20cc33d8681136a244c37f83830ea2223c43b88210e321484391885290670a5c4cf86750d6a124c25e896d084e20cc23d880b10ee208438c88538a2614844ca898b10a31c047f3483387ba1c642ec8521136a1c8e1ef8994852f1c8c2bc8475007a010414b86b50e9f18bc141429780da01cc14b84c88e4723e438d8369066e24c2367c5b10e451876429887710150a5e4cf84ad12f619d42498043052e109431c862d0c6218744da906f112221b4406847d01721b3c4d487238dea17ec2e246cf936a1bfc01e80410b5a1b3c48983830e4609fc47c864b1f0d1c8e036803d008201c414182d08d9f0e4c020804305621ac43678f5b1e9e16ec78346cf87023fa44ab461d8cea1c9c2fb85d90bb60f7423d880f108a224c3a78383041e244a14bc6750e4e147c30e906f0e9e26d41c185b30bee19ec2ed89130d6e0a5c31d461d9112222c41e85810382234228fc7330c5618dc391872f0e62238c47d85e10bee147c020803d1066214424986b104fe187425686ce90a300f4021863508da25cc4b648338a3e00f402188fb0bee238c39786350e66191c373883308da21444b9896912720e04822485186b6256a419c8e30c8e147c01e804111f61cc431b86b104fe1874256885119ba20ca428c03d00821cbc66e88fc9067239c81988ec8d9f16b44cd89bd12ae26d447c897b04821bfc338864b085620cc440880910a2223423e85d10ea202e414781fd055e244a30ec5f70b5a1cc439787230e66239432486cf133626f44ab89b511f210a412086710c3a2184436883708523e044c546cf8e661b3c4d5484d90da213266ecdbb1b2e099467548e5927225b41b288e4935724fc1b288e88d9f00fc01e804100861b6c36783c719ba34746c3826905fe0c5446f49739c0a37942238cea8edb01143b647c18ce2173a3c0c8750f0201823c9c815038e1f9c3e044a5894a4294030451f9f5e1b3c4d588fb0c0618ac6d386bb12e643242fb868f1af6147c38b87929a130c5c195482b909621dc44147938752373228fce050d9e43246bd80e50e3a383c204814d0af61294409881110ea21e441587930a3e147427b8d0907e600bc1da8de509d634ac0ad81269a1337cc02584f91a8a055404080f301da33ac6848085017d3ebe36789ab11f6180c3158da70d7625cc86485f70d1e11d47028d7b01ca432c38e8e0f029a15ec7d783f5218a03b48614faf9c0a383c20484750db213dc28e882b10ea204c2538faf218a144407690cd82aa02027d7c44507e23f640158de5088e3ebc67550cba196148c04080ed0a0e4312865c4750e621cbc1fa90c501da02042938576853b0a7410850c992a6253c38e50c7904e1e9643c87a4a177149c04050b990aa20da4a7c15f129d25ce3158635009a014c24890b90e2e42ec4b990c59c0a37cc23c8d0892e71b6402780530a2225cc70784f91be542ee0278d44a15711e427c89729b4f23ec4d590ab0d9e42ec38e86b10c06369c861c33b010126de0e389b70f51369e7078dbb0db218dc315804f009a01440298d451a12369c1578df30a220a2c27c8908a18342fc08f88290f3f21ec3cf50ab898a42aa85fc4050a3d42f63c5877ea1771ac438b90bd01f2373485d8dbaa17b1c5c35886031b9a36ec85c808102c242ee1d68d7aa173014402786db065542de07f8132a157130439890aaa167149c858c4c5010142be0278051065d3866377887190ee21c436647b98f72308643c8792936f21d43de49778dfe19c424883dd0ea23fdc2e748238e0613ec41185ce8f1721ec3c54967836e0caa4acc13b0655254e0b0894f81ee020248cc04f00a20caa47dc8e313561b5c31586cf0d6e1ad438d8977046e03ec48c894f01023f0402985db11f626da48cc919129f01040218e191b2e16ec6f2493386ca0d8446f491981f61b3c38d823712ee02047e0862b0dae176c029873311f60d6c4a948fb9c32369c2e68df291c726ac36b862b0d9e42bc4a785fb0d6e1ad42e2871b0b8e08dc07d8043010223ec399837106da0d6c47181f1123123ee399895906ae0d5447d81f11265253e4d5862b12ce253c11b86030d6d26ae31586cf0c021ad44a8c41d0e31253e85786370c561ccc85986bb129e30844d489ab010203d414090b0929f1ccc6dd835b075625444a78d7b216b03e404050b3a15e1ccc859837106b62b144a8894f214542ce8578733184226a44d58081059e42c61ab8b1892cf42bc367871b0c06)) (q (ReplayFast.packedGroup 6 0x447e04787c4a223135c888511d87720f4a7c4cf890a5a182c309911b8e6e3f7c3a451198de221c2888c6e910f63e24296888d2221445e41f883d0eea3df488ac7370c0e1d22889cf7d0a5a44463098748a21f178438c510d8bc20f742ec4f49907214ba758cf4909f23ac2885c6870bb144260eb81f281df03bc1585107876a0fba40dc6490a2a1bb426a83c709da1124402881aa1c7152487151058d06104c21085d8a20720e4449906ea20340bc29650ff8dd24372779c65b0df21cf2774c413082a1c62755cef31dd213e475545c58bfa17121e8c65d07a23e82872c65b21c940f61e3903ca1fb1bcc83d84210e3943ee11d8604a1f31dfc3e681fea1ef13ec8458834a1eb086c3c050f384a60d327f9c6491fe540f681e8fb2a1e307c418750ef911a40bc7d9487ba05e1dd443d50ed878e145426a86ed09d943ae3b78794a1d304cc873c7a50ee5439637c8fa0a1c7198439e50e185be0d22653cca70afd437e2a6873ca1bb193439b50db8cc2151c39e4873892a21ca86cc64d216643167f08736a16f198439f50b389b24256214852ca12708c40fd507b8de61c6a832c2390c094106215852ca07b13b440c8834a03b03ac0404ff3878e16f27f6c2450691202e4058fe5a11613ea7e7c3b507e53ece2148f8292ef1c9c4bb48e3806a238a7d8c73121253dbe3948fe49a571ccc7d8494f8b624312411c5af1045220626190b290f71c9484a40b1807a02c243cc03d1f6517162d885c490ef1c0c80e48758cee3fb2243c053090d21ce3398f6e8ba316bc2e8486d8e5e40f2430c73310c121ae02390b68f8316bc3e0429d80a20a72431c237129d216e3938d2a90b31ca483d484b8cde3fca424c72f2081140e2818fce8b7b16b42de411d806e04722e7c5af0b9d078e01c81e283c300e40f043cb80760f2a1e4c03b07910f3601d83cc814b00d405240a7806a029a050c0350141028e01a80a2815300d40544133808e04ca098c0470261048601b8120817b011405e40c1808a030205fc045017d031602280c481870114061420180920802101c049040507fe02481fe824700dc09141e580720792102c0490409047e01b811e87c7012c1f143e580960f921f0c04b07c11d36393874c900722044014845910221223b8c8630ee11fd643187f48fa7218c3e947c990c61f223c7c8630f1d1e6643187988ff7218c3fd47f390ea1fca3e8c8750fa11ea643a87a8904b2114412481d908a2072403c845100d20ee4369064905f21b4435481990ee20623fbc87710951f9e3f387f6902b1f9c42d47ff8fce20ba3f8c7e710291fbe3f387fe8fb720ec42c47d590761f6a3e6c83b0fa91f2e41d87ca8edf21ec3b747b390f61fc23c3c87b0f651e1643c87cc8d9b21cc36640618f0e01823bfc78500c11df63bf80608ee71df403040178ee6005a3b8c771002d1dbe3b780168fcb1f943f788952005407e33485af203d414e393905286931cac1a447378e4a1cda298c7290a6114b6394852c8a5f1ca429745338e5214ca2dfc5ad0b7d17062d685c0a17b196485e50718b6a41c2419c72f106520c62d988309be7195c6f9451f8e5a147a84cc249213140ee2d8903a9fb3014c7ec5025849a40927fec68b1ff9404e3969012a1af19d480b4fd58e663f527e5c2291f95049601f81248423014410843f380a60fca1fbc05307ed0fc602983f087df014c1f743f580a60fd23abc72f0ead07d602081f486a71ccc1a945418e6215023f6c5470fd91d063968740816b00f405a40b3807a02ca0ecc5b703b10f062da83c0825700fc0954127807e049a068c04d01a1177e2d985de9f5300fc7d440b7807a02da094c03f025104b601f812c8b8f16c42e345dd8b6617722edc5b30bb517662d985d883e701040f941fb808207ea0fbc04103ed07e602081f887ab010c1ea43d380860f4a1ecc04307b10f5e02183d687b7010c1ed434d8e660d321a7c733069d0d4639983508b9316c42e447458e5a1d123a1c72d0e851cfe396873e8e7b1cb439e50cf8e4a433a702c0411c091b3e32986ce9a3b196468e50378e6240da81cc051207143561f985b5077a1b8a869c6e3022e259a7bcc63304b2095c3718dd389c2138c01949678c66259a68ccdd31b9e346447dc149007623ea4b3c6310136406a407c967064d110e1df8443005213a22e8c6710ba11d46393867508fa1d447bc880ea1a31b4438c4d878b66083c6c350cf8e521cac60850cb8dea17ec38c504b85d60e24825507f8cfe16cc2fb907ea18b16dc31981f704fd4306213849508f942f616784b6a1771bfc3808c9a9e9f0cec7a745c58dea3e642e24ecf9dce16ec7674e999f5e16aa723ce471d32062c77150a582c20732838c41308320f027d7c52521753e1e0bf818b1c613e060ab81550e393d3e19c80809c1f180c19c871a9c0b01a401281f69be719fc25686ba896f19fc25b86ba9bcb0cec09a8328896319fc30084b10d6921fe838887e8a0b1b4c282871c9b9b16cc6c34da7900224d23ebc86d0fad365e2158f82922706146a3406380c6244c40083731141361e2fb88309af719fc25986ba9a8b17dc33d86b69a571364297480d90da20324d5c38307022402489c36d00c523ee27590c090a700f4020828280c723ec48980410a3e214c0318f07100226aa47dcd1d11f2351447d8d2a9a8b1bdc695c3691261) (ReplayFast.packedGroup 6 0x27c478582d3058227944f089ed078e1d9419b90fd07b63cba785c9e513c227b41e389f1138227740ef8f0b0a4a0f6c16982c11e5d3c2e38c8f0b08360f6a785c7190e3a08ec0fd8f0aa28349dc93e89f31f5a45043b289eaa4ff17d438f5141a4fe45044fa8579250a1984331865513c227044f8849b0eb20b4c1608f39250f15d426352858dca45044fa92838eb21cfa93dc397106549e61cb8fd2a283450493bc9ed0dda27928a0d14124ee27728a0d27d13e6196c8a086e524f2224493d882f138207c47d685c70ec617844f892818cd6190c24d8694a4f349f44f986c10dca49e439f527b912220bc93e89f32282194493d876313e20b04335849b0d3145068a0927f93e649f637489e4a283450444686c124f22784330927b8dca1cfa93cc76320ce27c293bc6f113c945064f2902f13c21b0436186e50dd21bb437889f313da277433092770a8e27a493c852d22821b3c7d0860b0c2627044f885e10e9222444179022a4f3278437689ed079e1ba44f98661205e1b0c296852f0c16184c93b84651f5a059c4f086e913e6198437889dd0dda27b436086e5113622743b1874913e22244417927913820b0434b85e10b8e07ac1ab89df05ca0d4412c80332386042c8c4527983e2171c14285e1056e1a5a93bc6e50e8912ae255885ea4eb0adc9305269a4d22242939c2e51f4a49c6187815b024d49be0f8865f04f921164228866a4db0a1414081e7049e00ca935c5e30b7949a64178696a4cf190492d837313c9499619b8fd2a4c7402c3a4526183b609f292fc15d0a51451e32f9146a4bb402c34a525b8dd21cda92cc60300c6020292bc1092499044614781fe821f044408786e2a4ab10c434590a88f371fbc3cd52538d0e0ab2928d2470ee511ce30f862d08d911ae239862508d5119e233845b0c751e4e07287930945493e178825706a149360ac8126a4971734100524981ca1ef40e352478f4a04c2922c6270c7211ba921c18b01514906080817f023d48fe18381288fcf1bf42e447d58fde1eba2f4c4eb07660f22161c77f0faa0b0a2f3c049007207442f382010f0a1f0c3b985e903c51e461e487e70f2148f607d84d0a4771184268523981ea133a91bc07f00f614a28cfc07b233d48d6098801303fd48ce0af81cca46310541fa522f80f20732916c61f0c5a11ba854c66522b9179e01c85e70bc642a23b6c0890ed948ae0828126a45303dc16c807b0399489e07890a4a44b470409386f70211403e320900ea44710043c0522181f6133c03f82d8a43f0b8c193521d8d0e083c2ed521b8c4a18e413e44638cc61bec3a2445588aa118c31d5219843e00e4023814120d9485e0a480ff242b13e409946cd90aa1b32089c1130dc5484e17186e2a423075c0fb520f823a003c050520d820e049a905c31b0dc5170e2e183d6a41302340595207876a3f3c2fa83d6a40b021405f80a30f2b1e2c3ca520385de00ca060c085018147ae8f587968f63040c0b781330f521ed23c4c087014205bc3d88788a4031b7c19551ff846207da807d00f0e6d47f611981f4a3f704fc8f681030f2e1ea409951f9a0da01843d587ef026600541f04c9b98020d6c64d51f789d21b8a8fac4d909aa31ea8f9c359141947c60818130a3df036406b8ed4a3db022405f4e5781ca036c72b51eb8f5204c28f4c4091bf9479e0e88202a3cb16ec53a51e381b647863e5877e8be31dfc3ed85f0a3bf070454251dd9dae3cec2bd8f34a3b709141494fcf881e3f3a8ecc1d103c1475e13981f4a3ab0bfc6c58d8d1ac236142bd818d11f5474e69391d185fe364a8e7c35506d20dac4e251cd8dce41128e5c37106b60db455351c9808600f42364f4d9eae3d341d08f3ca38f415c8e2cf7b0b0114061ee8500a3871ccc17286f706a218cc3714f978e663e5a8e0c15d025946fe1269018a37b1b541a851bb85d646728dcc3a71dc146de28a811b236b1354278501da03a0ac28d9c0f1016d46c6342863aa35f1bec172873f0c4e0d428d6c495188d46ae1758328a353088483651a7a03218bc3ab51a585d60e2c1a751a38a2a15fa8acc64922b146861ac836f1591467e03a82d8a33b0e1c1298352a337046c2795195a0da46528ccc67716b5465e5d98caf03be2c3a8cac82d0a35464e3798718a3233de41a6518f8e021d328c6c20f065d462e36386130a59462619b9172a30f224c44390570e9a181c8c2c6c10e6d460e5f3849517a946061c58756a2ff198c39f510f8a26443a8bec6f722cd45ee03a812687db1a141f685d8a2f3077c37785bea2ef186c1a451758cee415a8b9c2e31f9145c633b80b9052545be1f68f7316c145b637d873ea2d71a24436516985da08428b3c3370e3945961718337061d458e1248280a2c30924158515f8dfa1b8a8aec2490c75456e26b852ea2b30f1c2e0515783e20c528aad0470c7543c637e90f0a2a71cdc7ef874ca2a30a0c23285c8a29f3de41a8514d8dfa3e828a5c6170a5945260458032a28f07c42e3514584b240628a1c5e10bb545060f885c8a27f1e043cb504d89aa413289ec639050144ee078846ca27344e45e1835f185544e61bc836716e944de03c83d4a26b01d4268513385ca0c42898c1f1225f197c2e4512d8d1618ea895c7010a2a1d347bd857ea25309341a6512785ca1b8a892c83911261d32891c6470dce1cda890c24d1fa9))) (q (q (ReplayFast.packedGroup 6 0x16c42db92c6a63b16ec6b5531b8b620c5c9005319827e04ca98bc7f50f554c5602580471a6d4c4e0aa93118dba16cc2da851109020fc21cac6df0b6616dc108839506514c3e2849200a61b35cc985cdf90af6381a09cc6df02714c262d885b7046a07da983c49b078e376a982cde309d63832981cd6b09d635c2980c2cf0d754bfe2d885b507ad4bf62d885b321f6419496047db8fb61dfa97dc5b30b6a141c1f952f981ea1aea450c28b0585227645088a50101226e44d889d01014bde7068e010af635e297ac45d082e0f52979c2cd04761ada48cc6df12314ae601f92b8a5e3073403d815325df1b7c2d985b706520cac1c98210a5db364c69382fd1b914bae036806f03994ba60ad812ca5cf16c42d98a5514a6178c52852e5943a178c50d52e38b6216cc5048a070bc62812961d2c313f94afe20b80f508be1342644c5b10b66320c64685e319114ac695f92b0a5a333940c58d24a5631b4495892d1039a4b8695a871ea5bf066c19452dd845e480296dcdc9075a36da96cc5b10b6a4b5e20c83d6a5ab36042dd8dbea5a735cc6e383ad1b654b4695890a4a59f29dc2f18a78a57f4afc0af806d039948ee07a923aa59b058c0408237259904e609c832aa59b08cc13f52cb8dbe16cc2db807b02c6084419549518da2107c4a84ee98da23ba2964c17702e6406a963c23303ed4b160968d28a587359c6b082fd1a1d4b066bc8dcb075a36e295fd2b124654af616486b6a5770e5c3ab52b9820e4ade046901aa56b16c42d992b380fa01ec30252b180ee03dc078894ea55f01dc0e652ad883e1ac407d84cea5571be43a251478dfa451a954c61f0c4e0ac2953c317252a4a9632f8fa0a52f0ed41eb450f8a1e1b8a94ac1d303e549de07987c4a2cf0bc412b834ca29f172411a8fa0a2771994141511b81e603ec2364f7981f244ea304c0f72149148e26c853285ef19543b1928e82f7227444d860913ce05ec17b873305ca1bdc7bc835122ce4624291920c85ef27740bd82f713e2446c4e08377252d446e0bd92950ef71bcc8bf475b8cf617dc35a417b85ee27c40bd89dd0ec64a520bdc75b13e6446c37b860913ce0b9495289f5113622743999277229e461c0b3883923121dec08389e909be05ec80d86e2a54b18242b989e6a54719548b6460985ee27c430489f5253f0e44327c75f1065182630482f713e2193c94bc9f30caa4a3e379873e8c9f45047c489e902f2193a7c4c70109b23e2235fc5331072224c86b464f8c9e093488d464f86a20b9494746098e021afc3a4888f111a1dd438091410c1227a426c8f890eb627ca304c7010e4e45040bc875b13e61cdc304864f1382279412684d506a20b74438475b85ee1d8c4f846bf85ee27c48a086070d7e1d6c4fa87010cea278c2b689e909b23e243b189f28eb745042b785750eb627a44f189f3109f136495046bf8d7e27d41c88575211e278c33989ee8d7f19d44f1856d13d20bdc4f891410cce1afc26c8f8913e6195433a89e30ce227bc308860f0c26226c2968835107221c444982dd0e9a0df437985f71b9a12c46a28de50e361ad407d8fc08d7f1c0442746bd8d7e187c35e52678cae12f435a48778b5e21da17bc2f713ea0e2c94b926713d2226c44e83538dc20d4a933d29f04ce499a94fc9eb252e134c36982f713ea450494f89e30cda126495189f30eb245fc4e0864505821a64433902f20814a8e32092a18e6e3f84820529f85ee15d44fa529d9042410294bd29d24cf27cc320929713ce499c4f482f713ea13648a0873710fa4164297816723494a763478733253a1bcc8bf89c105a60b046dc86e305ca0da44ee529d85ee1d644fa529785ee15cc4fa45e78442179a93ec6f30eb2436a933c2f70ade27d21a9c4e509ce05e41a9825704b200ca88dc371138114fe29f8f74963b178434a42f785ee27ac13389f30c8219ac8a0911b05ee27ac380856113cd0bde33582f70dfe1c044f789e7163a27cc933887d20b21c044f3856b24fa27a258ec2eb0b66226c44e87330de64a747cb8f7913d24a5c41c889320ae0df41a98175209608346e942f78cd61d24446877524ce27cc448882f100a0bdc4f0849b0c861a6415b82c11382198c1268281013a113c58e842913c615b44f442f78cd61d24446902f0eea499c4f986f3111e1c9c8a0889b113a1ccc330874513ca151c4f484d70a5a14bc30b816710e20b7417b8515229e279a94ec4df0b664a6e3798f96a5331264215847aa52f226c44e873309a61b8484a8f7913c2198494b4fc38b663f0a94bc5b3208214b44f1842523614a561b689f2a5271bdc172830ea5230844193528f86da2772946c67d072e2122945c5e30cd23c2a944c23105a14a1613389f2a4fb1b1c380904113ce15c44f142f785ee27744498777111e206413389eb228215f424d89e10a8e27a426b84f10232462217bd14124fa0bdc4f4527d91261ddc13389eb0a8e278424d857c85ef2234817888f10321c9c26b852d09e2185c17b8870a4ef0e044ef9023849a408a8c0c17905ad099e3798266a1c70454274502386fa3e42785c6452045213e8c089f484cf1d94133873e8c7b213441b426793ca1d9487189e10cb627b41e386550cc62704785863d0a8a27a421491411f320b4c797826304ce17042288807109d3e661ed841b1f313c2e3b290e30e7a198c32d86551382) (ReplayFast.packedGroup 6 0x406c035806900a2019c68c82d9024e0c546e0838d02f93706079935305f22272494c5b10b6a0f644944d2b988e1c7a494c0a70cc61b4439f87590ec61d9431988530e8a3dfc98389291a564b348f2931f03ca1c7c7db935325f64b3c6e082fb1a3d479636893071a564b3417a91e49a5718cc42986df0da20a0c6958fb7261e49c4095530f8dbe16c4368831526a64b3c8e992e7261e4ce499dc35514354ce61e3933786aa283a987cd8505fe346a967c5b1259d4c1e31988530dbe16c42d986d10e264ad409383112612079413e8b711f6e41949a9841f13f2282450189fd260e2812494c5b10b6e1b4449492cd23ca0bd498f81f7062e1c7c03f807b261e14a2966c12b024e0c1c0ae871ea3cb479429c935323124b8a91dc093203547966938fcd0a7235727e6c18d028a096c080811d0f421e3c9bb933904e6339a494c63304fa0a0c079920907ba16c47e682f502564d4c5b8871523a615b426389291a36344499a91e49f9b03cc90493430b624b347e6923b00fa0cdc0939353259f4b8c4fc89fd140a0f1c6f052cd8dbe1b44187812b26a636627e6c6df0da21c5411b84231f9a4d4c18a92b7a5c64c4c50152b1a59e29d294ec4f923f7035c8fd51e39aae15ec6aa4fb7a6864ada0f2c63303c93dfe33186d10e7e1d942a687449b334b8c9918dc89b03135c94e4d19809a019415a82d898932dbc5db83811a312eee1d48bb99b8615ec6e242f984e618cc42986dd0dbe2dc438982f900a20c849ac4b71a6ce360417f8d1685f30be41399367268a18cc429825b11da2dc46938d1b1a26345c68885bb0092074411b871503c60b649bf87c3000e0a1c3c2877d2496039468f92cd1a412dc636f86dd125248ec035901b026e045a494d367037a0bfc6a48d8102021c548ea412381ae33fa090c1bd0dbe1b4417a83110e261c5499d937f05f24cdc0918dab1aa237746cd80e30202012409042f987f248ec9aa4123a6fe4d1499b82f91aae352c6a684eb0092038c09142f9837a04041d58d991b5e012499681c50241029e33186d10e7e1d8c3b287450c661b7c05382f926964db418842f98c66214c95841e5850647fc14040a78cc61b4431987450b6216d4053828303ca4d1c6b541e5814e358412d86630da21cfc31988530eca1d8c13e828301e63edc6bb82b70eb21d142dd81e5066e0cc417c82ff25d2343a17cc6330dbe16c42d992e317722efc1ac8b71069a0df41d78f7f0e9507966bb84071ac216ec11080390c660a0c42986df0b621b4412d8d67061e1c7c17c91c1140a2eec4948baf03ca343c1ac8007028e2dc43be8d2b094231227dbcd61007216c42d985b70e26419438892b504723edc6b383f9083e35c416c8d6d05f2087c6b7814f00960e6c6b4829d0546358c67991e323b1029e05382731aca311c1d38d66a4d31a4c6b74c4988c235ba623c337263d029e33186d10e7e18cc14091ff04624e5419b80a6988713ac97340a78cc618cc14082b7199e1b4439f87590ec618c436e86df0b6216cc12d83111ace029c6b8871f0bc2419420a841b083e35b46b58d6f08da111c9cb812f09f214446228c491886311c334926920dd029e3b187650b6216d438892d702ba35dc6b58151024e101c1138d2f020e011c6a38189010e4e4c3c69391014e35bc2229384a72700d43c09393073635a29cac6df0da24e541888d6702824e5e0a88d2ea72b0c1c38a8d0f029235c29c9c0d301aa0b641518cf2a723111c07080a8a71f0bec0a3811ca71b04f407f8130a7171b7c19790af271304dc4b353878dbe06840cd832ea70b107491e5383905e20da9acc11720354d569aa8de1080637f2476d35911da364a9c0c2ff23b14dfe0a681451a454df631988530dba1b7c2d886d100a20c5c80d83110642045a9bdd06d0f42047a9bcc3a91b9147869048461257206348f08d27081634828f0c6df0b621b4412d827324124ae41878d1108ca11849a28d271a2e348468d821f05f216ec0a580e5125247829b7c6330dbe16c42db86d1050209f495c936ea6ef03749bac087014136a61d483ab1b5147fe2d885b723fd4dce0938310a45f01f4917537181ce036467f522ba4560c429b7c31103ed48ae194815182a248aa9b6d36302b23f5c140536b82b207329b4c1a305694d9e17d82f91a214d9683687df06654d8e2d0815926c303c40e6523b8b3a48ea9afcd67074e35929aec46101654d6e2d885b5268d4d66110821b1af947868f081e4a6af00ec01c8d84a6ab102c2038ddaa6a706340c18d0ca6a3056c906534f8b6216d41ec412382461df29a6c0dd01ca3382907c79f241d048e3cf8122a697057c2d081cd01ee03c414053498052049a9a3c46507b14d1601b803b1a354cf60c6933ca687008403280b2824300dc83687a1023a04842759330a6830c1c98f53139bfa15ec70552cd80a618cc2d985b50b3a10441f9923b05060a04020823301f64b349898080a67f022c068533d831e3322450c69311414cee99d8db7042e368a99dc2250436366299cc3ab1b6d4bee20992faa66f0eac68a53359a4615ec69047bfa0da1efc0e353338f5604ca998cd6b02fe3542997c6b121f54cb60bf810111f54cae6fc86931b654ca60cb819306514c9e0ac812ca64b041c09553238b6216cc5048a07140a28341d683a30cd21d2c934c63f24d14c8620b92fea63f)) (q (ReplayFast.packedGroup 6 0x5ee0bd89dea0271d9480951a9811646a204ac0ed01294a5e207929681d303a499f51318dfa44c2883c40f220d147e311851e9fb3103c7ec4fcb80823f2aa02c68b019e0ad2a01c38b1f214f7e17493dea80307c4898846522754ffe1ac8a4e90db1a243ac886c88b342a422c827ea7fb17ec8a353fb8ec61dea9fcc4cd2005426e11b909aa7ef08c413982da8273056c09c53b987a64ee41eb533381ea02da8fcc41109020fd209cc1390611001627c81030265000e8fc800500064cca9fac07f00f20b629f9c04702861e028a6c1f3229a07d29f8c07f00f20b4434082da83c7086c2dd81d103c54fbe37a85c6a7db1a2c24853eb844e053c3c053e98cb21ae29f3c0f327894f9607c81cca7c703d42309208a75b05749d68126a7c3187c317827c925303e48524099847224a204bc099012e18ea9efc2e700654f7633f84310cae18ea9edc64d0852112285ac1532169449e3999126a7b3109c22453d7a01a1a629eac2bf0d2d47ae20883f0856747b408191ea85570acc31782aaa7a719bc14953d18b5e19a442e53cf8bea4872955c65b25554f367ea86fb2797189c3a253c1a78211a29e4c885109a1702935c63f24d54f1e8338f7b0b054f1604687c4a78702b4127809aa78319943e2846a90470f7c2f18822a77f06642a053bd8666491c3ee53bb810a4eea957c07b255d4eee06a80a2a77319742e353b784e218ea9dac2fd06654ece0e881fea763115405953af88ea47b29d6c0230036057420e8080a757104c04053a981124b329d2c03501ca04fc9d253a78e1e04223ddc7bb038d1e8e836882d0a39047e3d1811ea74b011c928535d81ea4d729c2c17f038d04569c2811c8227045408953a388424e7a142c7ab026109ee13d862705094e8627b8132a62f1f541f25217a3d60be21e6c4eb0766485c98b83cc8f5f0f943f787af02654e7e0b08fcc8f471e8c3ff851aa73b14e42a7539b830a4d9a9ccc41b07ad4e5620a83f2a72707cc95281f6a72311940595385a48e1e729bec0f10165457e171915ea6f70ed420783d28993117c2645379883214a29b6c0e1088e028a9b3c087014526de09f89b702654d6611d8080a697021406a80bea68b17ec32986b6a673022c07480b286330c643715323811a21e298dc1071a55488e0259222a61f006c0118080a60f006401080809fa33f4409343098212049a180c30906021b8a907c78b241d4c0620e80f9099104a60948fd19fa204227dcc41f0b3a3ee2185c30103ed0c0e094830306161b8a920c6850bb502460a29240811f023c048863a8a1310740ab85090a51170e20d85c2a59f0a3c05e529584524a52966c479017d4ade14580bca48700dc9bd51e5943628141b08a82a3c30ecc2e683e2a3ab196498051a981d21f127e6c03d01e202027d5c41d0b4613427bfc3b907b13dc632988d09c37040417e811c814b09940524e05809210042e6877f04071f341014dc18072050c023840d235134ae0ae8126990b01e46424d17847608cc2e340058ff641b400283e08537133c264865708e1025604a829b01a13126207848d220d24a607d8faa85f3022405e413986164ba2090c18d0306386a053c6630b6e16cc36f8633125200a409082f9027204143c78307014e0a040aa832a9777063c0c18ccc814f04e433189290052048417c86330f1e0c1c6e080a68f1f09f414180f3016504e633189290052048417c86d10e7e1b7c09c871506210be631985b10b6e0794059807701e607dc13e41398cc604e449481210052198c368873f0ec618cc2d885b3016601e403b80f30c0a34ac13e4139a3120792090c92901fa029c33186d10e7e1d643b187650e8a381409081390e261c5462382f888bb13e46a042f98c661b7c3688283062a119423082f9256e06f42d885b323a64ac48ea933485f30dac36886df062a16c40c68d27266a344468d85bb175d04e608680230c661b7c368831103ca02bc230813904fa0be4388845d031a0ea468b445d96e21b7c36883111776280a17ccb710dbe1b4418891e125c64de20aacf71053a0ca209cc6df0da20c4498d412181fa00a401186dd0c661b7c2d885b70da24d4c08b8155050209f4232937d188e04840fb930900fe01ec38f81390a5105569a984450c66214c12d91e50e261c540aa823726fe0be4230845d01f60a0c0f2808126fa0bd41fc8f7f0f1e344c664804904360374471478fa6fe04743d0878f189203749214c4999b6310c67142f9a3ca1c5438993530dbe16c42d986d104b60be417a831504e63f349bf91e3266a04743d0878f26ee33842bd8ce285f31c5438993530dbe18cc1a881e5063e119405782f918924b8c98951e5a6a61b7c368831103ca1194057846105f24b8c50193231b921c445dd4e058cc61b443a289290046029c39f87630c66214c31886df0b6216d48f292cd0e2a4b5c8e0815d061e07b47028461083a0a0488d80809c0b1b7c36891c1061e18c47024dbd87520e7c6de52cd8da21c7c938c33725d1479631886df0b6216cc3688713256a04b418781ed0c0a107c20d8e0588da37061398da89253029c33186d10e7e1d8c3a289290a8e37047028127256a4b32702c6630da21d1439f8763014e24a42a38dc1231218cc42985b103ca3814056901a9f9b4ac47bfcd5d1f9a349a6e0c63310a618a436f86d104fa0a0c0798465015a) (q (ReplayFast.packedGroup 6 0xe241758435293e05e42a3825904ae15042b684e509ce0a6ca0a5125a24a216aa78c677200505ce0b98116a97312b4a5c9446a9df5374a76c373143153ae1c98fd2a9d31cc43408fbe96bb2d7460d83831669539e1aa8bb4a9cb53945da8369162153961b683711561538e340905ca8171a04a054b5d87020dfc5ae54e184560b429f8d3f10d79537e1698f3ea9bb0d541ac8a02a9b70dcc1b68a02853701cc021803d00da0a6c8e454478cae12b4a2354d9895a10c423643db882e0f6aa6bc57513f5535616082bf1541534e1b7836b1561045607f813d0229534618781390629515604b94549c4f0644713515b89323d92653cca722b5533e09784fca99b0d64a65c35713a14f361c893cc871f0e3c87954c98d0617628aec663014e45727cac2bf1f29531e4178840a98b0afca624821892a20847d954c58cde1a62a61c0430082172281ec4d72079509e3b49426a983019401954bf886a11baa2cc24d293d42661c99098a833092416494188fcf07c43f394590df952f6139830ca9770bac1c4904f02ea42bc0b8901aa97346a42485499a93250daa5bc08f0169524e1c9922aa84f509c3b0949306e62a3aa49d42706b6524aa5ac39320f952ce28994aaa9631a142ec54af8bc252aaa56c1fd065d52ae37b83370e3d3c76a0e8f1ca9531bd48a754a78da61c7aa52c1851c79526e1c982d2a927509c3b094932935525e1e393d8a927509c3b09497049a527ca4954a3823624d2a49d4270ec2524c1b98a72a943094ca4fc179209d52762f083c31f41526e1b98a22a933059c827549786e20dcc4ed54959636178c58f5493a84e1ba4320873710fa41643b0915b02ce524a3b6c0db09461db440842958092011414a549386da0dc41b98a0d13b650e451154918daa1c7aa47c65d27dd523602880530bbd1f4e0ff87d30f552cae59582b915692d5e58382b916ad522e214844ea9130f1c279541da83a3c92a43c64124b552160e9832aa907074c108548187420eb4771547f8cba3e82a3ec101023951ee60e914716e551e601b803b09e551de1b98a1ca8070934a0154758772170aa39c66d0d2d51b6084812a83b30bb40ec54278eca509c3b0946d06b22a42a38c49727b150ce376864328663fcaa37c20b23dd1a461e386ed0b5a10a4321884d100a20ec7f986910891459637b9164a8db1d94617546b87264632a34c11909e1519e1c98ff8a8cb215443b546389d63bc2a0cc3932831518626f86e2a8bf00c41e7914ea8a719b4a29545d811a05f2a2dc3d708d551661e1811909e5515e07289b6a8ab044c0be5453892e1a52422c8450d29514699c81baa3e70d548f9544b8fb220bc1488697228707f48a143d388320f4a66ec35914e111663128cdc876f09241db8665049216c489881f108b10ede2d8865f22620edca25544f808200f413d544d86b20d5c4ec515fa262451c8af944987725122a25d131228e512620d83d2a88f10c423751578cde3c2a37ec6fd22ad51161d5839d1dc5510e1c4834ea88301ec03a82d0a87f0e24890543d8ca220eaa1dc23705a1509e3b09426a87309341728350a0c719b48314b0986de2c222e3c6fd0b8d509e81594268b831bb41e385c1286f135c21485329e33023c0594edb9e320eac76d5435849a413aa19c8450d2d170631e85c0a8630b948ce43b7876e18eaa17c0f3016d50b630f862d08d14f2e9e583509f2b19bc34b45c78cba3e847ca85c69f1b0e1c7c65411871a5042a15ceb5031238caa14c0610fe2128a5b1ced71d2a05fc7614aa596c62a9459154278eca2c941b78a90a84b014c1f58032a84708b4108542181ea4f12a0fc63f0bc64a2c4229178a4a7083c929541d87463b5aa0dc23905b52d8e16082b916c541de03c9076a8330a0499c9160a82f03ec16d43bf877e13a2552c2bf154950568578032a07740ec1084f9583d63e528a7c5c9229e07ca880d01709b244044465373811a02d242ec85d10c949ce1ab835913953e961729273020e3e948fe8310a4e70b9493981f500f608cc9b954138cb21aeaa08c2531fa90766128820b03b14f0e32386e70b7d12fe33793c2897312fc25c540f86d60da44e5507d8d0e487410785e120f950361268f90a817092432c863aa8133dcc90e9407882a0fba816c2bf2059210e32c843b1085500630f8756a7ef192431f8c3ca0eb198c1269074a163130c85852598c024962001c04700054646399919092ef16bc4bb51518cba454208fc149023d4ef60a093bc9c0b086c702430382b60c0a68cc0691a314dbe310936ea1ab014c86a4f6f88523dba9f5c6fd28014f5620693eaa78719049ea49b7820626da1e6c3ff07994e9608193a4a56f022495b5385827e4e1229fc5350a7d40f6376903c929f18844a740058286001285ac04f2169386e0a38e1aa753036c9d440a581be0292966c0db2599478620391e0a2bf16c48af5215828648529c0c21527013ede01e8fb6a5e71964979520581aa48122f4c3ff0bd1492e10d924aa40f106c903537781e64fda99fc43727850c2e119830a8a13163428453018b4a4c028ecc21523b1079631081e4a597055c965523f83024dda90fc15b247d47be19b921e90ef19cc43b40c181aa03028ebc23123ad395e06d91ee93bf039c72b45d18dfe1742435c13d10d51f0637f87c0853b08ac14e48498cfa2122281c3b90a05) (ReplayFast.packedGroup 6 0x83ca024ff18ce63fc237ed43905ca1bf49a890f0a8c3023401951cd8c8e47323f2c73128c11b2e36586c7070a1f947f65563aac6288c1b98c2ea9a31bdc020803f0625450e37b94d0909719bc3208737110a1f6415d884b2286403a005c00b03c1567620a83f0ab37195c25e84350a8611a2415c82b1fe5566611e904eab2f32dc0e08a8aa9c303b414f94e0905720ac87f5113a0b2444aacac84d1fe5564e33a86771659564633586771691563e1b98a26ab1b48745a8558b870645d2ac4c64724b546d628a91b4ab0b0e1482b55838b16150212fc61b04bd55a67c18839230d51de26a9476a913135ca4454778a2a13b2228c42909ae19241e387270b5a30347d9903d106e20d44268805107620647f98451089219c42798221081603840a485ee9eb7178c7ad50158c7e0f1c80a90fe8e4718fc1e384291f66126c39154658e0244429fcc66b20ad3e8e26b92a090ff126492d887f1f453d762f18f5ca02b4054a3853598bc655a29a2c4d70c8e4a8293ed465106d497623685549fc350dc7f090fea18b012c02485d2a10f19d43a44c29a7f2216a60ac42b21b51f6e37a87da84bf097c228481b892a109c40d47db8cfa17122f7c7db0bdd30367d9863d22b1300620983f297e70afc8314be58cd64974833464d8c9a1b1c36090c52129171632985fb268a432c2e286b5210e1c6a5e9c0f705b52dce20f9358943b402ca3d44df943a30545b984df20262f4a26fcbf3181a10a450e8c1509be30042b3856518522f9486dc67522013096335910097e728742ad8c14943b287417b8b72943b436c5f284df1802309450e927d1079287650e8c250936137c6008fa317e5436e50e84df180251dc60690b320b220f486d547b8582418aa3bc4df180228742b78c2921ae224c3bb90db97e6309e24a8fa2943b137c6008bd3143a41647be90db184a54ac6138c28a4fb3df4a959476984f2dcc93e8c0d17e615d461350db943a3df482c8b7317a6137c6008bf30de61d8c86d8c0d1b2e21645f28613202e51de2ba8c28984f365c5f24a1d97e620f426f8c010a2a287460ec1c10afd2dcea3b8c26958f1d7c93d44df89be158460a44df983a137c2898bf32b0615cc6148d9709ae40c441a88391032224c278905306fa04ec9328b730236287226fcbf32b0615cc6148ac709be30346cb88391126414c1be813b24ca2dcc1b58a1c958f15ac6068bf32b062b1c61386f32b0a10ac6cb8837101a04ec28883dd08f6126461286550ec61cfa563d5830ae630a4563887d20b23df47cd8c1d8ad63032563cbf324b6448c1b88641183a2b1c61285fb28f60de450e5587a0ae21ec44655858ae630a433a95838ae22f92ac0c0cf092148d63d487d1246902f604280bca70b1064021804d01da426a3dcc0d7270a1ee417c557f9e7a3a5c2758f2e9e8f0e947a3557d81e60b6aabdc431095a11a2abcc0b526e609641a847718ee21edc0b65069895a19fc834512d84a644b2abbc4d9208155ce1ac835713b5552e32b9572a5e73ffc94a85da859b0b3497954e38e66538aa82c72d2a090a6e2ad829aa8bf1974a2f544d86b6513295bc0d9256d5366380954aa2b31bb48ac45d38dfe174aa5dc65729b14576396915ca2f318cca5d4ff38dda3fca325c64b22f155d62d386088617075c185526780924942916c4bd08de11ac91684332732499aab9c4bd0d7555c62f0956aaadb01f4ab6556fa05e216227fc04b008e13faa61c65b298555b603a84caaad719b424c8694aad319a434a556781121ec2ab2c3c30bc24392831c64320c5558e1ac835b152155861ac835513f9557e1ac8355140155761ac83551415556e1da83d4a2ef1f848179176a6d306949b452bd8cb21a0495e55598cfe1242364c6c92129555e24c8698aaab126c3218698aaa719ac34a4fbf8e6216cc3438fbea2ab19fc8aa55518fde0f8aa4ec695293a11328bbd1770a65553e3958677048a20ea37dc6fb0e812dee24d8b7aaa831cb4aa050efa1de400aaa6c66322d9420e34591608fc7420c44a87e31072136480186130a65552e33a9002aa9319dcaa4427584da09d431d55498cea2d0aaa3c4bd0d7955161ee847aa79b15349e6554383621fb2aa0c68b22b954fe11f82bb04d554f61e193d8aa772b0c1bb8b6eaa73190439b4e9b82363a6aa9bc66b0cea318aa9ac04f009a06ea979c23327c24bca886c4270d2a443423d5533a1ba3f7c86b526f849249baa98cfd50c4e45b2a1ec72b0482109ca1e5103a206216aa97c6772a5b216c266c4cd202d54ae3359016aa53025c0be514b8e521d24447914b1119549e7e5832aaa4b10d42a38540a82b1984a0a552389be3e5aa90c4cd0a5d547e438951d906a14b27f2cfe5111d546e3178280aa33196413f551784160c9aa8ac3cf0781174e33885d2aa273e348b38210aa23220c891550f8c7e20ea5c5cb8b1705480e1769202aa1b53eca85ca192a130d6c53d4b8b9766125c5c55507945a0f1c53a55058df6484aa81c54d08c553c61c194f0aa0343bc3a654f5a9ea2c441b989d0a04f409c7d947e78cbe1f9a86fc6fb21bd53fe41c8fb2a9fb535458782b916b553ee1b98359183153e67508f6909d63d7aa7bc0f124655376a6e8b6ea9b7536c5da836b14f553d61b8836f14f553ce0bc919ca82b151c3a2514b90e240bc8a544e58cfe12b435c429b8cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a962da85b11baa01e462b876b0c421b4405382b100da1d141eb80650e261c5462386290c6218cc2db8aa505a603b488d8393056a0c840dd8fa70a992a960538b2319822a9496f82c125fa359407a857b252137561588c570e261c5419d8c4706721dac0538b2305b633040e68aa525be0b0497e8d65016e15ec6d984611b59345668a84eb1b552a966db8d77154a0e941c98dd4a5fb0b046bf826919a933067058cc11b5d4a466fe8dad19830b0496f4c57856216c42d98cc121f61c5ca49841f18ae0ac42d985b1066e2c8c6588cb7176e507c58980a706da32f2660c2b1164616c470b833721a232245df8cc106d24b7a660c5b119120cdc5df80a706da3302644cc471b2a16ec96c8de298af48cc97b42b18dbe1b4464482b125f92ade6ca8db904ca33a2158c2b10b121b4464485b10b6e1dac05395a30dbe0c3ca498c57256a2c8c6d48ab7039a3592930c6dd0dbe1b5c368819d032e434a55bcaa505823e345668355156d0ac66448c5724c2029c2d985b10dbe0ac4302822f064e0e4c5528db28563246436f85b30b6e01cc03f92ef026e406c15881b301964a42158c07f25de315c93080a70c5218cc6d98aa5036e0ac2a49c5b10b664f0e03c80770c0949863b592612596509c1b88af2a5db16c42da9398a4c31dac965876b0b62322462b94271906178431986212a221fdc93093c2a597509c64751df8b6616d4ace4c578b6616c46448b230c5218c431086d104724194ae88079083e105420d842105b6124438e80a70ed6162423494271882315c24b8df89b9319a4373900e99131b4438d8b2329265754ae985b10da21c7c3b28dc925b24b7c1608c89259635fc6d585bb23be32c2965c2d30dbe0e4c7fc8327190a08ac16d4c8996465754368871f2926574c3b28dc925b218c436f85b10c42322416992ed1ac235ac2dd8cb107260c9c11582db01f6446caec8d6e99132c8caea8dc925be0b049658c88a5bf16c42d99494a59718a43198d6525be5772644c6d10e3e4b64a4995d52ba61d946e485b1259632246b28d7f1b5616ec58d95df0a52095c1ab8c22abbf1b7c2d985b700fe4bbc10895db833a0c9a6e4d5d52bb637246bb92ed1b6e2a9431486332bbb0e4c15852ed8dbe0b4c07b82db0726081c1934dc99b92524c6c9821f2baa1b7c2d985b702964b6c1d182d31baa0a1c14e832b1b4607440ff87850fba0ccc17a8fa925d9576eaea95db2bba4b7e36f81a125bd577696d8d76abb70a8c16955d98936313aaebc6931b71574e36895d2abab1b4405395d38e361c7c2c7876aa92716c4a49831723fe56ecae655cf864e573c0d98966ab9f1b7c0d454938082246436f85b10b6e1b4418895cf0462475c0fa95c5020a57444b394930dbe16cc2db82110351574607682a305b1571631986df0c4216cc2db95c485471b7c151829f064d573eae695bb04525722ae6cda926bd572e11881f4ab9340e4ae3c6290c660e4c977819b056156ee36f95c2a6574cac70852699aee49a46b24dcb9b960ea46bc4b2393762c8c8bc8c2ca5fb56ec38e8327065610840ce92fcab8b055490055c3864e067419555c19b1e16ec6ef55bf8c6216c431085b5082e56f623783d896470d5c1ad8b23014e331291dc10d247540763148633203a40e2addc5b10b661b44117871d2a2710843024c89954a029c3b594271911528e20e84cea877528c46b51938a42464aa12c6270c5e1ada2e9c51107ba174a8c8c0f72875427620e909c8ba741bc7fb85d2a15f0e0c830c2bf1e4d1b4e77b8f690af63d9a12bd5b905d60e24857906102760b5c7f4919104ae1b4c3878510a09700c410683f084af05c40ba95b920960e24830822d04ae5094a8955b99f1a00627dec8d706ea24d277ec37706f6227200cc389281a006200ec65f0bea4fba00ccefd003a1bcc00c401d8ad615842a74019a0960e24830822d20723e5c036943b003a084400c8fbd2b7900661c4806d003a412c830822d042240e47cb95bb007e010c00c80730e261c5c2eb95b90ae224440688561099e55fc7328f391e6611e44b855bb8bee19ecade4efd9dfa3ef63178fe89dfb0e2400e904b20c208b4108903900da0bac3998efd2b6256ec7de55a98da61c627ded43b1f7a1c24ad455bd8a1a1762ad4d5a91e7d3bf61c4906100da50ec01e80412b72244477e82691c8556ee2b0923292230ae41608910ab732004adbc8df06d6225a439c8730c3a21daadac6010c06020286ec88d205e365a7bbd06f09bd25768178775212a1b0c86e494d80d6019c29449418cfe014c02684311eed24f64a0893d12ba019c03585710a51251e2fa84de928325744a6806700d6144c29489410ad6251c6cb9059107a3074454495d92ba159449e495d8ace15842ad895d128a30544a355b388564402ad2c687041e56948ae55b18bee1762840c23f210156be1b988cc8957199425555ad83ce450aad5c0b3016e196404755a987560e7477253ab80a64eaaaa8c6630e8946f68dd82530d0e083c8c681a705691b1e3638532a2ef554403047e38cc609348de87448c2b059ca9641a9864e06a4195434989b21f8c8bb8349111a185480145d18e963fdc2e8550f88220fca7f8c7031fe1446626b91189f7316b4a87445381ea3ee2225c4530c16112aad3d08f042156962ef85db0776501aad1c23503e9568693b8e48ab3f) (ReplayFast.packedGroup 6 0x16cc1fc8de324da142c69a805f00b60fe46f093551f26100407d86b30b4637642678475090633ec06192350f2d07fe198831103fd142e2d885b307f2142c9368de08a170fe47c984010667142c6ec43118dbe1b4418891fe83ff346c0a382191b0a074417e81ff0f0a1f7419952c1893a35ac1d180d71b9e06cc67d449d86621272948c08b24ed49b611c86af0c094966158825b031e02828f4c3ad1ad5472e06b80e319f1428635791caa01f19a48074daf9b5e01443148633071a42846d7c6df1b5d474e01f85b70b6a024c0838032a397524ca0d51c99a6635042e68d36a147428c6b65179a2f210342058df4a2f347a470550c38b6216d497a50bf82be3f5a851cd630b9a35da7d3c6470dce4f248914f93880e10346ee45698b6616d41f9856907e13e461f88dd89c0b16ec6c684eb1a21375666d8ce309d633226d7cd152339357e31986df0b6216dc3688d5e9b4b35749968d269b0708dca0b4d7da606343a6afcfa506a1353e70b8de30b76365225ac4b51aed34560b881752035330668a8dae996f34a49968d5e991f06c41a84c898b6216cc20f932e976f1c4c11d85b10b661b4487d90c91911032698387c48157032405587630c421b4439f49bf96260da45db4913922626be0c581811a190ac62d885b72b9506a691992f0815732dc4df89af01560324314862103521c4c64780f325f106a665b80ab066e2f1c62381a923a632dc0558337178e26fc4d792b90c661b7c1a882b0991318a43108c890d7132de055836d06e60cdc5064c99a60a34a24d7cc69135e31a405586210c66311c1418c98905b1884031882c993302ac19b91cb164926be12d8371135d323e19d871324b1322638986ba9907333c6b282651ac131a63198fe898af16dc2da806d298131466878191199d106e14081f48327064c19740ab883602acae64c4f9a9a353c1d68d46970f08bc1084aa59a9235341328ccc815702ac2f486d10dbe0c3c7d48b71141a25f61b98bc69227244c687441b8192106c4be85b30b6e08ac10882c90bd20c9405586330dbe1b441878f91239626be5928357185d25f620d85e9093b1b7caed441b819216cc2db95bb093a106c11789ae893b1b7c4be832902a64bac0e6807900ee12724bec325255e4bba20dc6290c421adc2d486b881570324368841b0e3e1c7498486af12fa02aa4d7d5c7042125f636f86d106220564ae640ab81921b4420d871f0c064bbc368841b0e3e032448c871d0d5e16c42db95a30c0202ac984449d923256ec192901c8157010436f86d106220414055441b8836010448c80c90c521884368897d0e361ae43b4849d23fd25f602089190c5216c431085b70da2180430195a30e22475435d80811f0217a220dc0c90bde25f420d45ef8da21c7c356871c883703240d485ef0da2106c38d86b325b517be6bb841b8d621ab496041a981921b442f089af0e3e1c6c0d486b3083617bc9af897d8082107448c86df01f2058404082292b8517be2f086d101921c6c3598da88837106c2f089af0da21c7c064871b03521da4494441b81921b442f089af0e3606a4359841b0e3e4b6496a84b5075a35fc2dd8daa8547117c1ea41a98836032436885e1135e1c6c3b4871f123218a431086b90bd2055c0d4850b0bde4b6415145ef8b6216dc0208231214607d2151c6290c42178406486b912321a3c31886df0b6616dc2f7822b04220b2416582a301024fb4a6889352392268447e897d03be25bc24a8d8a8bdf4b542f093550bd21b7c193819d0bdd142e2d985b50a160fca0d4c5e1135e1b4438f86290c42032435c85e902ae106c38d87690d1e16cc2db807300fe0fe420c8413154a0a740ce81a90bde4b520d4c5b30b6e0a742f489190dbe16c436891ff23ae0c4408281b30352259a2f7c22726ae12d40a58b870092313c6c58d8901ca17342f74c4f8b7607446ed8dd901ca38125c3cd7d0b76366a552c6290c42178406486b90dbe16c42d985b7064e084416481f525aa2e1c2dd8aa51b9d2e1e6c18aa59fae0e8c25a441b954a106a055d01b0c4216d493680ab1f252c8e1af8a36954b16c41b98a84935f106c19b89af06da24d24d7c41b066e45e41ad836d16f120b631486210d6a254407d8f4e8837178406486290c421b444df89bd08361ad435b8e0f0e36254407d90c2883703242f089bd137e1da420d849d178d17a636f85b30b6e0ca414e9200896b4c746b0449da9560cdc36886df0b6216cc2db8311061e127411891d703ea0b24ae28211020a573a24ec6290c421ae449495cc883726f48bc82b186aa30ba064cb230b6216cc1588aa50af2032495a90fb0e2e1c4c19b8c4707f2107c20a841b26ae12d46ca8e0d1c0237c46f1804b025a34a40a484eb217e2e74414882d03ba1ecc836849d0bd112d606482b10b6216cc87d841b066e1c4c38b92b50b62320c7068de309d64b12064c2b1066e2a9436880c9096a1c643b29427191e0db45ce44b58e2a322470b40c9867218a431886df0dae16c42d986d1135a26bc65f8c83284e385c86885250a423ebc86a8c991be217341ef8da518d240e425a80c909212a961588c57066e1dac0538b230b6216cc5528cb1196e2edca0f8b12954b3754032806d00f20ac462b8713066e1dac0538b230c6216c431085b30b6a0f5c552886301f23de4948849b15b63144627941f170d)) (q (ReplayFast.packedGroup 6 0x240a88d1a81d7054469a40c38f164dd2004c0c31b7e03ac6d5800923d104462c48de28013064c0048cdb01e206a2004c0c3022200240c28d51031635ac36f932881d70444004815319b6062c6b58ddf01ee03ac0d44153818636fc01e80f303c210046cd8051045606742f4882d02a6376c04090f9245d07860888009031a35aa0cec19d018636fc08c83111b0a0bf40888147006e014411585e926ca03cc01e86d107f2142c7c08080833b012402287dc8223030c6df81190446087c6d583111b0900260888ddb018636fc0a380091a6a03fc0ce811d03c2039c2f48daa83c303fc0238ddb018636fc0a380370b6616d43ce87a10f4a41b41fc83fd1bb24e841f94009818636fc0a383330fbe00249da8d84834f16dc2da803d28c100260888ddb105a00dc0ff80c31b7e051c0048cfb008a1df43c583330f42013c08c86290c6616c431085b70b6a01041888dab034e0bd408e80fd001e04040198d51011a336c050825b2b463f2c6f086b91b360abc349828b13e1069e0618119062236ac0228dbf028e00dc2d885b7062e4c240fc8d9b1bc2096c450400986661e8402780c31b7e051c0048d85008248ec6a8810105f60472004c3330f42069c6d581111bb620b40ff804f018636fc0a3803705fa386c08e8d510012004c91d877d007a001c66d826503c1069e0618dbf02320c446c28e1b034e3542416c0db01ca33ec0cd8d6a866704446ed87c90666039c06d91df1b561f7667d8d9b093b08ac246c29f20710cce0888ddb03fe030c6df8147006e1b44836804b1bb20ccc20984150e3d0cce01b81111bb607fc0618dbf028e41b40228cfb009637642d985b5091a0fc20ffc3f908120ff41998ddc833b030c17d8dbe822304446b580f921f206a2088c0c3075236fa061c1111b56067406180f9227d044606180fb022207fc89f8d6a83ff07fc061818b19b64f8c6ef4111818632246f081ff02321b7c2d885b70da2044466d91d71b0a0c5417f86210da24f8c3a28c8925c62294416411183fe044406e80d51ad6065467d411182221e2c24e80a9088a1f748fec7151bc51f760618c8901f608dc86886b305b6377c053859d0aa91276061825b240107fe06181110f1635440ff8cdb030a12746d591fd19121f746f051fd822235440ff8cdb030a0404061879f023a052409e8ddd0a1234d23eec1110f1635440ff8cdb030a12746d592351ad6030c31987dd00ae052409e939b26ea377469a844504b64c04190831f280a464224ec0df093a4dd23eed2351ad60bd498f8d8523fa030c6a881ff19b606143ee81110f1600dc3198621247e035467d828324b120b6359882ca4b353849c3523f84424dd412d81df1b061a3c2f851fd818648d46b580f91aa207fc66d818502221e2c02d937504b612746d5823723f948d66a881ff19b6030c088878b247e096c24e8dab240308dc07d91fd85b61acc6f141ff83fe030c07a913fa46643e62cf8dde83ff354408081110f3e35ac9988145023a0bd498f82ff1b09030e0ff8dab018606761d58d6a8187030c0af81cd0327377c075c5a11bc5030e0ff8dab0186366c0ce8111000e477c3c586df01e203ac66d8cfb093a02140508185032635420cec0c31b3607fc6d582170222001c8ef804921f200dc0cb8d51033a068469a8cfb027a44fc95b449d8b6216dc12d826523fa36120ffc111000e030c6cd91df21f21e2c01b81ff19f6480466d8085246a35ac0af849d24b2028412d8ddf056246446c28287042a3f5c0ce859b017a34d46ee93f30f2d49660c281971aa1127691a8d6b01ee057c0ff8237018618a43198621056a0b640e68ddf0b42127435a523583fe33ec9008cdb010a044400380c31b36477c02490f91bb61e2c01b814524b2062c6c293bb042a1e043de8797017e12540e352018b6e16c48eb8d8503fe030c6cd8111000e1e7c314863305fe4e0412d9277011a35440808187023a051409e8d6b1a6a464418f82b483ff044400380c31b36477c3cf804d246a36149008d6b028a07fc01e808b203603f417f818d023907fe01b80c31b36044400391df246a361410a90f9009248046b581450f021ef4318862119b611b40c581ff014e377c2aa8579038d07fe6c2821501da08dc168828703fd48d6026823702221e2c2d885b700824c7c0fa91d705ea096c66d8191241e4dd409e8d51247634d2900c0c3270d477e6ed85b10b6e039c06d80e11b5633ec66d91d72522361412d9380818743e46ed822d2072030c07380db1b560a7c67d40c381860c8469a813d0fba00dc83687ab2719030e1169039050e16c42db92010f561e6491a8dab053e33ec05e80c319b611d423c91d71bb236148ef82211bc148d618e839d1b9d04463d39201022143e687c8dda9f2316cc2da807901da03ec0798cfb1bb6336c060847508f23e4287cc40926aa1c5c6ee41119b3643e491a831f1b9e1f3c6238d8503a204440da8cfaa46b086c24e8de0a1f31e9c87c5201864243e69c68d3491cb012410d877c8fbb01240238d9b064234d224ec7131bc510060fe83312b75017e6f1805f0296053c6b595751bb9017e19881fd00be48020ffc04911c9017e02f81ff007e0864024804f020a406c0418401093a35ac3ee88e59b0a4d5c0e890f88fbb16c42db91d719b600d44729258893b07f424e440183fa4b0202fc2190b62) (ReplayFast.packedGroup 6 0x12340708ccf0b624d1c6b9450b8702137a246c19b093a024c6b180491aee35bc2058d61044200e4246877f0f9a358c6bb82210b624a5c85191e6891b4b646b88143272d024e6bb8d6f0816343c2468ccf01c2142c04981470292359c9c28d708127066c6b0849d1ac601246bb82210072010c2d885b50efa1e2c0498d470f4a4e6a049c49d1ac601342db85b5012648ec0198d2f01fa499a285cd6f091a333c0708d0f1aee102c0cd8d610442013402186290c66188493486b9190609fc47b850b247634bc0c8813d0b6216d447187a5888a0f62285cccf1226275a0d6c1ad065d123699c84651ae50bf636885130e3d066e0cd86d125b21c7a0cdcd77264235bc2d885b704664c7c9a081f505ea343c96c8d71029235cc0cd84652671066e01b825b081618cc3108ccf050203840c8920f11ca12346b141958b6e16d4026808b032903de00492d901ed065601986dd0dbe066c0ca811681ef002497690d0800700242d885b5000603dc9cc92d905fa165c86844a5a45e4bfa07bc5b308ea3f646b6847912cd000e00180090f4a03dc2d892971ad903de00493210b6216d40049399017218a431885b10c4216cc25281590fbe12446f78a431482178c52286b501ee1ae2252c0b90c5218c43ef84911bde129407886290b6218842d987dd148629042f18a450a161ad2252c0b90fbe347c01b8def0c6218a42488c5701b601142d885b518b20f5420c8de90292102c2d885b3148629042f185e5245e15e42524c5999be00dc62b840b0c6218a405c849101b601142d885b3088a4eec96c8a4314821e346f485e502921e0262bc5b1252e379a3d2c0030172002402186290c6216c431085b30da20f743d2896725da4c842488dfd25b2290c52088b10bc6291435a871f0ed21ae49178862925316c42d9892892cf4c846b749298d6241923d2c3dd000602e43148631092612443d2800925b20f742d885b512ce4e6449449679ae20f7436e8d2f0a2213e451d49298b66290c36890a310230c8438f47a58c620f7431480b90926124400180090f4a03c4494881112ce1f742b381cc92cf28ec31886dd277e067c2bb8591102524a62d885b525b2119497683d5245e168486847a58006066400483dd0c6218a405c8493092222c40218967125202e436e86d111621b7c02186d70f4924a61ee86dd0b6216d496c81050a2228ec409858b07b228e451f84450a2a481467148139c0e13e469e40f781ee142e3b481cc80070024001850b0f2a4d6c6b947959a8e0624667450b800600243ca850b10264bfc2c5807926d5228670b95d71c01204e00480b90a1618c4319809b00861b7436f86d70da2162c409811721a6315c416c0670399204e05c8043009e4e22408d2d90dba067c28847df8b624a5a3d2c19f21a51e5600485b30f2a3f642b88fce8f2b00243ca8003001203c43d2859121491e963d280f1269e11143ef80db07fa067c3ee81cd0af2128c40988110f5230849d492cd1aae34b400792148fbb01f497f47a5854616c42da87a50fbe0f5403e87dc8fbf0a8c2328df88fbb4d843d8c5971c011e962d984751fb211e43cad34f08ca37aa2b4c58b03990a8e2d885b5082e0a8a285d5bf25fd0cce2d2892885fb16c400485b5245e0f5a0d3c5b10b6a0234232913727210436027810d034d000e00493210332002496c80b9001218a431885b100064a5c24840039ade35c420483331a1e052417e80db00121b742d885b31fb235b423c850b034e04342888d2f09f2316462d92ed1aee1794001450b98a20cce088800885fb35bc6b880b90c5218c40278053010634bc24890ab1ad9044608392ff00fa049a075c5b5001216c41ec40a18f2a0282004cddf02220022041c6dd009e014c288405f809a4522004c0091a3616cc2da805f0a560ccc6ef85391aa2020c6b5815901d615b40d1819f07ee33ec69a8dd90112040c0b787b50f6e1ea43cc9215275237746ed841d0a5103ae2b5805e8107002468d80eb0a1637740a6805f1bbe14e46a883330a5615ac17e85691bb213e452e87b10af6020c0438ddb26ba336a17ec05f1bbe14e46a881030a16377419980091a361b4417e8411083e37646f0871f09f248549a08a5d0f5636140e28dc085fb0fe42858ddd00be377c29c8d510b6616d46ed857b05fa15b41fb84228a17017c0048d1b02ba15ac29480091a36054469a91c105ea34ac07e84211bc2142c8fe8dbe8a17089c9de44018d6648f2199c0091a360ccc6b5815926c2017c20085391aa2062466d4401866635ac02f86310dba4efa199cddf00be14e40c18d5085fb053408182fd0a3a431c98c42fd8b6616d427b84f9272a37620dfc4610aa9017e02f81bf0eb2378a0dfc54f1bbd054e082901a80bf378c6ef805f0ec6153a02fcde302a61dac05385b10b6616dc17e8de1256206fc6b583ab1b560b4c14383331b7e0e8c02f8dcf053a366a199c0a70e2a360c6ee857b1bb506fe0048d1b007e0cca0a9c0091a3600fc6f1876b014e0bf46f08153037e35ac199c159033207340d181a500f201dc03280f101ee40749c541bf9a6a029c0df83ab1b5617a41588d8504424d5c16982870e2a08dc6ee8f9305b64fcc3cb8f9085fb524c95a90a10e2607346d591e91b7d0abe17a8fa883ff118499941e1a6921f120cec15927c9064e02691d2830b16cc2da950e82a7))) (q (q (ReplayFast.packedGroup 6 0x44606b805d01d633f40008009014634142db85b123ae33d42dd803d01a616cc20e8509022233dc2e689a501a1044602880d081d7120408240d1a13617a2054c4830209017602e810d0012022e36f849d03590176026803d0116406c004849d014616dc2d891d700aa034c36f805d090a0344143886101d6041409b80fd000218c436e85b31a5a34c46998d3723924d740e883b32496137c2a080a90f9d04162d985b523d503ae004808b01a61214068828700ba013401e901b01fa127405185b70b62475c02b80591a82368c6ae8d9302a6349c0bf80eb023a1e743c293b281d7349c2db85b123ae4742054c001007616c42d981d10b761dbc0b58ca48147107c494405d8012022c026803d203616dc2d891d701fa4d7402e408787660f8202ec009093a015c02c80d31b1e36840e8848501a20a1c3e981308013038c07291cb091a36b4045935d1b65000e35684ce8003002496c80090b6216d49cc80930002000c62380868007002408285b10b6a4d1c00080a90436028c0498009020a430c00180eb1b3e15ec02e40eb8146000405482210126084c112811100b20c8407541118c6616c431085b7083635fa075c5b30b6e0844143849d188e34446688d3119ea02f47cf938c80bb017402c82130b6216dc6898cd311da062c98f81f505ea096c07540a98146000402e80590426024c00481052186000c2d885b72626349c054931f03ea0bd412d818d12ce339c075d20f0f7502a602c8003001223b41578d93050e08741908db71a8212749c68d050f561ee43cc8d5d017a069c67340a38002024c00481052186000c2d885b5268e4d040ad929711da4834190808701464c4c67381110335028e9a088ed0642016411082a319a2204c6988d490af606044db40879c1608846c640018126002408290c322f2000c2d885b5000237d4043934702b6338c9068d57274a054469d408780021f7c6f480870006002408290c31bea039470585b10b6a4dfc691803724461ef41ec84650146338a043c0090b624a5c049833112ce12940008ce30006002408290c31bea03948bc845d01d6111497f80871aae4e9462d8d3b0f1a1e040a8937e810f002408290c322f200044b38ce301260cc4252845d01d611140018df501ca16c42db807d00fe48349bf93350efa062c3c580a904b607d41348d8c8003002408290c30006316400180010126002408290c322f21f7c22e8c57029a16c42da81c7006e1df43c583d90012041486180030af60534222846519c2062c04393bb035e33fa0e3c003000215ec0498009020a430c8bc87df08ba053419885b10b6a4cd49a3815b07b223942528ce1088a01863be878b18b5000600485b10b6a1e9400481052186000c62c81050012430c8bc809318ae1f7c000845d0006053419884a3191212940e3877d00c21e2c3f88c5b094e347c9a88d52894f430c3ff934102b64bfc472920d00f201fc25384791a9233c434786931a9a0b6c24e82d904b6352c14385e68fff34846868479035e33b20e3c45d0006053419884a500c21fc43ff8815038d32269ad80088947041400490c322f2024c62b87df00021174001814d0b6216d401b80610f021fc43ff88150f7a028c9a381c78006053400490c30b66338466f84a708f21a3c3498cc719d233542c480ed046e0b6c24e82d90a3a096c0538cd3050e0f7c2f385ed1f4e32d2051c0030316071a000c45d0006053419880092186010c2d885b525fe0f64035807d08ca4d34252877d00c21e2c3f884a31bce338462d88e51aaa062c05193bb000233fc27c923b1a71316e0c09366894b00dc01c8035094a332222ec45d06424c5247bc17f11ed31660698123269a022c9c84c57801216c494b8003001204148618dfd01ca4c4c0a691791bde012c4b38ce7006a04443df496780124d6c08248f78202490a088c0030012062c0c08d2702223572472cd21241a35523efc7df0011021e001818b0012041486180dd23c6315c04380350b6216d4911878d0f4a028a082c00926420412471c5b10b6617bc30240ef8c5218cc2d985b7045a08447e0831d01f603ba409d34111da362427c83211a611296668934119ad041600485b10b6a188408286312b790a8e11382211b864d046c5410580060024151810501ca37e2082c105094a38423d1ca4b14a60f7c51c44a591c616c400486dd094a4a5c001937f054604148bc930b1c0e34946f58037009623946ac810d0a22204c3d148e58b62002425292971bd6012c69280371c0e0a8c6fc88e300064dfc98588e52492488c9ea821b1b8e0c846d047a38b6216cc53087a314bd239669e8813136d238e252877f00051f766ac817f1a491e8e2f287a28eff063469244a5894a1dfc09647c7830635623bfc1052955054e0278152894b1f74004448d81c6037466a445d809601246ce42fd82963712157c213207223b2091c0e50245066e6ae8dfd1a82515c0c9ce0b08ba37ba049c6d10e3d000e04981a3000503de24e93868007002400180f70126340c2d084a4820b4bb40044093800600242d885b519e64e6404940a58b6216cc9364093a64235dc0cd8d61044200e402680431ade102c04992d91ae212346b282fd01ce02943e393f31a5e041480d808b19060c846b182af23b102960c98d470f1a35cc2d885b5268e0f646678445010e0292246c5b51ade) (ReplayFast.packedGroup 6 0x361c4dc448d8336221443e882f1efa41bc246849d0cd654ac9fc88eb06fa092483e449d803e50246c3819b13261c043a6837d07020abc4aa448d833623cc4c88d1d2a5626c204fc09f1316200448f83611f1a24fa04fc09f017623a204fc48d1002247c0cd809f130e361c90e89890bc219ac32587f710d23c2a04fc48d1002247c0ef849d12c2066c01e804120de2244426864b0bc622d44c4809f0ec638fa24ec0bb11d212744bf8257127e20041ae891e893b123424189811002247c37785ad0de61cb40cd87270036007c27b870109b213a424e89892a562244447882f10e20b7437185b3014e261c94588e8893b404c241819b0e8e00f402194bb0aed123606f89848907198401e8043086a151c238441b9002246a207c0bb11e90f961bb8365122d0f362149100855f094cacf42a392f234744734203a43a26d20b5c16b08e108062d68e1883c7423485941c783824234abb41ad86b655720cdc19b00de01b403981ad116a0e648b585750ace15bc327875912e2133c4c181cd1312153c24c81c11dd906b60e3806f00da15bc2b381cd007e00f40398573073245ac29487590a9e06b41cf8e4683a3190443f41c78ade159c037806d00e6230c2b9839922d615d429488bb0c9e1d6445784cf0a2a23342a7915a835b00fc02181ac83673a2ca528ebe835b3b9ca318e8a833720040cd8fbd017623f20cdc19b11ad06a637a912e834f199413f419b900226f41bc8934832b0f1c04f8e4082e73b3c77a416b8862133a0a9c3df1fcd048e04280d5014202f2088c7630e8503de24b8f5c81d71bdc17187e481c30f1c5af40df8df2530a068c765232502ee124866310a502a6028804f0dc20cba045c40f2ab5017e0b882f32339015e137911e80ab3f7cac440178dee27dc379801386da2882004c017000e004c697800901a600041e186310c42015c69c80db19de4ce48d48469039a056402a4057802e001c0098d2f0012015c23091b300b7029c2aa4057802634f200bc007002634bc0048001078618c4310816b1a72036c677933908d216846a140138026005c07b80d30352004a029c59f2465005e009800900ae014c069801680af00041e186310c4211a499c8df901b6340a029c5e900a5015603386df007a1b7405380ad0a9e05cc80d405380a6004c004803d032a0152029c0130012034c00083c30c621884368815900a6493401480b308d207349b1859b0e39014e0098053249901569b88cf901b636b2029c0130012034c00083c30c62188401480b308d2005e2c592328027002400386dd0dbe16c42db805f1a8e040c02b800700be351c081805b000e351c004803d01a616c42db801319e603640448d6523ae028c6b08055002e014c0c2841101a2017202ac5b7002616cc14e81ba802f00040038d6d076635dc02a80590076358c85181d1002e1dbc3f787cf23c202ec100405f800e0024045805f1add022e00380db01ce33cc0458d6480bf4f8c6b9405b800e0024014935d1ae5015e6b780db01ce33cc6b280132352475c08b825b00b6001c6b0849d1ac6015c17a91d9248e1f0a02dd2e90bd1004e01e85b70b6a017a004c0090026037c06a8cf9000e068c6b240138bd203ac00480d5000e034c009849d246633ca009c5e90152028c070805d030a002406a800700ae016c02c80d3000204440918d711ac6428c6b683b309f20f943d787fd0026080a091c123270e341a091c2370c5218cc359936905b1044600480d5000e1b7c697811119dd017636e805d0a2104460d0832e81c3002407081111c0203840038d6f01be55d46d6411181d6034c852841d01d6002406f80d5000e034c6798d65090a133c3598d7881d7002400380eb022216942cc8d72822303840038d6f0b4e3802075c00901c2001c36e80eb0a22157408287b11add03ae004800701d602a40918153022234bc0b5c59f1a79054e6b8859f1c0d048e00083c30c621884238859f0b3a35e2088c57901be0354003805700b600042d885b301ee33cc6b28d6d014612741d984f921460f946228c970ff20f1c413851881ef16a42cf8e128153002406f80d501c2001c05440eb8012037c06a80e1000e0614054cd6f19fe03dc6d6405d88224c42004c007199e00240d18cc68013001c66780d301b603646708cd50b2a073405186d102be058438f400780b6000406e80d70012001c9a68cc7014612746738cd30152337c1d985cd00ba332c0d78ccd020603ac08883e50faa4c62088c0a919be13dc27c8ce30b1a107492f40eb800e037402e8ccb00b64d3406b8cc70012127466980a319ce02a466f85cd01d600041d9804d01a6332408884f919c610740684111a62e21aa02ec0dd000e00249a680a319ce035c663849d19a602a466f85cd01d6013491d805c81d700042d885b3008203ac4d1405d800e037400480d7198e1274669934d0146339c0548cdf0b9a18cc36f85b3199a0d4426f834300b903ae2dd8cd080bb06cc66c400781ca001c091805d03660e7c6e8405d800e0024091849d0dbe06e419740078b6e00242d891d701ae00042d986d1014601746828cf50b7603ac088800700a20a744088d0119fa06f40008cef079a33b495c81ba800f035c02e811101d633f40008009014634142db85b123ae33d42dd805b00b21b4467b85cd012617b438c88570d66001c6c1825b03c5)) (q (ReplayFast.packedGroup 6 0x2fc00883e0891b00d406a87728607057420c85290e1e1c5c9d38303243e13849dc44838276144220dc5cf0c3a11ea200c32d22d20ca21f6c01901321ac47b6430f883a100216ac15d24490aee336882f101a125c886428d884e19b423d428b851a0a2c78b42899cc6397c1448e66853b006436d909120b9080e10794052b49066e2d0854c832b00ac017817c82671bdc18740df81be3b941d08ee081bf0eb47a340cd880a0f2205dc665049e02b413f409f828604ca04dc255019a026a039c49b092e2f82038c4f50d8613ba037c7692a8d01b600c8081213608e438d4063803203ec04c909b0e35010e32985fb27dd0106194829d065500f600c804f2199006e30f874e8033200400c801b06da222404f806d00e200f40cd403f8c7211b200cc019126a15d401e892d013e23fc00d89310c82247401f8925093253144338775290e247a01fc0190ace24d201ec01b007a24c400c89350ebe018c32c84a6807b006c00c836d137a193c1aa838b12ad006e04f806d00e2006c17b82d88037027c01f82f71222006c01e80411c8a09a4780403f807a010413d803f05ee23d201fc03d008209ec04f88dd003600fc15f8e970406391200dc7590036006446b836f11f9006e00c8da7003201b400d809f008201c43b182d9204a0d544ad401b8032263400c80df135a01cc4ce848307da200400d89a100de01b401f804311ae0734a1d80ba80e70064039896f01ef1984947407389ae006406f89ad0de642541e384d70dda20dc41a884d10323fcc88784ec803f16147d98719106e1784aca401b85ee106c3b290130de6037c00c806d003e01c403980f7131a25844c485590ac6006c4b884cb130e0fc430284970bc6464c7b083df12fd03de20d90130032027c036807101ee24544b789bb11ae116447e82d50576065222cc7650ef503de20d876520261bcc06f809f00e201cc2ac85630036181438c851308b203dc481903d121511664af903d12e903de03880df00e61bcc3b285590036181403690130ac6132c20d80430cf211644b28999132e0f1c07b401b8ac6006c00f80730d06423c2af84e907de3ed419185de88b3135c20d876520261bcc06f807100e6181438c91930a2640f44b58963104625a220dc0df003201bc036807100e6159c84f4195807a010c0ca43ed803225bc1e3898c8033200404f806d00e2006416c944f094a56da1f2c36911390a8e31f83830cee40b4805874a8407064444b40198032080c17b897a84070da400c82f711f219644298203049a255a101c2f700320d544bd419b85b2513a00cc09f04061a3c15183e507da006440088ff013e0ddc46e40199002106c1bb82030c8219ac20d82bb0546066c1f29539110a20bc34c8493007a010c00c8923086a11b4313949e8033247c1f2809f28ca0064490441b84061a3c15183e507da0db446f43e587ca200420d893311c1106e151819b040619ac3328641007a0104021827b08b20adc236849327ae54e21f2c80107c9066e37286e90dce066c4c243ed813e01b401e804100e2199412682d904fd0a8e1f6838310020a8c1b6891a85472004151888d0eea43fc48f837911690a8e1f682a3040619043358727200a1d2c36086c50e02106c4bf8991093a12344c7449da93e18bc126884b11d5123687f888508523f8441d81672b31106eadc82a287db200404f88ff00de01b4038807306f2226a151c09f091a0d6c1518383040624fc87f887d1efa221441786e90c82411480284df0e02250c15f84bf20c617841f6893a854724e41b0841a84070a8c24e820311d22004037806d00e201cc77e449d90020d6c32c8853049a0db448b440f8cf656c2151c989040756bc1018801054621f404f840f091b0d6c480440f9efa027c4d591748407027c01e80430d9e2004151887d20b23df4101890d11fe103c482867f2976240c1e383770002237432c8fc5108610947c1890a881f027c86b8019120d0a8e02186cf06da562449342039002080ca7895b90e022482101d5b929e21c041bc88ba83533f7ca9c41a7912220bcaa9409f9002027a0cdc041008619742e440bb83823a1204fc4a5013e237c2c6809f00e201b405d82db094a0a8c47c8519081e23ca05dc4a50546027c17b88f8813f0a8c0d48d1d013e02ec4dc409f833619ac04f88651efa1d249fc8701070202ec2d2409f8c7e066c3358249013e00f402080bb0406169c0d382b7133e09fc332896d1fe6211c82c8f7d1f6612744cd87010aae2652151c4a50352448c43e8f7d0b52179c124887d1efa22144178647013e066c246906f0bda26c490e90550bc20a8c4158fbf12d517b60cd906f0cd64fe41be838120fa56e426f45e783521294891887d1efa16a40cd806d00e20b6c47a906f27f223cc1c0851911c116a668e819b1b0e41bc47942a3813e1bb44cc93450545169e33586968b4b265412b89568b1b0d54470440f833601c4036906f112221541c391bb0dfe12940d480bb081e0b6c80f81fd035e0aaa088c655022112961b484a48a33094c1c39252894b01bc036807100e60dbc44e41a9894a249c06f81a91262129e1b888de894b0da425288ef06da02ec4d444a581be06a41b688f8894719ac78541a98082010c0d444518dda1142101c5e10bc6080a0d3c03d00821a5434b849b056e069c4b6449d833641bc3a489b50cd6) (q (ReplayFast.packedGroup 6 0x16361758833163616341c1825715462be447891bb29e622340b3892d160523c64198b1b11e2095c57c90d707062b8c551825111ea2c522c6c58d29422c0c8dd816710662c6c12b8af9126b1c04892492da05e216a2c6c935163216345818aef13a620cc58d892d161a0704895893e925b1d944a1458d93a620cc58d8aef04ae24b417b8af915662c5c2c689390eca2c324aad16703e9254e8f78fcb069d253e17381f492731a3c41989391635250e2a28f5892732a8c16990ae906724e41cb883292671bdc19b871a906745ac551883322d62a8c1bf8ac50ade095c58189d312662be249fc25715f1163626b858d0e02444c40b493b86b2274a49cc759163224d61b989d290670a1c4198b1705a641820e3c499038d24ce4998359158924ce2b3857507222c34571864f038e126458b49318de61d6485b492d8dee0d645628d5f05ca14ac39682570dc6450c49481f5006200b42744929a2861bdc03d823306123f22493c76725450d3e171831485e70bcc0b8834e924b3a0c0c78e228d37190c24d869a924701f489a4921846a08ec189491f8ca240020d4c1a92a5524767be952a84030b7c1004251841e094248dc4810aed0ffe07a8271011e4ec2002c047000a0ffc873451d82861474863809e91130d4492786df05e6222248bc4291849183e309860f2a3d2456312862d08b6023c9be4791a6da111c3c8416f820605ba488c5b10dea1b8a482c6ff0e02095c5308389281a2412486cf49055d241ea7f82ae920b0dbc57d4903855e1d3482b88392315221e247910f20791cde32f93ee8c0f0b8c09945df82ba4de2128c6850bbe0fa40678393056a09541288881006604dca3542af91261d344499057110e19d4380889327f2461c39b874b0e8e26cc30382af18ba4874107813b07260cb43898f58855f221c449874b27f21d1c8c38737136619d433b8701055e245c482488791264fe48c387370cea19dc380891a8e6f224c82988870e6e224c3a58c6b1b0e2432443c8870ae21cdc44989030bee463cac649038ae21cdc44990bb0e99221e44991748e6f181c08840638de617dc6a2875b291a41ec38c841d02c6018a303c6071206224c17b874b27f21d1c4d990530e9a415c62a87012b22415463a460791264fe44438911123a414c3a690570d82181c33b8737122a241c636905519392476449918e922b2d845a1907f16a1244644990571126221c3038911230a1d32488c8930e96321c481c5790a56240c2a749078cee17dcac6907f1b0e5522481c2f71126221c488891527f21d2c3a389b320a61d3482b87010cee240c483891786aa245c48dcb410ae22d3a48bc20f1236415448b8b8c92372e8448bc39323dd24563a593f90e8e26cc829874d20ae31b4380867722de3272488d5870c0e496a482c90516712436aa49056920f241c485c2f71671241e17b890597ce415460149038cee15e4295854f1f1a0bdc12b8b4e906307ac81d45f98452520a104c2090bf220c2480c41f09a123fe218911b01da3f3c24848fd88660f0205ac0b5016e00a48bd4035806a00e401d80371d22387c2328e8e91f3182c296480b8c8a202a47ac671202d23ce3b28fac91df131416786bc91a319643b490bd11362342475c33705c607c41958151062523a6376926a889b00d401d84270c86125c22648e78392072c04048e590ee3fdc86b48e38bf63dc2470c54511bf1bcc3b2874091bb05d401948d789ae51e2405c035007254fa077c70307be19cc21584d9101611ea00cc01901dd233600c909c918700646d748bb8032345245ac01924c122be00c8bb691370064ada489780324eaa3edc0190fb5171600c85c4911300648aa48818032480a2e3c0190b8d12e600c84b890ff00648584871803242d2431c01927bd218600c909a86a700641a940998032026242bc019259114fe00c853e90a700646e9484b8032253a421c01921a520ae00c8e98904f00647a7482380323eba40ac0192191204e00c8952902300644314801803222023ffc0191f611ff600c8f748ff3006482347f1803240a23f7c019203500ce00c80328103006404047df8cee1eba3eace431e6a111c79542f180321b6c17982f1049a45523e9c6750e021d247bd8c268d071a2434182108f9f45acad347c38032107484247bd828204c2393c6f70e4d1eee39491188f73381400043498e020d223d8c649292d1836376934484bf183412f47af8e0230a23d2c6e91f451b0e33f86c28f3b310c0004303a5b20c0a3c6c6d905a90a3624b828c8f171ccc8964785883e238a365c6770d9517063769488897f19242e0443d820212fa043c3fb010d026e21e809a855f0e1c1574215842a4eca3b9c0d705f102f606a80bc8edf1bdc899474f8dee449a18ac6f706291c860ad815d0e411c9e171922a8dcb1bdc7d246c58cae48b2361c43129711a4639486908c7b5204a0e461d80a2346230cc64328e117b600c84210472254a2f3c3b92731173e13993e686ef0dec1bb8a0c87c30dcc1f045a9a2fa46bc98d91888b4b186c30c872909ae4464a8e458d8de246da2afc6f30e89146630f8625092113d671e8eed09df111c77344cb9de61c44872448f9f6618f47f94489891e122431d44bf830e4e3a189c6f70625129e844886e894b00647ed905a893b00645b94061806a01821f0c36d06e2270a008c7990ff6) (ReplayFast.packedGroup 6 0x5fc7624c299df23b620ecc57503b10bee17d8ed6832306440c6818f1c41064671981911cfd2be62f189d4807f189c01f43ad806213a20ecc58f0eb21c54388875503b22be464290a50d1e48dc16d94a307592c6e1729578959719a43368a42958b060c61449b986b20dcc1b78aca92f725ec76b499786a2264a4bdce4303163a524a7c6210c6211a21cac3951f911d4e1f089d906d2282a235d16705e6265a1cac94f06190bee0c78e4284df0a3c78741d988d62b14057872f0ec21c5485281d923820b5436f813304e657320ecc26f03b1045e36f86dd022d09be3b087590d1e26e20ecc46b158a1d843ac87070e2a1c443aa8753015e42943479237129a0e5417d94a30cca1cbc4bd937704de07647f74b17830e3afa0ecc1d909490bee36f8dbd05f525ee57c83ac872b06ac0d7897b0c660e549b782b51fdd25ee332872f1636044c8b3897a95f7218c7e44ac588d62b140ae920d0eaa1d8464290a502a25142562c68f0ec232147d587590e2a1c442358755190a48242ba91bf002a15bc347854b075a2b149bb830d0d1e01cc1aa8afa8c3b3f2418686df04f1142676b83a71dbd11ae347858f0eaa1d4c91b87150eb211ac31086df0c6618c496c8b7b03ca18747e4815d0f8611b464290a50aaa36f46b9446b8b1e1c543889237190a1d54397868f08d63eac7dd94a30a12532492a840088d71cbc16a858f0eb211ac57cc56f0a9d11ae2c78c850e0e1c543a987550e5e1a3c57c8665248a11ac58b82812276187420c843307ae07a42524af98b1e321485289b10e2a1d54562857512ad2b1654f8eec9537062c4ab404b808e012a235caf908d52a6654c8a9b1df6088478f463d9c96048c73543ad935e18f41d68f4a935f2b1477648fb9f0e39f40c08e248243048447d8e271ced244e4898ccf135e33240bf8ccc9853063c7184c259c7a062475f4c21977635ca145c28b0511105e97d841695472acc5514bb7815a02bc9e04ba18c4218cc1414b8d9c722e2e0c48eba864f08c49088317064d09de13782770c752dee310863305012dce9e080b296c3189489e4b418c3e546a4d8cb4113623a2a5afc1ad09bd2d060c7818d1c4926c60c88e3c827b26c409e4b1b8e5e044c2b7952892af1a3c4a189570932289258cc41307e92c5e332846e962b0bb42524b0d8ff21242549c2c1057e2a4a13cc279276d2c0ea638698953f0ea41cf8f42875b3c7434983ac828f41c40a348f7828a23da4d0d39324222a7a025c04b134104f609e8e7102823a0257dc68f171612645bd43ad874a0eb47a24a9995362a6257cc41d02d52bbe25a8c830b192b8e000827b19aa36dc1348d7e8fdf15d40744117822e1fba562ced70d263bd2559c3a907563c6a551ced5074e3b724d6c0e3135912362468e8681b303644d649b1828a26c206cc0e701b12a6e112821d0446085c78249bb953626ea54cc21715312a7e2db86e2842f084c95382169537100c2058f2c9533087c1138efe84c7098c2c6448d9cfe1a4c74640c1891a308406049df808e277a288c1ab0a21277e0228e5293a717341f1414787ea0f0209ec147028a04f475240ed9b7636e4371404d809a03b24dec051010126ee79b84071e5126e62ba876a936b08c411b830c9363052c09f8e72935b395c4ef8e6093570b0415f8a9e82d705ac26849a985820afc54c49a58d0e52324d1c3ab2371267e0a2899e81b3036472c49a1808a3952050c0a12695267e0a4813d1d4d1fd609f814d1ce9197e32b957a8793197c048c6f51f4100360a2809111ee1e8400687f507911b6e36d8328933b3854398872d0a9d0bee6a38d671a1e18cc7e4835105f6061c4fb8993014e06b23cdc6210c6211b223cc47927521e6c043499b9c76062475e4219843a3c0a10bc2191336089410b8f1493370864786821b1e3d086610c822704463c424ccc157112d265e8a280328897135c4864121831e048204ec09d08952656018914e9327473c4fb8357138523ee0c381891c391e4609f813d1cfd005664290a4801f23ec275800f002a1e424c8d4490dc525862b38960931f3d9c72884471ebd25863ac86f30ade25824c6ce6508f23cca42ec72b048a19bc42e94c493171264336864120820e74824498989b243dcabb45c58dea17124c3c2c115351e2e461878a930b2b4428a8ad29307190c41788050892559434a49818de2466a3edc75f0fb525fe37b85b3242525ee3f89008893b057c07c849c853b1b7c14e49798d0e4572364c729093610a434c8867205e1b247c248cd809a23320eac1d503e5132608184090a39105e318862909210f8e23c93a90f360f8a08fc0f5082e1322001c41f000503fe27c80ff023d17260b0852883af16c42e494a9005a075c8fb49758a2a3e2ca9549718d1656024b7c1bb019e15da076c0ed010125b60278051065925ae41e857e92d31784940496780a208bc04049659f164fe24b1c6f312c31d044afd0b70a99256e37686f1177d24964928e3703223a0a492c18d1249255e24d84951489250e53c8a2d092e28fa49fc6ed0b7d09a613485bb0b1901ce0399183182d01ce0398bd109322f2249dcec51d921a4c76649378bea4bca495c92b218a24da49cd307261e05f22f8c5bb080e17c2496c4290ce2440247ac6f705ca4f2a2c6c93b158a0e242c648f189364712419c1c1225516362c6893b1589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196412d808b0e6214ac009834b0da606c40db83050c7218b421a84410f1e0ffc77b8ecb1d66309472881c50f110c163698493069606c41be86590ffe558c33386a5238e0eac79f40138cb2022c39880130c7218b421a8441087e14f43c794192ac6139420481b711021b8c48887090e0a0962009c65901161cc4a05956309ca10240d887ff0d3a0c14a558b17035a004c4fb4409a88a102477144e587020e0c59d837302f5088611085f088130e7c7aa8f250af61acc7a843cb849600ca1a5cef7073e3d62182c6a10d460c14316869d27c21504273921f294d0c1632c87310ffe4fa429e921b0e0a17ec18286e284b35244a558d0882e705cc1ce839b1da105ce76d83a71da5022e617808b0ed63bdc61a902b29ca0eaca0894de8117022ca7a902b185d022e617873304b215dc61a84e51de2022c359847f1dae1aa416b834b2889022e178867f08ea1ccc776840901161aaca1786af1c7a0b5c0d781b1012e05c472d91671dc61fe4019934b073612441d883e90f2e3b7c7e787f3046e45340b98ee709de0f2a045ceed081219fc23a8ed70a1251140738713036e06e40d88ef50d723aa44ef8e5b1d7e089431386530a32050c8f6835101161e5c172830b02e61e041f089a689cb15dc23a83ab073e1394359891b090a3c947318f3b1e6206dc0d88ead253a3b0a272c4e50af60e247aa44e587123d42178c733049a19641788889036244a212cc259185d121e8188f8884b3195c39985770cfe4f74a23904304b21b0c93b84870bee1392617ccd919b654345108c11185e301438084d9222620f460e851517ed336ea868cd9068b337466d956309b21c041ac944d035a0e0461a82af121a1dac41c834527fa2164541861322961bb452b4cdb86b2299266cd50d19370d6c1b8836d186a1dac64d8bfb18262b045b6870127fa302c373864722a60e7c1cd83371dbd326e1ad8c350ed6558c1b6837119b22dac55f93fd17fe448c43e8f7d120641bc1c18c9b1b0e2cc266cc36d06e63e2437389f70e1e4ff450d4c359dee3da41cf857b1eb23d9c48d85771ec606c40db81b908ea3acc27c8c3498df0d6c1ac8a7a98a753bca738c188d531a84354486b90d611cca2a422398a61254637421984460862354c6a90c750ab612492bd0d020ab266bccd719b20d841b28ab099b32ed41ae8b1099af54ec60c4cd58842107435c43fb8002101c1fd8dee99a7081c1964141800200ec0048d3d008e050408190e899a31dac7094ccd8eb240fa665d07f09bd031e34080c722c133266f9871109cb195c2724cc7867a0202652cf7d1f353226889883c990f0e041c18b3898cf0e0c1bf8a2298b7319c2374c359cde3acc76591fb1ded2a6662d8a99093230d2633c43328b50a6614c82a50c75316e24d8a9887c70ff41f1486b8c4618d4236401190d600443d54c4582064c6245ac88106511a4e3498df885e31b7c17841a1834222d2031c65500c52456320956a8feb05143fa48e38c6a24522ffc4332a29168e3b488e2861f168c18741ef8bfe07ba252c96d094919ce321949c883719bca25401f8b12007a06ec6730835018606e80609533319c24b8c4c830306046724967a5de0b52156c96705590e8e06f83a31e4d085e10b8a9882df02240b74845908a16fa54ec2bf05822a72162c2c7058a0202621c72d014e0b5258bcb171d16060c73e4b17831a2c5a39bc1831ab513be2778e3c83173bb474e818b1c9507be0f787369853498c34c4af98c7e19142c64a9b95f216324f7cef71ca2060476549d3820e05f24d6cc431db124ee36a832a91f7036c0738e648fdf19043218a348b333214a51417f8b32131a087c17f2636043a182c305046a48420ecc863062905fe2b3868f03b232140bf42898932127c8bb41d98512043c0ec81b10e2e06ac847916b246e1002144c1d9021e45ac2b787ef011a076464282890ef61f12144c68f246e3fbc14447ef8fde043c0ec81b10eae45ac2b7868f08e610642948163233e41ec14447ef821e1fbc0ec81b10eae187c8b5856f0d1e48dc7f7893a8fdf076408781b10eae18b430f85750ade1fbc3479237190a24ec62d854b11f524ee2a68743051123ee77b8e511ece2a6c75047ef8332043e2b3810e8e1f51344e283711441043e3478c85021e05fe2ba94a282af10c49f6410f83b231144d68015246e1a3c8b58c8505b2315c3f7856f0e5e0b540ab871702c61c3c294889707a20fe4882817f072e043a144c54f190d043e614893b0376043c190920b09d20ec414482bf074a27b47ad89ee85133ccc7a08f131cca274c79c417f985224ec144817f11f5055e0ec916b188a26b400a87ef0ade0e5c3ab81bb02ae14a420c90fd0a9e50b24d6cc45072e076491b908f0eae11cc20c89ad0a510e8e76c83a31e4126b60ab8163191103664d680d8992f264c0d68aa7a39e0dbc5534c458ace3112635c6f30e8131162b781d922d615d43478c8518d648dc64b872f05b2315c16a8c44992f164400a49a393463b641d48f20984b2b14612406d81e601b2644d16b08011e260818788990f3d9c79f86931ed531ae20e84d098b70b6c16c868922b9316615f93d298af1a3c2d985b12a262282622c54d0d1e131c14589571ecd23ee74b86931d4506ce47d81b285173a8477b817f1d950a2649d8c2902fe3a7a137c28b051209bc7924c439d2e) (ReplayFast.packedGroup 6 0xb6c7238ffd12f653544dc44018ca61a420fbc18b02ee15dc98d8c85035606c400a81f7278a26c20fbd31b246e1a4439686f3014e198c3a1871528aa1a2c200418b82ee15dc91b8c85129a4e742a686610862062c0b8878b11760b640fb93c5253610c40d886e10a0611b420e8de50a5107de379931b22fe410c38a871103ee2d020c5c18b156b0d641b78ac2831715dc2a68431273a1984379872d246e3214053954105b2044ca2a817d0c5e023414041778362005429c856d02f205dc0c5811129f5062e0c5865f86b2306a0c5c5992636321455a818b0cbe194c3e2418ba412391c0c5838100e52ad698d86918ed61a42060c1ab03620302361cf8f0d851506a328540955705740f04a1d94ba29f43808a3f21ae223c8458fe707ba28722a0c2f714f508860a28220830302ac2a68541016e313c0c08c8295530dcc65c4a9982f254b453441f78e5a02349e2846502fa4394812876f03ee0eb44d04a1d881e0f7c53b49dfa97a0482064c0f304e60322060d26529b5011602280c093a7383c040462d8c4a18b435a47818f0231c24dfca7919720d9c60b498987be26224dcc38316b510063428400934f1cc4312862d086a3c624b6c7f5133e3a223cdc00107861e6a45ac96d065222d437088fc932b08cc0f9493b80fa01d42674923a82e360c11c871e83af26540eb491f8bee2e1a480c93b0e39222663f835b17e1215e07d86b11201206e5cd851517451ffe1d5839f1e4d1ff6359876a8fe71cc429b856d281603a2050c98509362bc428a8afc810b02140504789811a274a3c0c11b173d1d3ea9b87488e1f1c3c1bd836715851c3e588836318311c260f3860688ab03d422a93328e0b1c147364455a23e1152382ce6b0af6396a35fc4d908561afa361c3851fd90d9650f8a8d06ca275a355c3c903ed1a4677b818d1d41197e33094be86ef2a441bb89da86c344e45048a8d06c2287a0d3c1a727f112fe07a920884472a641114345973a14545d242018dee484a045c6e90dce1bac5cb40138116004c36886df0c421d1431982012a19022e00986df0c66022c100c8bb06a1022e00986d10c421d14668808b00020f0c100865f0aed080600986d10c421d140458c9b0b6602ac85d8d73068a0e7c6088bd72a022fda045c01310ae40da009c01301160804355865305ee157c33086c32556328c65d8c811962313458983c7137e23d40b39437097e20dc402825f0d211b0e35582f70abe198431386532556150436188f50dca00c401684e90e9d1b0e382866b209e059c3614705993e312c6578c7d232e3032361c7050d860dbc52e4705974e0dd453446c389b2405c446902f0a6610a41b48b828d57194c2af82f70cc21aac60d835716251aae2a0835718122ff45e88c1709ea2fc22a0cb0f16022bdc5768ad709eb19ac380902689cf19ac266853284030c1410042fb85821f52100c08b00264aac329855f05ee189433086ab0a82139c7bf8201162e02d40938ac512463db427a82fb15ae0b0462546ab8d56004c955808b0ca6157c330820126e626c40a884ee8d57004c04586530abe198431282010d56150458b84e702551aae992937313610806a658a188117004c04582010abd1466a0789fc8403189c7f4408b80264aac28c82010116304c6038c2317f2145481e86ab17b1022e10092ab0d86022c37b84630e8a0bdc330870517fe2fb4601872317991c1638087050a2a3bc41cf95010e1d1c165fa89171795022e10086530abe0bdc330808a8d871b0c37b84630e8a0bdc33087088d872db432983691581080695582010d861c1437b84630e8a19843c0835715fd1e063c0851506ae163481e8ada8f030d5c5794705840247ca369c35517391b0e1aa8357175a118c585420184021aae330855e8d431aac826420187024aac32982010d420abc41c86c30da63ecc1ab8ae88da70d5c56946c387020abc412881d10720bd41ac90b306ae1c042c6898515a241ac37686ab822a46d2350c3810d861b4c380874d111e206435090ed06ae2baa350c35715a908061c092ab0d420abc41c82010e0a3ecc574835d172108061c082af10721c0426c90b30e9a223c355820106ae2aa2350c6d305ee0d541ab86a08e1f2ae41b78a0e81171c3c0458abe8e1f1c243878429220219ac33886750cee137c5f3825116711c3e55c836916c91c266078bfb179e2b04335952b0936402c48f470586aa2dfa369c35715e91b0e1ab858c84031cac10046ab970a0d742c646a98cd654b228cd2ab0a321aa460386a317f2308c5ec881b0ada2faa354c5190ca655ca28cc5190d471bcca0a45198ca614643518abf06de2852351c2f70ada131c03986a30d4b14547b246a3957a2fd45e58bdb143a54aa28cc519282a1bdc1ac89928a334aac17b835906ae27341ab835507021c043a6888f21161a84939851920991a8655a8aab0be22aa2329c6f32aa117c624d89748a7b4f0c4804519825e13be17183372a4e4592045c36906ae2daa009c08b060a004ca86434b953232ea009c08b060a1304009876b0da6022c398856d098e10d43328ef706960eac79f82992441004e0458305002613bca768c1889df31bc009c08b060a004a272c33f198d004e00984c193721c3a25dc33f067a10fa220c89b0e3110fe26084bb010110260d883ff83564992009c08b00260c160bc87fc8027)) (q (ReplayFast.packedGroup 6 0x59c354836916010ab681581f6822b07dc08a829b871231a494d821781520d4a08ac015022a085c64a8379173d085ea7281f7049a085c65c8c7d28ca527c64f421783ee19aca2c85990c2a085a145d52d1601085e6508379174d07dea7d82f706b253ec60d8bf117fa135438089491296305c33581f718121d248138891111e2254880952d0fb220bc84587790c36182c212842b17c20dbc0c18ac32a822cd45ae82bf298a3e5414893d3075e102c10d80db212e50a20fbc35929f60dac1b78b6f158607ce05384630a6a54120d9c7632a9906be32182ba83030cdc393414782a2462209ec3df01b9031e1c982c9018e0ab208ac76b22f9030626a86cc816f1bd493f404b890a06ea00ac513002a043c2ba856f00961d6493d8a791926318c64f81f70722423c65987031311012e00a8ac7002a043c5548a78802b02dc17b8014806b31a494d4015806a297452784d5246e321405b8a7d0e02030400a851314f219ac3a4888f211613f4097804b13a20b6ca668a190a0604541c4904f2356189c38a8742822b29e4160879114fa19ac52e87010e92224441786450d32124c785840b0bc204f42bb8a6908ea409c3c9848d06d2045209ec56d0a8e250a025c513006a297452784d514fa1c0453c866b016e1d24447908b09fa48dc64280c1002a310c025813d08c60d54501413d94fa0e04053825b14ba1c0453c866b0e92224441787d9149e1cb446288c1027a15dc534854d08ea4954813910113d60b6430d860b057e3e547f194c527a61e44205821b01b650a209eca790cd61d24448882f100a15b42a38a3f145a250c2138643298a1d44091844e816f00d42898a7b149e02dc52e8a7d28ca28742b68a68816f29ec52786e914fa29740d48a78809750d450c4035806a05dc02580c1002a02dc91b8c85287e4fec8df84ad0516550c2bb40b7806a197a025c035197a0dec5898cbd00960d9c60d404ba87e536a01ac03505ee012c01a80c1002a02dc0a38c25009602dc09e4147802a153c2aa85370cae04f40909237190a177c9d6846c827b321482887c4816f012c0609434809700d417b870f006a012c2bb854f0182005432c80b7096214a40ae8b1681b31f746b940b78cb21c5406c80b71992511c218827308020c3205bcc85162e0bc4612404b806a0bdc00a80c1009602da06cd1c1162d02de81b873105aa2c5a025d237190a253401a80c1002a14dc2aa80b7009604f406c86570e2e139425d93f10d6904f666b804b816e155429a8c85129a15b401a80c1002a314c09e804b08ca051a025c7310095051e32b8461015a1d6c58c88fd15f6076438b82730d7904f60ae889b1265045e34082c9282502de2aa8537246e321401a80c1002a1c5405b8cd701b303642ef84650241036632b86cf072a05749d681e108d902de01a85350e62030400a8c53016e4b6410040b78aaa195c29a8537246e321439880b708da4eb402540b78e2a155491b8c85129a1cc405b815112cd02de05687150a6a02dc4cc88fd15f502de05684650e0e14d429b856d0e62045c37187f303760c8c4408dcd028d012e4898200806b0a6c0d780c1002a06cc2819237190a15dc14582db1ffa53f45b189ad002a03040d98c85246e15dc14580b70cc2111416d8ffd0a061bcc39984750e2a1c44090924f0ede118423291a9223e07cc06c82170302406401a848b036e012c09e94fd154626eca14428b8a061bcca1f877b014e1f8c26687110242493c8dd904308ca4e4c16c93e08367153c64281b30ed60a2c55589ee836750fc3b591c1051506be1a4801501820a6c0d78ab4830311843e28417011d02de91b8c8505b61cb42a680b7036627bc2ef815d024e1c5416a84cb005a07d40c041af98862c5c621872d0aee06bc21886f3129a42dc090871508ca02b41b594dd1f92187457d86e109160f021a4c29b0aee48dc64280c1002a153c1a4876b08620a2c4f785df02ba4eb40f080ad16e5100691b8c850bbe4eb4234429b8802150414d854101821666a1a94f48a8310042b680c1002a1fb43b58599137e144c2a08c528b3340dc7ce878d051515062cc888d0eea223c84587310a6a1a4464a8c650a820f7c4bf8cb48d2354e437488888b331d3c3808c9506ce2ff22a0cc9510a231fa200d237190a030400a84010692133405b81210a0705748e081270216470a266d43f095b4704379877b0e22048492791bb01663fbc015902507a64e4a200c56d0b321cc491b8c85018200541a481f7080202dc16d81210bbe05748e081270a5200b4174842121ca07d4099871518ae4e9a200c6f30b32029c8bf82d50e2a0d641b5807316de277c55143498ed615544f7828b05e302cc0ae9348835f07dc33581ae83ef0d6460b41af86b22ff42668bfd17a242cc604418b8cd64662060c0c114fa29740d7818b143205e45348541149d062e0d780c114fa29740d581b102ce062c1ad838114f60d24088853914d1062e16f818a835f030453e8a5d02ce29e43358a99018228640d581b106aa062e9328a0282ef0dbc58940c1802a253464281770aee062c98d80c105e24f1417b939d136103060bb8577031619fc0d7819501821d8c08880630a9a300421884ad2ab1062e98d9237190a06c400a818b19760d6460d940d16264f1416d82c10321062e0bb8577263648dc64281b1002a062c0fb8401278a) (ReplayFast.packedGroup 6 0x2dda1a2c345082e0dd406344ad80ca20b21a2c2f7038212ec1b584e7175a12b45ce834520be329a0f1c49b03c512ee256836b09760dbc8158aac8977139c1b5870109762ea426c9113107a307428a8b988977139c1b584ad0a0212ec82f86a889770704594838309751406273836b0a0212b2281c661023514061c6952b112220bc335940d2376059c3548aaf05821914aaa869917021264330811b171113361608645099913f624d84cc89cf0a6c25644cb8932160441f883d205e3292256c4ad06d60d645b544ad86d612b426584e6895b0dac25684e786b22de20a9c70302a512b60e086a309591336581858089970704380835916da2da426c8515222625aa25dd12b172512b62568515225615fc1c0883d123a2dd2256cb9916fa23c4a95448d891a30cc24d8c5c891b12648d6448b893225d2031c7630cf6018a242c6f50bfa0f4223bc63f108907a612581e922a1106e26c84e6882f00543b28128880350ac0c1818f1c510dd67f48627251d0d4e15c8afc825300542b2812885e314944304129802a159c0638f8d0251075e33590212a5904a61b98129018e075c178943f06e90bc6aa482f118be11dc5a842f1aa9256ccaa482f1082d075e1b981d706a50dd61b78b2486a70dac5e341d786e6075c1b58ba2855b20e444994f083af04a41b99549018e56cc1568b4283171bd40eb412986a6031c00a837306ea156c6488c61025232b438090d71122223c42a908b23760bac1c691f5031632a40d594ad1fe104a62ad8733071231a41758cad16b20e0c5d58de502523a6c63d4379897a195c23742c985921a04aa54353818e00541a9840106e64b2c399943f082e30542428b510836421c1bc90ba890b19d423bc38320ae106e446902f1b2e31da20bc36f15cd10061a980c7002a0dcc1bad43f0ab62c221a9c0c7002a0d4c1ba92cb06d62e8c5c784d921ae10ac446902f20be14ca1bac3e12056031a1a9c3730ab60dac5d540c7818e0d262b28014861b19ac1a94165832a438a063c0150ace0d641868375018e0bdc61640c786ea0d6418680150eca1bcc8098417018e300c5ee894517da2f3432a8d971072224c0b2888709be2ffc37f85c529e21a0459840c7a02610043b290db09b21c045ed8be717920d2484a883510722064449898129e22d9c0638b2c882f238417b8c0e86eb0d64186837500291006215842917910dd6809837517d62f646038bf9092e156c6098d97106e201440686190f620a341e1841718450dd61ba8400882f0f7c4a390e486eb19ac80986f30eca105c215910117da2f346cb883706ea221c5ff4417882e156c5fd44178cd6404c3b290d71122201420b87430cc6156c5e790111581105e402854517de2f3c213849706ea1ec460544018cd6404c5ee8bc90ab60f345ef43c1a2fa499428994ce875b0e4ca3743958702400a1bccf7328120ef44bf4375892e260a186c0150aca0c321a9c70121dd02668cf809884a309141bf8c5884131a1420d41c9934a09420c5cf7303164632063c2e3072649944998de502a217ec30080c712a505963b482090bee1d6c43f8801067604d40e4872102c90d261e183c70d9e2f8a186c0150ace0c32191d17d05aa4622186c30d06e60d64602430daac600541b9870106b22fa45fb86750e9222348178d970ab6304208ac381105e1f6412282bf298a553c23b93d2803b07c400e4015822a15d415d8a5d022a0d4c00a929f147e0d24191830d14ed0c8e1c8832286a7045456382bb147e297408a801506a629dc1ba830d8eb21bcc2b7871914d21784186887686eb0aeca854353822a0e5c08a908f0eb20aec08a83498ade29a453c8a3f14f619043d28a4e8577045415d8349002a1d6437987190e3a08ec3ac83910eae18a42b791a505d64a6c0b881ab065e0eb43414349822a15d415d8115002a0d245fe875922fa0d545cf4349822a0aec1a4856f002a0d4c1ac84df17c210ac26c87590de61c6429685e124f90d4e604875922fa0d545d34349822a0e5c15d811506471d64847430da17255da15dd4fb022a0e4439782eb18d237947e8918929b507de332827908d9045615d82f703ee045453e8a5d0e02005453c866b061a50444f5832314d21d24178889113a220bca579156864746040fb430d822a07dc501902b06d227420fbc30d057607dc00a876322f90c3608a8a190576297453e8a7903ee0e0418694cd14d213643809005111a40bc448882f0fb21cb4053846310b655dc296854d147e186c305842924aa27ac15f94c51f2a4f4c205876c861b04540fb8a19057607cca6642bb822a29ec53e8a5d0e020aec5349111149d0bc630a943885770aec08a950a83ef04545018355143105de2a68110822b04540fb902b02ed0aee0bc8598851710ac7f59576822b045417b828a855b19dc82f952c85170a2c0fb943f29e90a2e15694d2831704bc280411583ee04548c0941103160ab4145836f15ed0a2e16b816706de0a2a08ac1f7022a40ac3c0838905d6379409690f315ee324c1608b4d05a60bc208ac1f7022a2ecc8158375161d046e218878a822b04540fb82ad02360dbc558411b857619ac380832309b20dd457686f10236452c16e83892376379416994fd061a2a82191cc791602046c160838905d646ec6f282d316aa0c3609682f187063a4a15dc66b02ce0aeca968ba68577))) (q (q (ReplayFast.packedGroup 6 0x264a041c00f00da00042d885b3149e4ac40a481868053003c036800107863264527400f8052003c36885930e3900a6041815b241a00a2041c00f00da161c04187690e2602367038e110f3a3492041c00f00020f0c2c3802900da18c431086d10e32020c25f8743014608ec19f847110960362014c00f0da20234014871d012616743c28235028100a6046800f2682056c31986df0052020c3b283510fd9020e249806d0b6218842d986d10e3225442f080a3047643ec6bd84bd10fe232c04188bd116222b438183df084e0372014d34102b618cc31080f5025a049c3f181e1067a00a425c878e8587232445c83c71159023600785790b0e197a007c6d1001e1c742c48d730752371a007c08d0e26003ca5592e8811b2004007c08d001e311c868876500020f0c318862108da01b436f83151742036600085b107c2146454183c71469003e2bc808d0e26003a046cc470586036404690d100020f0c31882fd01e616245b942fd8c66188413e85890ed90b0e06c90d10ed21d942bc8c470c661b7c1a8806d00020f0c2d885b3062a0d845af91e50bc612d40a4cda51c15036631485b10c4216cc38982c3021a05242e786bb01b243ea0a4c7130af21b7c18a8148858715e43898d79000232dc706414182a205020a7c14f05fa35c20eec001080610146fa400f80023834202806d000238347008d29001e33a20c3c001078635f20a4c06d000200ec1e185b11c1a32646bc8d951a5210140a489fd116e294400381dd0f0503fe00083c319322adc4e540d99dd20fe403680010786383464c8df11a5203fc6a1406d81b201b4199806d01b2206c36f85b10b6e0b0c38a9575068a04cc0c38b7b0f610b0e31080d9103601b430486290da21aec07e871b292642920c3c06d01b2206c913406d81b2061c210818700da036440d81bf26360b0a0c3c06d0ea2061c9f1877f1ae5108698d879485871f1c6b9406d868a01b4204879480db0d1406c806d0e2a1b7c2d885b7058501b61a289330a3a0364388881b00020f0c318862100da11b494785550fe63082036c0d902ba1c4421087170c521b7c2d886210b661b442da87e300da1aec09982352a2516d68e080d88a3b036438887170c521b7c2d886210b660d1449083132a260c4435d44679ac2333c1348d76824b08d409244538dbe16c42db80a70ec6568c95a8125826604920a0c009000216cc2da8e071ab2363c6e38d3d080a087c90c81030f56050490a84f7272a37aa161c13323ae5732117c46108a5036607e809301b207660a8822e81b303640cc80d91036076436e86df0dae1b440cf879283b3036440d86df0da253dc38e8fc908cd036606c86d10e3e03f619b834481b309bc0ec874f01b2043407e871325ba1e12137d17d068903f60ec874f01b21db408680011c0e10141e18631176e3edc07e826f09ee35cc69e930b0a3909be0ec874f01b21db400083c3011a18c45b98851176e4d0c0798db300f24ce4053825b021a18740048e07080a206c01d86290dbe1b5c2d985b70da2435498a885b0e3e38449f4821d0d260b0c143876b28461d54137485b81e601dc389936e90a318a4368871923aa524a0ecc81b03b21d440dfc1bf014e07fa0ecc81b0b6216dc2da81870a724e742a680a70f364f14046807700ca07d40ec8344829f053c0a68d66908715e4094483f8fc64ae210ec225043a311c6c9482d8ab6154a40dcc690fe920068be92e8830f4d4c6a381871a1d12fe31485b10b661b4438c85ab0e3a107c05184bf2a9643ea3cacbbb0f291fd62bc8561018d1fce368931b26a21c723f6cba1098109ce13992888fc7008c03381268e6f1cdc6ba47dd85ca510a3d8d2af03e91e4e25681a310851e4609d8576845f1b7c977822f06551e2e075854c8f033d4c2bd8f568edf05440dd476d80020f0c9b99421129d1d4699e8c508e9f4b446b945df8daa4a94185418d8bbe060c0c68e78887716cc398843b2361063e4cd818f030638ba235c8dd08d51c86a129518868b0d1412b8501068a095c1ba84670ef51c3e10889588e0f323c1a646cda096175a23cc4791e711aa633b829288f33ccc7328f2f08f23b122fec62712e5015e39680a701e6015c78c45d78bae2e1a233c4670ec617f41a241898d52062471a46a98306063c715418983123ada30ec7f50c391a4631889a688cf119c2b583448d070d1412b85008cbf00046928d731ab24cb4703461d933e25b40a18e708bbf177c75a46158a9a1d942a945fd84ae0dd22ccc5f50121119e1b58467068a15842b882570b31177e0c38e7e8b8b2e340c1818f1c5916662cc81c129b916661ac94dd16f22d9c5ba84cb16d9139e974812d23824b84a3643f1814e139a082c19507e210447ec886b020a1e6a1a5c24b10a5088e111834a8a8315040c1818d1cf5150675d81871d0d0dd61b583748a6f2a4c595450186b22a9a233c573068b0d142b7834512c204a42bc850108ce07042a78ef68a030dac2338345033206948d3837489cf09343318b4116c218ea233c3450aea15bc273836b0ebe1d641b98ba317562f0c0e38b8e80af03cc02b846689cf0d1415d875d0251105e3ac8c6a868b0d1420b836b12f912ee1c48de513a5105e20b836b068a12ea20bc3730e020d14094836b082e2eac26c9113107a206c60e44bb86e62e8a20bd18106d60d141bac35906e6) (ReplayFast.packedGroup 6 0x41e1894f0c4218a435c806d001d001e004891901da002436f80830266001c005815d04621f0c2d885b723ae00a400c871100da483400083c326aa18c431084711ae638446e38df919ca35640a58227088e22ac030408380163ea40464029800e002c0418009005203b2046c0ed001217a2014c15d0dbe16c42db91c10266475c11882b10f8600a2005c019001203b415b806d0dbe1884188831316e2029c359800b0abe0372005c01901da029c3598007061e00241888b710dbe0c4c388806d08c2023400587591b3103762d885b3140a281c50592e31b922822053c00901da0c445b886df062601b400083c3014e253c00085b1140a27f41e389f8814f002407683110dbe0c4c0368001078618c43198621021a11b400580a727ce265a005c00901da020c036831116e21b7c189854f01ba0df42b7800b015504360048083000e0064388806d02920bdc08641498106155206ecdbd1ad20e6c6b34083800e163c00ccdcb001318cc36f800700124c6c1a893410c421b4438a873f0e2e01b400083c30b62353c02d4009866e1884003871501da08dc0b1806d00020f0c31891ff0292002488d894f083a053c44e400981da47fc00387150e2e0024a17816a8013052407691ff000e1c5411b871702c601b45d080f3112e11741fd815b083a006401e88ed1af2002406e923d0d1e020a06ec57901b9056e07691ff1742001c38b87150c52188435a80ed23fe08dc0ad416b800216c470b8ce904d236520a7cd2905fe36520a4c14901da001c0b191ff0c421c5411b871700020f0c318911b02d611b40f2841d003223346c182d11116053a0b5c0ed0c42001c8ff8715046e1c5c31484610d6a056e7f78f8d029f1884368873f00020f0c2d88d291b2a353c85682ff1779052631086d1000e1c5439f85850aa903b6ae680070e2a03b2092c001078616c46a78a80823b18cc310827d00020f0c2d88db31c22363cae08262821b029c36f85b10b6e3f240fc8b7113f2282450192e3093637f2076cd790da21b7436f83ab01d90376004800100761efc0a2813f1a15020e000803b1b1e34941108e1080bb00042d882c2801f4cac006c0010b62295454083c71465001e03680010786003c0068093000e020c086878501ba0172086c6df00f6049206ec083000e003404986d10e3a114c0078001078618c4310883f24b9020e003800d0126003c00083c30c661b7c310810d1f924c24041930d0f0a17bc20f80a300ee4c8c0b54083801a024c36f8fc926122dc42f086d10e3a01b431986210106124c2f780a3045e09f400083c30b6216cc5028a0713fa28244e186ed1982375457c866904ca2112041c007001a024c36f8fc92612003c03680dd010636a2086c00d0126003c03686df1f924c245b88a02800f0034049810d0146001c969410d800e003c036800107860172014c0a700020f0c318862124b9001e006800703b2024a005c5b10b66281450391cd1415001e006814f01261b4438e800f00da00041e186330dbe16c431085b31f924c245b880070f0a17bc051822f042614f413e844501ba270c50289fd11462a941e280611ba9001e00695cd001a024c368871d21421b44006871d01261abc15b86df1f924c245b8863306a217840a7800f00da096c053810d000e061c5cd835b16d1001e0ee80010076001c99a91e30052040408e87a10f3e1f24005821f1771002e005877c821b16c42d98baf17622e545d98bb50dda403a07fc6af0ed5037636f8313030e4b0a046cba1000216c4233405d929e4c340a0405b95060d6c50d40299b1a15ec6c5400da4e2016c6b9808d0e26016c006800f00020f0c31886210abe00a4238805d025a03fc5bd405d8e2616c43688ba107562b8c35989228053016c007800d0052023408680f50c42157c389806d2842311c02e81850c661b7c2d88621062a09f411b87fd0d660b6470880dd071e1ee48f240ff8ffa1acc94340dd94964b9c0c9408d9c26016e07f80dd011a1c4c6bb8d711a1e0034036805a81ff023438980dd005200349f18001078618cc2d88621050204b457740dd811a00a400693e30da203743598923188e2e8206ec00d0052023438993e30c6616c43108281025a0eac571408d801a00a436887190b6e16c49f180a30c66188414095a300da03fa02dc6b30f3900a60148e130e260034046805b1ae5023603686b30119016e0148e130e26001c03680011c0e34946ac8db3080a13ac10e88b711ed00a6006806d0c661b7c31086d10052029c1a8873f05ee1c4c491812d01b100a6007854f001a06fc31986df06a213045bd80a321a215bc3fe400d801a4c3400680010786253c007806d02810036006800f00da00a497b871300b6020e29c8001078618c4310939d0a9a029c3cd911b2789016e31986df273a029c096870701b100a6006800f005201b436f81410f36173c9f38315014e536a014c00f00da00041e18a4f030e0eac660400d81ba003c036802925ee1c4c00083c30c6216c431085b7001a475c158846d00b5003631986df06a2077400083c30b6216cc18a8993014e15545af91e5088a12d400393352626478c2f287b9001900a631986df00521c4c1a8800f00da020c50c87632a11050600085b12a0e293a096c001078618842db82332299037603686330dbe0d4462380d98c661b7c310831504fa)) (q (ReplayFast.packedGroup 6 0x278c24c8d80880714546c043f986b605ea1e6c17b06b64a121e5c2e3043d0ab615683c5834a0d14191c19f24c90ab619183c526e60ab405a8b16855b0ac417b82ac878b0ac417b83c5055b0ab42a843c586464ce484c83c50e6e2c5c1a286f704020b8c19b9165046a203c38f81e7123d0f16204834486470c8c15683c486470ac417b83450aa20c8a1e2c3450647102461242b1868a249c08642ad8e6214d4100834485171c0480b84d91fc9099e12783ca843b161406c41fb8e2e268a0c5c5f9065504b61ad8bca81b3159c007c00f064615242a280d9031604b43b38565124e095c1c49075139e296c5008a3d149a28ac37980631c1e432c53687191f3207ec53583df24620f1c0ef8f0883170c8c06c89270689036600783230a8a0f3453980d9025b285c1e2955e81b31514537825707120bac8948545139e19ac526854914561cb43b286f30e320f142f082b1058250cc0c58a6a803f26ac5ab400f8ace0c8c17b812d003e0f3419185490a8a1d948be80830ac2003c507835513f1003e10e86f101b2298c50f870107020b7c00740d98cd60d5406c412d864615241e68a37151e190c52c801f14461d94379812d22fa28341fc87190bea2a2c33485650ac229242d7872914ce1c0c2d2828a803f0c8c3b2801e843b282427a89fe803f0f3419185490a8a007c201838920ea095c493865500c600d448284d30aca110c10e8267055a27e41b489c6855b0ab484a44038a9228dc37990cb07f1003e26b800f21dd0fee321865113ad007e1e683230a921514379877b04ae16a401a84d30e321784a24818b003e28bc51b89c713f228a432587012226211a00fc3230a8a062c37987190bc20f341fc9095106e20bc1fd801f1502128c2c643fb94aa128c4e543f994b2007c542418b8e5a196c0c543e1857e261a1e6c34506460f163b2917c87372afcaa68b6a871f45b402e43619f5a1b948d7413d8e0604f21a6c0eb06890c8e2c380fa8633095c508400180021e2a0fbc00103ed0c56000832286230004ad64277800209da187c00108a90c26000886a84030004100429980020a62180c0011e310bf600094b684f3000413c42d580025152161c00116290ac6000899085130004a944275800224a2134c00111c50996000848884c700042524251800209d211ac0010f1903ae00080ea845f000416a4227800256aa110c0010fc9087e0009142843b0004a71421380025412103c00129d1025e00080968407000492a41f980024f72047c001011d044e000811283eb000418441e580020c020f0c0010631077600093a683b300047e841bf8002143a0d0c00124ad066e00090a88213000408440b1800202c20c9c0011fb5061e0009008830b000431d416380021b8a092c6412aa503ee4168543021a03ec53885670a8629cc092835b142d0496092887d1efa159451e90d704ae296a092c3712246273c535836d0dfa280207dc567021a03ec09240dd866e0372092c125152104e61ad8a1481f720b408680fb027216240b186570eb6159488886ff2196290c3068a7e82c71584a32818514c504e609c81631f121bac37389fd14a20dc437e89ca81f7558c08680fa830b1904a32903302d7159451d416384ae292a092c5650ac204920adc2071379053e32b875a829702e412841498e9241bc3808a6082830e0c1c0817a82730d6c509412d85be45f4506412594ca3054523411d8c4e18bc35a410d8af2158409440fb86e20db44ed943f141903b68b3846a81bb0b8c1954041805a010206cca17141e0f3450a40d5a84e295a055c1ad002d029ea558344814b000409c40a3a01a514a04cd4391635024e0009522811b00047cb408582f60d544ee4083aac2284a006c393001901ee358809880db03540424061827653aa02ec5011325002e337800a80b7401c326906680a7128414440298c861b2200cc4af11fd003e308860e800b050c002400d8492080a005c37f1fc5002629c8938800f03ec20e886080030024003806d00020f0c005858b0b2a253c02e400b801212b40034009800e003400c800b000e002407c92330126028c007401980121654003400b800e002c006c3330011002e005800901261e1403d800701f2429a005c007001203e402940098012001c368800d0052002400c800b000e016c3888001078618cc31085b7244e4abc140914d0239016e004800b001a001c0b086290c421b4438d86bb29260732006c00b0019006600480070da2166c0068019005355d42f6871a80330024003859b001a18cc36f85b10c4216dc91392af050207d409991c10051003600390bf0e2e18a431087150d6a2284310800700da18cc2d885b7244e4abc14081f502490026004800d01261b4438e8007001e02942cb922e801f371c1d38db2801b001c36880090e3a1684049800d245e0292006c0090da21c7400385a1255e572436f880e8013003c00c8713000e00041e1894f0c42157c03685b10b660024408922f0ed200349fa88c31c22016c97385e3078e28c200cce13001f003c00385a10e2600041e186290c6218cc2d88621246642fc0788f790d720a040968ae30032066c0038961015606f403685b30ada00340a0895715960e748e34029800e01b431986df03420d3406c40198ed615bc2a8400f801e1b4438c8007245e22ba007c58b000d002e2c880068013) (q (ReplayFast.packedGroup 6 0x21e05c808707260aaa043c08500ff00440c18ed880ef04fc8f84011833e3abc0cc81a3034a3b147328f27020601fc78982ab051e00443cb87a90fa21ef49c682151e423a5c780830700b30d140424011833e3abc0d181991d8a0694793801100fe3c4c02c8f3d02c2399414782ab011201dc0a782f9017a031406988fb1c8a11d444b8f391e66107426783df273e373448740599cca0a3c27b814309f247c479987ad0f561f343cc82f900b223ec1028f390b9647e203fc09f00fe03cc79e407f813e01fc00884f7033e3abc0cc8ec50206068c0a184f91e66083c09883f50f561e64043409f80fe0a1c008819f1d5e066476281030346399404f8f3d028613e479984111e7223ec90b409f80f2053c852407f834639940cc8ec500ee01fc79e80c10422172c079841d0832104c04f40f3802213dc0a785c8818301fc79e801109ee067c75781991d8a040c0d18e65008e053c01881cf03a63c0401c820d18023ccc2e48089083a106479c8f2f27520ecc875409f9e663ce479783b307c501fe0cc8ec5033e3abc0818143050a004427b819f1d5e13e4799814303323b140d18e6500ee053c6dd8799010e48bc08181a500fe08443e781310f4e1e1c1f78577077a14ac4bf834502dd021e7328475090247b447d8f3880ff00c410683f28023066476281a31cca02240cf8eaf0206069479380111e7a027c3d5879900fe3ce447d93a9259e0be405f8f331e260a1c23a808701821b340cc8ec5033e3abc08180111e7a027c3d587990346399403f8f3927523ccc47d81a51e4e02249678f1305f20a1c043850d0ae6132405f84991b763d0435e8dc11e0217e412b897f190e03361a28a8e818310541f38f410bf23704780408783323b140cf8eaf0206004479e809f0f4e053c03f8f390992068c73287ab0f32022447d80bf092a11d49d48f330f6603cc9178f2f1e7a36ec1f783b1077a033410093272afd01fe0cc8ec5002207ec79e401183323b140d28f270346399403b81610182004407c8081137a3c4c155828f1212095c1a1893c8023058403b814f0022225c2838c848023068c79c88fb033e3abc0cc8ec5020639940a78dbb1e6611e403f83fd010e00443d58e970f7a0c0c79040c1883a10642098478810f1e643fd934b2752021c7228f3901823cba0fdc19f1d5e040c04f87a70f3e03e40a79233033a3c8421e8e96823f0cc44d1407780ee07ec1d48ed880ff068c4c640779e4201dc034807f104d03060a7811f257e19fc06041fba55e053e0a78f3d0b0a3cfa0a7cf3f0a26036207dc02b07762dca079cc49220e399447d93ae81e3044ca2e40c9863a3c4a060cdbb01ea117c11340b1870220ca055c37d088501be26291d4804b010c2fd86cf0dea008c3b4851f21960f4c2048e0f004e208c47791088047008c03786010bf612f432b90130ed202ac01280c88157008c03785fb0ed2161436240258b16316a011c0b1004a01bc3b484bd0a3e03042d580ab0a861584386806700ca008c01386010c0613a40f0808d001254d2060c0b112820144013804f00de17ec2f08769097a053c80985210e2e4b5c195959b05ba0bac867884311a622f446588c9117222c437380c0816301bc3b49013097a009430180b1019203cc0fd40c981f616aa058d0131056208c07d402580de180430188e70ed202c4064954b00de17ec25e8027004a166c9cc942c804b008401284bd0ed202c406485fd01e201bc2fd917d01564b1c43c40b181e21da428f82c9016103262c8876900de180430180c9102a1a7c809851f0e3a464413b8425086a4aec15883cd11a6236c45f88b9070655a2064c06f0c02180c3b4870b0e1a239c055c04f00a22402037c4bd0cae1da4037862d08e20de423480ab00d6009c1eb80c90dea4ee2055c76900de12f4316847106f203cc17886d51266404c32b86b50c5e1c1c3fa80aa84e703cc13942f18e320bc438d40c980ce01a403580c888e3161425e901301f511b6344875688d7148408742bba7fe2fc452782570575119e1178fc888bb24cc8c4917d0c02497a22ad275127d028616082bf152e02840b3845d1572119c22a445da8620d144e340a185820afc54b80a115b615cc20283990d120adc22e8ab90ade3fec7fe8ad501722b3c26c866d085614cc41b880d08fa12642b38ad688bb1174233c2c1057e2a5c050886d15b51176160845586b62b62050c2c1138e0b0405083591571028605082570809028616080a115aa115460a8ace81430b04050855b15ad115616089c7057e2a5c15b83591ffa2ae2050d52b11261ddc22a857f08ba13dc160868f0141117622a870109ee0b044c293c688ab0b040e089c688a755341694447892625c2221c1670895108617a834488131da4367891121960ee41e9440594520d142048ad3080a50fc5e6440986de28a2202c359145105ee3ac877a818316bc38180c110ed02160bd808506b627ca042c40513d2021437b8409282a2782204c3f913ea0f344f5840513d2021407589e70e0205ec1c0874d111e206417191410812279426a90ed0fce27b2204c17b06ae2702202c17b07f227d41c083cd13d60abc412881d228210144f189e506aa15c44f387010d4110161fc89f5079a27ac0bd8381055e20e46cb89e487f310141fc89f2880b1d642b7927b079a27ac4f289e913e215cc4f385150aea) (ReplayFast.packedGroup 6 0xeee3968203010a1bcc335868f0cc60b8c19b918921e2119c38f815103ea0cac95981fd1f8608f41488fdd27f10dae1b583cd0af20eec1b581f383e60d121b5c3cd0af21cb41b583e313f10dae3bd86f306d609341759551006a0d4429d8614879b1cb41e683df17060f8e23182010a6a15321efc42101a50f56aa68344879b0f341e9834513f10f4e0798462879b40ac1b5c36b266d0eee2a68463068901ae0359540848f0afc5a542439b2e4e0c0df41c58c86126ca628867205e0afc3378429005242542988243048e136c26e87708187190c33591010936241c1578965238e069c41c8807029a103428d81c50a62522c0618828866b0cd40f686068763048c860432987c20322151c9cb040b0d5c509412d85820d144e540a1876604b459f82bf01423104347820505a60044568864507622f2c1c1958f187e19ac3b282bb077622443ec882f052e128c0df81fd0bc230c49208c3b05460ca461c43bb814231040968b3f07064fe41d94205814231040968b3f07060ecc9fc83b11796563c61f824d0cc60284620812d167e0ecc15f868f112220bc1028c3927ee0a8c61d877b08b2157c15d81bf186210ec30a420587622f2cac78c3f08b20812096cf8d07622f2a050c3b3025a30fc3ac80a1179645ac1d9868f167e0afc1aa801108a62df2050c7590d1e33340bd80a1019104b61d987350ae630dc34785751862159c15d84c7093204b42b783530a9613644c58f50825b0e4409643b387660bdc61e43b3ab1e30fa1d8c359144d0ca62bc82058e5a0ca49558201040a1532194c345144d0b0e214849b13050aa61c9832d03760ca436d82a905850dd609d946a86a70d4c1ba8bee86f3080c2a6437586b229321a9ca4d20560dbc575434b803e03221a1c5e1064b487404243218702095c509431f8cee56120b0c069033500260048160828700240a142678012099a076c00901d9001e0048006860f002424e430580122c32181c009097501ee004807a85f7002418242f980121102178c00909c9004e00480128593002421f42c580120b12161c00905850ac600488d0853b002414e42ab80124e7a147c00907d90a36004889a851300243ed42858012220213bc0090b8d093e004887e84970024431421580123f32106c00927450816004853e83f7002442940dd8012209a054c00910450236004881281030024408406b80121fe2034c0090fe100ce004803280cf0024040404f8a2e070c2bf40098012013c1a240658cd630a2028cc890af9009e44894d880432194aaa400980120694004805103f6234c17b88cf00120194034806b004e1dec3b288c7004222b4268849b07120e4c45482d906aa2a8c19b88a4804307ec46980270ef61d94463802100120df4033806500d201ac2a388bf11721f8c225918902ce22741aa94351151009e033806500d201ac44c87e323120f92010c1fb11a60bdc46786f300ca0084013806900d6157c95587412aa219843b288990f8a0b6c45683d509a20bea028c39711b5013e028804f01b90026054808d00ce0194034806b001215a4a9a40a983f6234c04688a900ce0194034806b06ae22642318355113902360fd88d30de602a404641fb80a2013c1ad88a907120bac19741e3922a129c14641dd8c8225740f18867039f0eac0dfc66d2aad024632e809083730ae44eb41af86a62d3a0c1c2bf010905166d8814482df1ce42a384e902c5058637b886302c5053e332824b0309051624d842910b9050e3328185049e0d2a083c107051104c60d6812b06ea2882095c37506da047e1ad89f6821719b4213849708f9040624c866d099903e6321866f057e13f2079c585001d026e3c08ee4811f023c04d40d7a8021cf2069c0bd002903261698010817b02f42b58962817b1d6453e8015017a021415d876314f20e0c2b8856b27f228fc86e8a68817b00543ac8a7d017a29dc2d786ff018a28fc0649411071a15ac8798a0314d20b74843888f0f760aea064c0c5147e1d8c53c875914fa02f453b86ff002a28641c09005111a40bc15d8d970ad629a2062c571002902f605e876314f102f600a80c512f227441ab80bc818b1d6400a8571018229a453e8a3f0cea1a1c31286390abe031441781af145a115c2cc8a750c7e52d2062c83711223e6a060c56b002902f612b8a18813f07f443a40898d56265203fc1bf065d01de02490f48023004476c80771cca06e43ff407780ee3b140d880110ffe3b6203bc07f01823abc0088ed900ee021e04f87b480ef03047578103011205b404380c5017a034c7908357060e3c0417a8eaf00223b6403b87ad0f96476406440d38022047a043c14f00223b6406280c11d5e0d14043813f01ae0e5c03b82b30f4e11d43c385770a5605ba043c3450022030475781031db204fc062837d017a021c04480d709ee15cc62289b723f6559c3d3878702da03cc085842b0cf2004476c8dbb01f2034c0ee89a281f32024844902f055e365c36940f3825602f2069cf3d090615ecaa240c5817a059c05c80110edd02f605e8eaf0183004404380c1063e268a060c0111e4e0e8c14783211e2502f674b810100223b640a28167135a022405e87b502da03043d3879f06aa51f2060c01100ee3b6205ec0111db2027e3d48076810f004476c87730f2e1ea404380771d5d021e0438011013e0c841d1409f864a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc1b48b9c81070d1452c402d805a16e404485e30106224c3bb88910c7e02547c680ad07062792056c82f07c206fc04289cb14a628e411f8208812b17841a294b31839020e39693f92a560df4041834505ca09d44aa821e811318fc044886910ca1fdc7be906727f254ac36085bf03b602541a28082812b1cb4172821e811319ac94086972ad6028433083e10582046c56e402d85760d4c3b29013005a04b4050842900e216e40089093068a272c4fe83872376077c0b38f070836020e1908a4a80e31a3c194402da0261d94335868f06a63e341b095310df646bc58d82d3005a0df40cb816701b21ebc2908d2b153a0644525406982ea09dc372405989321bfc5f2405781062ce459780891676015c43e807080af016402b8b3100d203ac59940699efa416459780831672015c5988069167a365c8378ccb16590226485808380b2020c599805701d62cc2041c0571662020c59a8069167a02140e084cb0ae22cb202bc069167a020c59a8089167254ac4498777010a070402b408981062cd40428089167607040348b3d00c6137c83788930eee015e02b857e81231a3c16080c8810715e4041808916761d94290826f010902261b980848107031c042407186da56245938371166e4ff454a406980d215d4596406980d2159c59a40698ade2ccc5978d9720b220f45638b39093216040e083f880af1454597404da02600c6379902b00621a3c222803700e201a4a0a834506fa4fe4446902f017a0f8c0418d9700ad00c63478445006e01c403494150cd65034026834501a64fe4446902f017a00c40de91c70932015e1aa89fa8063111401b9415281a1a3c0388069009a0d149fc888d205e02f43f088910fb2034c0188085048a15dc09d808300ae059c0a581ba80af43842258a00809b1a3c222803700d20d14a068445006e01c4aa88383010a013405780ad08b611944bc8031245e4abc0e682ab246604d46f2871f065a22d437081fd2462174c2854031809a0924a0a8445006e5034331872d0062064ca2e8791055100c6aa8804d08ca118405782490d1e111401b917f00d2198c39683390e261c5406e8091084600c413e85df1342022418b807f077a00b40b7404d84921a3c22280372aa201a4331872d050244ec0268193064e12140f493cf058a058409a818a809b092433182810063111401b8071282a1e4402b877b0e260cec19c86630abe1bcca0a872d0d1e111401b806909ce0adc85f809504da00c424281e901220b140268457079e061434680bb017e0d140a040bfa81a19ac492808527f2224444687d9205e02f47fa81fd065e0b7414280bf02ce4cfa05eca171422365c50940bb8ef61c4c37994150e5a1a3c222803700d2078418e84d30bba441c0fd933f02ce40ac1be8345017a24341f14031812a015c3bd87130de65054396868f088a00dc03492c7062e0c2c018802d02c60cbc27484d306fa0e4c9fa92210176176c1eb847281771a3c3468251084a4fe412b8345111a40bc29683e280af1dec389833b06721bcc22280370cc6157ca478056812b1dec389833b06721bcc3478445006e198c2af846526ee439402bc68f00ae5054331872d204a486c05d93e104f60b540cd814f015e03a40e681bb03c207ec2bb4057a82a198c85f8095015a015c7f782a7054a0a847c6832f05de05f40dd4095a17e5054331872d0506006c1268249012a0b549fa818907ae0ee40f081ba83171a3415282a1065906269108fef19d501a639682e300d2462419b916502a208bc0ec90f12566096205fc6c3063d01c605f803700e20d14171918903020cdc8b281510726062a05fc03700e21a3c1a280698e5a1bdc17183d32312084c0a8822f021207d4052821f062252ac49d832b28ea01a42ea81f680e32924379901301a6126452c807114ce14546c0941514e501c6331855f00e22964524901301a61264336854714e610ac6cb8d81106e144c406847b07ba120c3708257144602fc0c3c355141902fe396833503020cdc18883930e1d01c652c8a492026034c24c866d0ca6151c53987290856365c6c088370a26203423d83dd1ee6120c12b89f509c2138c511824506aa099c7dc8a0d27d62a1201bc36b006e01c405f8a0d0862061c3178fe90189061e0c380c586aa288a05fc72d040601c44fa866f08621a3c37b82e3231208bc19b916504022964a5581f521e2076c2f085e725662a1434286ed03ee124c23b40718d1e1cb41019013018a198c1a286f708c60b8c8c48547045e060419b9165040252ac0d081f5071243c48cf92b30ae23f0c0b28271031e100415f82470a2a2d4a01bd02b06d61bcc39682030d1e198c01b834508c60b8c19b918922ca151c8788467034207d4a55919f25663f0c342827105aa00ee0c483a7080100de379872d040602141c182bf0776505439682032026034c23a83e3010a0e0c1578839057e1bcc33583cd120600dc44888950a2620bc3bc871f06620ebc041857b09ae23e434c4037857e0e0c33582af120620e43bb881d0afa22442bf84a1093e1f6441781c30106135c296861b0c1610bc14882931f2a02fc3cb8077006e00ec03843cd810a0afc1c185e1079a17d41f28891111a20bc81785a70c160f8c29684d701050f96481874b14d90f361e6890307c728041efc355142d0f3615f8891105e169c31f933b1409) (ReplayFast.packedGroup 6 0x270c37b805327da25dc7e785e128fe2a6a029c2e3072612a425791ef1bca056a024c04905d619acac593f90e9202141be91bd12090126335805300920e0482b40598d2a53141a14049805a27149fc837d0706021412480490d0e083c7b98375056a0fac065828480a719ac80b80cc80934fe4837850a805b0dc4068802d14ca012441780c2809303440168a650cd641cc02480152026101424b816a80930344018802d809202ec0168357114e034400a864505821c04032849b2a562234029849901a610c426c88930eee40bc447908b09420164205849304b60a8c543904d10b214bc02783dd020610bc4b8816d010a1ed403b887480a70d5c507402d8176034402480152a56224c3bb888d205e223c84588910fb21f5c32282c10e02019402c825b0cd61a3c3a380db010a02441c1887510160a543b5821b0a5600b45438859009e1734216805281b7075c05dc0d100920054a9588910fb21f5c32282c10e02019424d84990176021406d838d01c615b40bc821712ae549452340e394e228ac2818a3c81b7034c2b68357142d034e1ab8a108177034400a849b09321914160825b0cd61a3c3a38287070608fc8408091240a1dac13586f306d2076c05d872d0796280205dc56d282a255a024c0bb01a2016412d866b0e8e15e406980e9010a024407180f320e6012417d876514e1012633583830e0253c444887d92102036c3eb880b111e422c20588750436012416084d906d204ec1d7909726c904ee3df814d027e41aa074cf8d01a7034c12d809106ae1d9451040d380b2178490e8357144223cc97240bb8cd61fa47be90170cd61fac41787e91efa034432280ad14ca02ec069874901d2241412994b481a30d5c0b1813b010a053c12d80590bc2034412b84c0829f191416081bf2016562a09dc25b04ae0e4c09d8149a4ca0172068c0d101a5016632282c10b4e219c81788651efa053c0a4816f10d21fdc1ab825702760e4c93289f706da192c5108a1b0ac24f3c069805909bd05be86b866b015a094c8dd949f02ce296c3a4842b0d8d05260a786450582169c4328f7d06ae058c0a4952b1475052633581c90291058e2b8831882c3034c53d414f8c8a0b042d388651efa562c04240e390ca3df404294f10e02038c05d8a5c829725fc90e8f7306ea07241de940682172a140418a72819b03340858a670eb2052c8b5868f010a032615f817b0191052e0858a67251a298a09cc86d07f1042e0568a6305ee0332056c0ad021627fa09ac03114c504b60e4808482170d5450a40ed85e603b2074c4590eca02444e640e3939a02441b8876514c902b605680cd82722992056ca15015a00c452e40ad8e8e0f4c1ab89cc806302ec446877511220334042803114ca190405640cd817622443ec866b019a28541c4940d139a0e0c14b81fd23de0da44ff40cd819a0d6c53240cd81762244417866b0e8e0afc1ab9555139a013420240bba7f2050433583930292419c05d81c9243a3dcc10786c114ca28ec2f085f507ba47bc32084992066078c52f89ff14b6101423b8fbf03be2732061c66b1122030c04280bb0291030e448958a81771cb400681c91ee62734a0483bd12fe00d44ff835d142900c60618a61105e19ac3a3857901d217842f18a5f21ca3f3c05d84050062273406680e320e503a641788550cd61d1c2bc92810f8210141ee8031139a1914066869501c728ec249843112e1030e41780c3243a25a420240cd8cd6126483940c3905e030c4e68645019a15b451d957124390336406866b14b607247b98a3b07ba4a62061c747009902ee417866b0c86126c83989cd049252d44e68663105e126c321880d100a0a1c3358a6126b2297c37c82c314b615b451d84270216048c33940ada4b6292a044c49b0c8619ac41e886510fa15f42c086990d2a43fc206814d01c608948ca4083868a020c0c38a2281070d1405d8a910c8e020c04485b912b602b4066824d01850336548873309ae07e49508a4881870d141bb80bb85ee0226044836d0176030c05690130062033205dc345152102b604180bb015a0d1451140ad815a0f1c26b80890dde03a441b8835109a20648ac82ff09e503a6061824d293202b205dc0bb011203a42dd812d102e04d46208a3709ae260209ac12d102e03a4044808305fe1702096c08301122c8c82c8fb281d302241af8a3701120d7c6068a58818702241a280bf86d2276a05dc083091e02b61a28a3681130d14506407f8572276a038c429018501a603880ad00d201fca1c8af106de295203fc07100d20224056941116920e0c1a9816704ae1f7c63a4069811202b4a0886f706a6195449387450176059c0b8854d00fe0df4890916704ae1b9403485f307062d148818b4680ff02b437b86550e8a249c05d854d01120d4c1c4892705761bdc481889110aa059c48684d3126a05c4a0882e50e5a44848b380ed0dca01a42ff85e10be60f742eb87c100fe31ca05dc7dd0159022617b80ad00e232340448931279902b603882f7068a2952038c071280601c422c80710cc6157c018854c80e300b4666875900e100b601683450a3100b61a9802d015a23cc15d82e50fba059c05d837d030102ee396890d09a62442016c02d0b1a0dbc52840ad95e60dbc52c40898eba0e44a98402d8d1e00b43ac8ccd065100b601685b9011202560a384ee8113)) (q (ReplayFast.packedGroup 6 0x27fc38084d9222620f402389f713fa153c2a685150cc215fc08d80850cee0e0ca979101055e10bc412904d0206021c0b64047825a27e421880ef141a024c50080ad017615c44ff84d90e02444c41e8475113e27f428a857d0afe124c072814b07ba0ff44b880850cee02241c2831f055e224441287d9209a04fc02382b3057a476a0a5c5150e022a1c145881f0c2655ba096c093140203bc506857113fe10a488086770ce204b2056c08b01de03ca045c08b0296282c0a686c10159053604580ef141a052c5058093140244444fe414b941203bc506802d0ca6270a056c093140203bc5068f890ae227fa045c0ad0176044450580931402008c2d1856113f2022c86c89fe815b024c50080ef141a052c8378a07120603bc0568a0c8297052c0888a0a829722340498a0110f627f2049c56d0126282c0a589f900b20bdc504414b8126282c2a380ef141a0444504802d009a270a049c09313fe047c0a5409381de28344fd814d0176435c0a5809313f905364fd814b13fa03bc50686e9004654cc4fc414b8ab628244fd80bb13fa07442b589fe81df27f40778747284e02ec2b989ff0ebe1d645048a0b03a2535a077d4d701de159c05d40efa4f628242b989ff09320e5c2b7908f1402281c077851513f9050632087a513f9047e17b811e812722343ba888f10321ba443d95891402281437a86cf01d20f0c049947713fd04b60968a06823f282c12b811e815b172c2fb80ad0281050e51a8059151904ee8b5813985a60044095c085030606e2092d17d045e254a07dca9d035d03e61c784c081a7034c1b2409785c6052a047c097011d03a639a812a81c71b640a140db8e660fc206ac2eb0605034e069836706c62c82069cac906f630aa004c24b00120c440fd40cb876a03ea064c95f0a9d02f620985288123096c04840478206011c072925080f701ec147885704064ab205dc01504ae28641ad8160814707041c091c681130c7c365952080b3032405180490112016c02c888d205e1dd487f80bd0ad602ea05ecd9714e102ee4498777111a1dd4044805b00b243fc5328c270ab60582044c05b00b2295c0248891105e022405e8bf30109022681a8a4d116e22cc27b8f7d0112155c15d40a380b602ec0518058817b0164213866d01762244446880d105e1dd423d812521fe0f742f080bc8147190c5488a59202a43fc0518371150a22142f089db100a54f41e440a38c86028c87f40c9888a016c064821d0aa9032602d80590176111434780cb14ae0324263816101a6144c08788210ad629c2069c1611eca14542b98a648193016c0658a570e5e016405d80c908d619b432184450d1e3d9cab681d929f20f0c1ed93d90dea201c38c886f1639032e2b380590176111434784c70196293c2b7835303ba15cc52540cb8e4a109c3368643202a43fc6fb888510fa2014417883b20b2186422786950d3209741e185e11b2e15bc53583c9139d03263a380d4818700b44e540ada43a281a02dc0ad0de6016c3a240bda2161e8a056c0ad01e61cd40b080ad00b60164213866d0176190c05e80c3005a01244488805101a0ec422740c38e6a058432180c3100a201c420886f039e1602061c64327b203240618a848193190c9ec83c30e6a058422290e50b321784545887314ce15ac2a640bd815a016405d864317e6219c43288031efa4f6402483c301862a1405e90e481870f1c52c40bd80b202b45f988651efa012439a816101f202f42d685af150a17d4acb40bd815a01645f988651efa012446c8643084e02ec4338803089a1cd40b0885d1446071414d8a72815b016c379928280b7258402d873b0cb6198c30f8059084e19b405d8643088a1a3c0078e031bfe02b4160947b0022219ca178f8504c23932007c4c702fe003a02dc8df00b502b633689db00922244406882f08f6554c1ee85e10bb22a6a02dc6630e6a016433680bb0c86111434784c702c2105c02d80c301920274056839f07563d440df8f35005206c443382d323763b1c81783470179032620b86630d1e3bb42b580130e2a2a7ca4d8ab28187111434784c70c4a06f491792af23662f4c05693bf034a44743ea818303464aa2056c059013a132c08089da813b273c0168a7280b7111434784c701763d9a02cc05b148e016452487590d1e027414380c8813b016c52380590272292202cc0bb0c8619ac0248891105e027402c8a42813b02ec321866b00b6291c0248891105e1a542f08699056e53140428805005a272433186f326b229047d083c30cc602748b1405b8e6a02ec222868f00b6030c27b80ad0ab2043c2638a3f0aaa1a9451c40ad80b6030c52480ad2a55030e2b58a3a80b702ec51e805b1492030c2b98a3a818742cc86c88370dd61b9c40289fb14824f6c1e1913106e2272205dc49701762924222856712ad02ee24b80bb018502b644687750159030e24b8a4712c229242228497148e255c3b2802d0ef6272205dc077015b43fc51c407790fa3df4024405387261a3c3a38571019e02b42b6805321060adc05d954101860e0403b82030aca1dac6eb40c3942e2884a328a12817702b43358425086201dc8808a1680ef0d240248891105e19ac3a3955506d60d6c51a40538ada15c4056802d0cd6273c4e284d900a6109488040538702072401689d5019e15c43458049111a40bc84a89c706aa) (q (ReplayFast.packedGroup 6 0x288c50f8071013100de8df803b0142016402581b50ef6003c0bd815f000215dc05d866304b61cb401b80852a82080c345908308fe0b1c180854d00b500de3b1815f017605ec007825b18ce025404d8355142e01c401b409b82f60312025c17b0002057c0078577237e00ec05d80a100b2198c39681bb12de012c05c8265010a08f4633809b0ec6025415f93d30fb222441aa958b14450286050803b868a46240d9817b0de60004007815f0e5a15dc05182e30402459419b880f021217e409383bf0d0a467c13c803a8147118c007815f0e5a0de2050c047000250e4066809f866e45cc08c846302be003c2a681b302f602ec39682e30402013487884d3151e29545378a810e02444c37688172369026604c8a0e811304fc09640598ef61c543b18001001e057c04486630e5a321491b822f22e6011c05082d90492157c2a6809f00b24064152829c814302243bd87150e5a08bc8b980470cc6157c17a815f000248dc3bd87110ec60224379800f0a9a027c06d924f204a11949c9409f812a02660bd804c81130f54396834505c60472039c00f2a05016e02d81230e09016e71e8e4f0af618f2000c15f000215cc17b807300560d1402d86d50cc6003c3a280890a9901ce175805b82f60004007834500b601cc02693fb14dd01ce000834500e60bdc0c14073800200ac0af834501760bdc039808986aa013450f4073801e44a403480ab00b1016e0af800f0a9a194a02cc24d06a10026007815f017629bc4868a8e8003118c007815f0e5a000402c80090866153202cc463001e057c21b854c8063419430281ed27c1000623186f702be1cb4100833705c6000419a818123120e4c4ac80e3046a1c7c18885d50421003e018834501d600c41a286f700b20bdc06081110e8e15b4039805b02f20b9447a94152af20f14007848d0b89016e039803100b6016406081110ada07040448bdd02022afa044c66b06ae2b7c24c80a280e707cc018c05b00b20304088856b0061016e039835900b501ce02d834500b20bdc0398c0302f250e41b78afc80e70d3402dc05905ee15ac531405985ee030408887470e5a1c0402c805b053601cc04489d7143e435c1ae888f14120cdc171908b14aa14540a9904d136604bc04b832b013e0212044c09900e60a6c17b80590de6022204cc29b00b6016417b80c10222435c44987770382330c5ea80b1076501ce088805b00e60d1486b88930eee118c2a3829b00b20bdc06081c106b2330c5ea407380b6016417b80c1022201cc504846314aa151c3e98a3280e70bdc02c829b0129016e02c82f70ada14ac522834500b62f9c0bc943906de03ba02dc0c102220bdc2b68059148a02c462a40598de6505402c805b030e0444060870120ce224c3bb82f70ada057c0e0809900e6160204cc05b068a0bdc2b681791f1a0264a1c82d31352062202cc11101820bdc2b6849900b225d40b140598ada0444060870120ce224c3bb8059093207042c185150141016602c81c1198506261e28400830f1a8c08880c105ee15b40c4848b030d062608886a301820bdc2b68189030d016e17b856d00b628920c4c5f1016228920c3c66b0142058c24d80a28183057c060411182be04440604183809a2a3a088c1110ade15b43518a3700b20bdc547411192c207041a286f70ada057ca0a82f7098e088c1e281870222060c71c81791715061e0e0815f0ada0d1437b941505ee131c11183c506b23bb4396856b287e14e46038bf90a8214541178eea83070dbc1ac8acc82ff178c0d3417d85a614dc008416194c605845334147866e0b8c37b872d22ca051c23384ef0656196c05b8830812b0d5450f406f80de096c04a40338de6517c330872d0066061468b871303aa3ffa010c66927a200820bac8931eed02463ac916b012105ce12d91ce82e3196c0b8937b0b3105c62fa85dd252a3ffa0b7cab91576198442f416b82be02ea0b1ca5500b202820b0c02d1399057e3b2821d18d5056e1c0838300ad053e0438a72829b01640a040c3818629520a0ca37005a271a037c345005900ce037819304c6095401940fb81f6004209fc331075205ca096c173073e3b6a08fca350aba016208ec71508cd016e02d8a44822346cc9b99333016a1502077cae50ada2c1a072ca2b00b229ba06ec3891fa903663af871c81a71bdc8be86ad0e3d02ce1168229026502b60ae801281270e044e24081902e20647be8883222901be176951680570d14023401b8aca01bc0af87690046006c2cf802b051a56a431680810aa6560c0bc83370261020637982f88057072c037401b80de072c037815f0ed2147c0118561051a006c11380b30d0219ec01583f70b2a1af404082730846010c1ec401b80de067c049876900de057c1468111015a08dc127811d034a034c499904f21960c5c00d8c9681a71da438c86d5065d02b63b4806f02be0a34088856110861af4261824f05e208cc390875281270664037c769015a022a00dc76900de0b3400d824f012502b626284c301b9024e35e86b50cb24642037c7690d024af4037828c811703642d54089a82a034a043ca6f005a273a023c0871416024c02389fb140203bc50689fd05ee365c504883911260122043c0931402021c5048047028227ea043c04713f6024c50080ef141a121c08f89fe808f024c50080ef141a022c05680bb0ae2) (ReplayFast.packedGroup 6 0xce63380850d160df421881810002003c019810a806b2a3c1c08a1e8063000404989da801b1d8c3ac800902be02ec000800f1f1a0214095838313b629cc547823f0cde00a451b800906fa0bac6f2800f0de6000439681d9231203b4a2f810a800f001c3b184f7001a00240af86f3000200ec169837d001e1cb401882e3012e49948f783ad21aa04dc115829f0542505c18285768063000402e80011f1a0b4a006c759000f00241be8007001a1d5c003800102be0b4c004837d09ee1cb400a8031282e41e403d82310cc2046c7ff812500b900c6000800705a613dc00a8009001a00c41be80cf092218e4a02800104160c1409b805f029100c600a800105a60df401f83e9006200d401b81ab2376017201fc03b00020b4c0e483f28077000483b40378e5a0ef41004035802a00040af82d303923db47eb800f19a625bc16d807907e63e340ca4031801e057c0008f6d1fae0b4c11b82db00f20fcc1de803112de00d40ca403180021cb40d5831b233a080402e4015801e057c2bb400d82be000416984f7001e1a243458576800f13dc007815f000e19fc33e8576800f195400686b50de61c64003907a801b00241be80010c9e180400a9531008e00c404282cb001900c61c180be802b0df4000801500b9003637980d48013057c05d800f0012003428a8352801b0004004800f006229cc04384f702be003401b85770cfe19547ab803b0d76004435b83330e2e037a01dc037001a057c0078009006229cc7ab8001010e13dc2bb86550076510425885288077003c018815f09ee0024539800d006e15dc0008087019e39a401d8176806f0024007803114e600043b1808680631d64004800f00620034000846d069500c60068848801300c43ac82f709b2057c05d800d0002002401583fb216610a441b883920b2201441782af107a2a3c4ed804f09360b04a62947b029a1a6c7b790730892021406785e1080e19a41e18a8b21ca49045428fcb0bd616ec0228e5c80570004015400985ee057c05d8001001200dc28a80c2806f0024380815f01760abc41282f7000241ac09780c30e02057c05d874d11221f64157883905ee003427b8001001e112c895885902ce06f430d896f0376021409591708013198401882f702be003427b8001001e2a3c4ed82c1006e00fc16985770236002201fc15f1e461c5464290a5011100de0af80bb0a2a2962018c2f702be02ec0008019006214540618a588063003417b80190002057c09c84f7001e02ec2bb80cf1cd200dc01889db0582004401d814120f2126c7a9403b8d1611d4000872d088a1984902808f2b4100c601b800d05ee0064000815f027213dc00780bb0aee033c734868b08ea1cb4157866b005a20e4145806d21660f747248031028100de00682f7003200040af813909ee003c05d8577019e39a4345847509b21cb45478701055e20e441290b309f6481451983dd1c9200c6187815680330bdc000813a802b1d8c000872d126617ec092400d801a057c05d801509b20abc4128839006e00642969577084a00ec0af80bb09b21c04000813900621454543835700a20f7422389c88077000401b80190682195407c4019806e00540af80bb001a0abc41c84d90a5a10bc2168617084a55dc49a87010e9a223c8598825103a13dc000872d007627145078a11005a198450f90691be619fc031823905320064168403b82ce13640af80bb001e46bc03480470a2a413437887bb09fe040c46b82e10ee100de00a815f01760034157883909b214b4217861b126a1c043a688910fb22094000803720d6014427d81030ec600ec1a0838d02da021409587b70d521e649d4403b801a1d8c000803b138a00b450f403b801a057c05d8015055e20e4380957709b214b401b882500a213ec1ee8493084a00041aa804706ae27244b88146806f057c05d85150ec600c600080c2805705045194015801a003c00082f7010d00360008389072e276c004c35714450006007815f000205ec00681670ef61d8c0158031017600dc01d801500d2135402680088077408c0154037826a299a00ac015006202140af80bb0ef61d8c0bd800f006e29cc5378a2b0e020afc24d864300c900de00a8031010a057c05d802b06821dec3b1800d02ce05ec26c89350012236446a81c5146d00c61a2943f005700ac0068001001e1cb40b2820080570004007800d002a059c0bd802b068a033404283df2a5e031200ac00d02f60004007815f0aee06c4aa0843901da0034007817b0de60004331815f0e5a15dc34582d4801b05ec0008663001e057c01b922f255e00341a28015007600c47eb81591f920ba4173806b0aed00c60af8663006e48bc957800d068a005401d824903665534231872d24de458c13e8269244e4d8c13c89791f9200c4a48403b867e42fc10a9162802b00341a2918902be00dc0068345036648a4aa68463245e198c9b1819d050209ec0f88015007e493401783d6802b057c00680730689003600082d7019a003404f802a801b0b5c006817b009a0bdc04a400d800205ec007815f002a0b5c066800d010a319c99b83df216620e415780c4801b003c1ef8001019a003401d8355141e24b426f403b80020034066817b146e288c54590b305be16bc38188350f76296201bc77b05ae00dc1be803b01420d540af8763017605ec12d800f142e)))) (q (q (ReplayFast.packedGroup 6 0x5c509803f2222285c11082e301d1004e0098373141d018637a85fb0e3d017e002804c8003000408f405d80021d4a02dc0010285016600081ac80af0004086405180021fba027c00102510136000876a8097000465c4045800229c2020c00113b100fe0008a20807b000452b403b80022a2201cc001148d00de0008a34806b000454640338002153a018c001178500be0008a908057000464e4029800231b2010c0011989007e0008c2a80330004655401380022f5a008c0011505003e0008c8a800b4624000800508ba1d7c0f381ed066e196417186f702a20cac00881f5001e18dc3988079059e3214140854f042a004a008c00102ba004438f85550a9e081c48f400f85c60cdc0a8832b000a079c0f686590dee07d414680670c5618dc38f800f19aa103c0aa401182b202b2002c001066e0b8c37b83130022034c8be871f01b203fc2fb8601000a4e5486a802f0c6e1cc4a8c81270a9e01d40654005800200448be83370dee1c7c34e86030bee036407f80d325260b8c189865902a20cac7e39519000a08040ec8109030a01d434883be800b00040a887310a9e1e246f68db51b2237ec10c8d5b1c1234fc01c80e70009004619b82e30626057405e840f0022049c0a8804080230cdc171831302ba08bc315865919aa14a2007c41324bd00361769484800f00042604003826200060008003000e094c0a3800c800f003406e8003801a1bdc396800303424622001c00f0006003437b872d01e2001c00889b10006007c00c800d0cb600040d584ee803f004400686f70c3e1d12008c01f001a084c001800f02be15340088164803f46240064011801e000c00686f70e5a19840788113032a34ac9a8920d0e3e01f4008830907ae170c05b81330dc214442b8810480230bdc0af85711275000e0018011001a0bdc0038001024226d4abe40118006000417b8f6d001a1bdc39681f48007000c003872d031a08bc0018001000e1004008818d003e1cec8d4800d0dee054401881ba803f00042af86610169000e17b80070002468401980030042001c160803503823b0415f80010056015c75f839d03fe1cec75c803707322b32001c2bf058200cc00380010e5a00d40e08029061e000c01580570d161a2455d84cb1599000e0068001000e07fc37d80f526661cb4187849305821bdc17b800f02be05a400f868b0d121a1c91c800316162c141e8838115f205fc2c64029858200d401980290042001c0e082bf058200048d48057135e3bb424c849b15762ae40b781570ae2481a014c0070582000401a81c1057e46a4014873b004200ac02b8037159a15d42b98abb038e2afa01bc00123521cb42658abb0d160bf40ab8abd0ae20f740a58abe806b00040af8021158500a601483ab1ddd00a61608001057e003417a815f005200ac02b8ac30932126c55d8ab90aea055c566857107ba2af40a5839a80530b040038001001e05a4014849915c215d4585857106a602c457a4033800e0484019872d014900ce010803300020bdc56482bf00ae0e4c044403386de001a015c2f70002003c56082c1181d00a617b8001001e057c58082c1193d00861ac80068033003c3968106801b0d14003c0070eb20064003c00d000e00044e6800d0002003c4e7815f0176003400089cb00420034000825701260abc41c8d970ae22722010c00d0002276a006c00d001e01a4102400d8042057c05d800d0ec61d6401480070002058401580d106ae287a015ca8f0c8a0b04121857114910086003800d0ec600043ac8020801b03dc007815f02ee003401580070066003c1ab857117f500ce006800f01c900ae006803700560004666800f0eb20d2a015c037001a00a6000800f029d0036007815f001a1bcc014838b0eb2153406b4029801a00dc00380010043095c0b0400d8056135c0b5803f0042241c84a883710722134449838120de137c00680630052038401d4021807a00fc041816b005610a426b802116f2308c17b80351859008601e803f02d600ac17b8241004200341aa80328043020c26b802102e62f12010c65108521ca41608021178232fc01ac52d006a20da01fc16b007a00ac003803f14ce00ac0b5803f007a1944511815f001e1534000833705ee0184547808502560b4c0a2403f89ae1cb448390950702056c41c809702e900f60038001001e057c396875922d600f417b8173007e080419b90df0a0a196c277403f800205f201ec75924f61d648b5800105a603ea01dc4d7212a20d440c883710aa20143a386ed0e460f1c606947904be11444978063125500ae01b802b012228ca01bc00f02be05da01ac2f50002126c4c186670cd224dc1b48b1e8067020c5df4031836e0b8c8b2833709de0e4c0f5880f016e40ea014c0010b1a01bc60f4015903e422c817888f10b2184c80b400d800205c2004c10f22f9001e00484f70002003c0af8007001a00a400a8139002200c47fe8576806300c41608034802b1954014800d000e00241be84f70002003c0af8011074a00cc04286810d761adc01b841f07461c5c11d8577096e120400a403780220e841be84f7001e057c91792af10e20ccc1838f4d12363ac2019c38300fd00a60068018802b00f4755400d8eb200240af80bb09ee00040078763001a319c0428031006a0274160802d1446090400a81c9151619a401980290055) (ReplayFast.packedGroup 5 0x1c00980590cca008c01a917d1266149429385e1007a1354005808504920b1401b801103de07c405480af04fd00de289863f0dda24fc0ed9469069d002e0058f9503fa18fc4758010805b009400b8023006a0004009846b0059005e0008025002e00bc2b1802700b5005e0208025006e00040098017008a1cc401e804300b200d4003804911222134499915f0bc201a200bc001004a014400b803480a303340098381004a0c3401e40418002004c290802da2fa0162000c0250ed200d402f805b00ca00b400080cc805b00943b0802f0092224441780511f2a0214345866b0d2e0adc01b884d005a010403180670e620edc01e80699fe60042033c037122e0112032c769004a017c02d8761005e00d402488910fb200b402080130bc2018c8a380110bc600ec34285db03fa002c192406380b2004a02fc0250ec200bc3b48035005a0104009805f00c617848a3805880c7017c01280130ec200bc3b48035005a01041c08355008e007401d85d103fa23aa02fc0250ec200bc3b48035005a01043328049112220bc42680f3002600442d6863f007a017c01c8115010a0924031845528e5018e2f085e3243a00ea02fc011007a1bb431f84ab07864a5c47485bd00761784a5840438ed2005a01fc04d000e009c00980250ebe00bc1c087690176016402f833723124ff407581190022011401982af103a010ca5580d30d5e00fc8ee83ab0a11010e0228513007a135c37684f0807f0cdc17181a51ff1009e00980590037147c18a40178046004c0138025006e016437b801700361c5c19e85250666023435e4017802e008c7cc871d0e36166c1998603041a263a013c0270966022c29382b1000d009e0118013004e0d6c01b4027802e15840668013004a00e421380110b5a19240138085007e159c017403f884e19d41c094d9112250f40208117257a124c2f085f7027a00ea013c72b048a19e41bf85671076009c01740178dea005a012c35b0025005e011851f0d9e010c2fd90cb08321c6c012911d03c9004e00980bb002e159c5114017802e033401f80130176284ca32855b142d005e00985610175004e00b80130aea288a00bca110026288c01f8017143e284c0e880558ae6033200bca110026288c01f82890ade286c2b98a170c8e1b9c42780cc802700fc0318017002601541b889c4802f284c00b80cd00c600fc37491172222285c613856d1421005e00b8063942600fc0318a1f00ee521a031c6ff09be1c04066803f20fe361cac980850706561c50b80eb06da011a02ac03f14261ba48888a17002e03340d484d50a2a020450f84ed040e0f0c04286cf0cee286c02a9016802f)) (q (ReplayFast.packedGroup 4 0x260308008800b0014004401f855a002200ec91f0011006e164800880331a3c02640178d4e002200ac67b0011004e32b800880231ae4004400f8d060172004c009001e095c009400f801e00442ba8020802300d4008801f0056005c0634011803600440bc8018802300ac26c800f0aea0e2401080350e0200441a28579002a01341e0400f8036059c0158029001e008400e86bf0031007600e81790035003e007856f0031003e014802b0ace012c01a81c12aee416441e800e803b00a400d81670056007c00e80190856148c41c8893004600840128355006100961cb83ff0035008e38086750729007600f802b006a031c2b780170041006e16b80138026007a007d1a3001d005e058800e80270d6401a401184ae013a004c00906da0dcc023800b87120602004c37300030004004803f00aa009400480010ebe00d405d8575007212642b78045080600f2004c0250016009c01a80630ae60022005c01300b2000405d8025005e001c0098381002e1c043a688910fb220bc00d8933006a17840088039003a002c042401d804a014c01740118932069c472863f0076007400840178002033437b917d066e0b8c075846701923852000c0130002016400b80cd0a4245f200bc025002e008c01a802d005e01244478819112220bc3ec884d0002) (q (ReplayFast.packedGroup 3 0xcdc0028019072e1c9a002d17d133a08ba001c3450016000c006834505c6001c31a8731066e459400f880f0166074c002815d0066006c39b878908dd00168b283370dee1c7c00480052b45001e1a286f7066e08bc38f8007000b0cdc17180050e12519c00e8958801b004c00f4003868a0b8c0018623001a0c5408e8017014d00360018623068a003400c83970645003618a8344800705640ce80fd02a20d14001800d24f20062006c3451fae48bc95782151fa6008414086370629000e1a286071fae00341a2860705c63f4c1c9832b0bf2007400840018006002c0004003801e40ac0014011802a0042010c389000d) (ReplayFast.packedGroup 0 0x1068a462402b83450006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32011 : (runProg 6 (evenMask 217) (s32011,get4 s32011 0) p32011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32011 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z4791 u78 78),Z940,Z940⟩,⟨(R u4 Z1828 4),Z5554,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2709 124),(R Z6670 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1126 u94 94),(R Z4890 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u111 Z2008 111),(R Z5773 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2836 117),Z7071,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5165,Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7511 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,(R Z4558 u106 106),Z654,Z654⟩,⟨(R u32 Z1557 32),Z5355,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6358,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4824 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,(R Z3986 u78 78),Z249,Z249⟩,⟨Z1162,Z5066,Z1162,Z1162⟩,⟨Z2050,Z5821,Z2050,Z2050⟩,⟨Z2893,(R (R Z7169 u46 46) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z464,Z4278,Z464,Z464⟩,⟨(R u91 Z1375 91),Z5188,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u124 Z2274 124),Z6146,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7642 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4670,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1611 32),Z5386,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2496,(R Z6434 u46 46),Z2496,Z2496⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4853 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z5671 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),Z6821,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,(R Z4021 u78 78),Z304,Z304⟩,⟨(R u32 Z1197 32),Z5107,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2072,Z5862,Z2072,Z2072⟩,⟨(R u57 Z2914 57),(R Z7306 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4384 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨Z2346,Z6226,Z2346,Z2346⟩,⟨(R Z3207 u94 94),(R Z7687 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4751 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1706,Z5411,Z1706,Z1706⟩,⟨Z2585,Z6506,Z2585,Z2585⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1084 30),(R Z4871 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1965,Z5730,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6976,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4134,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),Z5140,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7443 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4474 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1507 30),Z5308,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6294,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u124 Z3296 124),Z7821,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z885,(R Z4772 u78 78),Z885,Z885⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨Z2666,Z6622,Z2666,Z2666⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R Z4795 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z6676 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z4896 u78 78),Z1134,Z1134⟩,⟨(R u111 Z2018 111),(R Z5782 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2847 117),Z7077,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4220,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z5170,Z1329,Z1329⟩,⟨(R u111 Z2222 111),(R Z6100 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3091 124),Z7539,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4574 u106 106),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5365,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2483 111),Z6374,(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4840 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5580,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6767,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z254,(R Z3996 u78 78),Z254,Z254⟩,⟨Z1174,Z5076,Z1174,Z1174⟩,⟨Z2057,Z5830,Z2057,Z2057⟩,⟨Z2899,(R Z7198 u46 46),Z2899,Z2899⟩⟩,⟨⟨(R Z490 u106 106),Z4291,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5200,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2290 u106 106),(R Z6166 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7661,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4686,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5393,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2500,Z6450,Z2500,Z2500⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4858 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),Z5679,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6855 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,(R Z4028 u78 78),Z317,Z317⟩,⟨Z1212,Z5111,Z1212,Z1212⟩,⟨Z2078,Z5958,Z2078,Z2078⟩,⟨(R u57 Z2926 57),(R Z7387 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4393,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5273 u106 106),Z1473,Z1473⟩,⟨Z2388,Z6238,Z2388,Z2388⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7717 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4757 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨Z2611,Z6526,Z2611,Z2611⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1093 30),(R Z4876 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1971,Z5742,Z1971,Z1971⟩,⟨(R u53 Z2807 53),(R Z7008 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4150 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5148 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),(R Z6026 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7473 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,Z4494,Z609,Z609⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5330 u106 106),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u111 Z2438 111),Z6314,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u124 Z3307 124),(R (R Z7845 u46 46) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z897,(R Z4776 u78 78),Z897,Z897⟩,⟨Z1803,Z5540,Z1803,Z1803⟩,⟨Z2678,Z6634,Z2678,Z2678⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z4815 u78 78),Z966,Z966⟩,⟨(R u68 Z1851 68),Z5564,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),(R Z6694 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R Z4903 u78 78),Z1151,Z1151⟩,⟨Z2026,Z5794,Z2026,Z2026⟩,⟨Z2865,(R Z7091 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),Z5176,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2239 u123 123),Z6114,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3095 124),Z7576,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u30 Z669 30),Z4602,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u79 Z1595 79),(R Z5373 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2487 111),(R Z6388 u46 46),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4844 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),(R Z5653 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),(R Z6775 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4008 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,Z5081,Z1179,Z1179⟩,⟨Z2062,Z5842,Z2062,Z2062⟩,⟨Z2904,(R Z7247 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4306,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1394,Z5226,Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u47 47),Z6178,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7669 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4694,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1659,Z5398,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6477 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),Z5701,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,(R Z4042 u78 78),Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z5128 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2082,Z5974,Z2082,Z2082⟩,⟨(R u121 Z2932 121),Z7423,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4400,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1498 u94 94),Z5283,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2398 u78 78),Z6262,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3237 u47 47),(R Z7783 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4761 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨Z2635,Z6578,Z2635,Z2635⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R Z4881 u78 78),Z1108,Z1108⟩,⟨Z1975,(R Z5754 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4168,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5153 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6038,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7479 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4514 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5334,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6330,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3323⟩,⟨⟨Z908,(R Z4780 u78 78),Z908,Z908⟩,⟨Z1814,(R Z5544 u106 106),Z1814,Z1814⟩,⟨(R Z2692 u60 60),(R Z6650 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4819 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6712 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3980 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5062,Z1157,Z1157⟩,⟨Z2038,Z5806,Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R Z7141 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z4260,Z440,Z440⟩,⟨(R u91 Z1368 91),Z5181,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2264,Z6134,Z2264,Z2264⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7634,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4634,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1599 79),(R Z5378 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2491,Z6402,Z2491,Z2491⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R Z5666 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6787,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R (R Z4012 u78 78) u106 106),Z281,Z281⟩,⟨(R u32 Z1184 32),Z5103,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2067,Z5848,Z2067,Z2067⟩,⟨Z2908,Z7298,Z2908,Z2908⟩⟩,⟨⟨(R u91 Z535 91),Z4374,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5231,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u111 Z2325 111),Z6210,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3196,(R Z7677 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4714,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1694 65),Z5403,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z6940,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4047 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),Z5136,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),Z5994,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z7433 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4416,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5290,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u111 Z2430 111),(R Z6278 u46 46),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u124 Z3291 124),(R (R Z7793 u46 46) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z859,(R Z4766 u78 78),Z859,Z859⟩,⟨(R Z1763 u106 106),Z5531,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2660 u123 123),Z6602,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R Z4885 u78 78),Z1121,Z1121⟩,⟨Z1984,(R Z5761 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7056,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4182,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1299 30),Z5159,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2198,Z6054,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R Z7488 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4538,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u30 Z1519 30),Z5339,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2454,(R Z6346 u64 64),Z2454,Z2454⟩,Z3339⟩,⟨⟨Z915,(R Z4787 u78 78),Z915,Z915⟩,⟨Z1818,(R Z5550 u106 106),Z1818,Z1818⟩,⟨Z2699,(R Z6658 u46 46),Z2699,Z2699⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u27 27),(R Z4792 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2710 124),(R Z6671 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z175,Z3876,Z175,Z175⟩,⟨(R Z1127 u94 94),(R Z4892 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2010,(R Z5778 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z7073,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5166,Z1317,Z1317⟩,⟨(R u111 Z2216 111),(R Z6086 u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3013 57),(R Z7518 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4562 u106 106),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 Z1562 32),Z5356,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6366,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4825 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z5576,Z1865,Z1865⟩,⟨(R u117 Z2739 117),Z6739,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z250,(R Z3987 u78 78),Z250,Z250⟩,⟨Z1163,Z5067,Z1163,Z1163⟩,⟨Z2052,Z5822,Z2052,Z2052⟩,⟨Z2894,(R Z7172 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z466,Z4282,Z466,Z466⟩,⟨(R u91 Z1378 91),Z5189,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 Z2278 124),Z6150,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,Z7655,Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4674,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1612 32),Z5388,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2497,Z6442,Z2497,Z2497⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4854 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1919,Z5674,Z1919,Z1919⟩,⟨(R u53 Z2756 53),(R Z6825 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4022 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨Z2073,Z5865,Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R Z7339 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4386,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1450 30),Z5266,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2376,(R Z6230 u64 64),Z2376,Z2376⟩,⟨(R Z3208 u94 94),Z7699,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4752 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨Z2602,Z6510,Z2602,Z2602⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u30 Z1087 30),(R Z4872 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1966,Z5734,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z6978 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4136,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5142,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7457 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z592 68),Z4478,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1508 30),Z5309,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u111 Z2435 111),Z6298,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u124 Z3301 124),(R (R Z7829 u46 46) u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z887,(R Z4773 u78 78),Z887,Z887⟩,⟨Z1788,Z5536,Z1788,Z1788⟩,⟨Z2667,(R Z6626 u64 64),Z2667,Z2667⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3683,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),(R Z4797 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),Z5560,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6682,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R Z4897 u78 78),Z1135,Z1135⟩,⟨(R u111 Z2020 111),(R Z5784 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2848 117),(R Z7078 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4222,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z5171,Z1330,Z1330⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R Z7542 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z663,(R Z4582 u106 106),Z663,Z663⟩,⟨(R u91 Z1592 91),Z5366,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2484 111),Z6378,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4841 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5582,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6768,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z257,(R Z4003 u78 78),Z257,Z257⟩,⟨Z1176,(R Z5078 u106 106),Z1176,Z1176⟩,⟨Z2058,Z5833,Z2058,Z2058⟩,⟨Z2900,(R Z7201 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4295,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5204,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2295,(R Z6168 u64 64),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7663 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4688,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5395,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2506,Z6462,Z2506,Z2506⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u46 46),Z5689,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6870 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4032 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1218,Z5113,Z1218,Z1218⟩,⟨Z2079,Z5962,Z2079,Z2079⟩,⟨(R u57 Z2928 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4395,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,(R Z5276 u106 106),Z1487,Z1487⟩,⟨(R Z2395 u106 106),Z6242,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3233 u64 64),(R Z7719 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4758 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1735,(R Z5522 u106 106),Z1735,Z1735⟩,⟨Z2613,(R Z6530 u64 64),Z2613,Z2613⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1099,(R Z4877 u78 78),Z1099,Z1099⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨(R u53 Z2808 53),(R Z7023 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4154,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5149 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2151,(R Z6028 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2953 57),Z7474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,Z4498,Z619,Z619⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5331,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6318,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R Z3314 u96 96),(R (R Z7851 u46 46) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z899,(R Z4777 u78 78),Z899,Z899⟩,⟨Z1805,Z5541,Z1805,Z1805⟩,⟨Z2679,(R Z6638 u46 46),Z2679,Z2679⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z4816 u78 78) u106 106),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5565,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,Z5057,Z1153,Z1153⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨Z2878,Z7109,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5177,Z1338,Z1338⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R Z7577 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4606,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5374 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u111 Z2488 111),Z6394,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4845 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5654,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4009 u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,Z5082,Z1180,Z1180⟩,⟨Z2064,Z5843,Z2064,Z2064⟩,⟨Z2905,(R (R Z7289 u46 46) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z515 u15 15),Z4308,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5227,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2320 u46 46),Z6182,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4696,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u1 Z1663 1),Z5399,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1950 u46 46),Z5704,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2780 117),Z6902,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R Z4044 u78 78),Z334,Z334⟩,⟨(R Z1230 u96 96),Z5129,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z7425,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4404,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z5284,Z1499,Z1499⟩,⟨(R (R Z2399 u78 78) u106 106),Z6266,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u111 Z3245 111),(R Z7786 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4762 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z5527,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,Z6582,Z2639,Z2639⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z4882 u78 78),Z1114,Z1114⟩,⟨Z1976,(R Z5756 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2818 53),Z7042,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4170,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5156 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6042,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7482 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4520,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5335,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6334 u46 46),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3327⟩,⟨⟨Z911,(R Z4782 u78 78),Z911,Z911⟩,⟨Z1815,(R Z5546 u106 106),Z1815,Z1815⟩,⟨Z2693,(R Z6652 u64 64),Z2693,Z2693⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4820 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z5571,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6732,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,(R Z3982 u78 78),Z225,Z225⟩,⟨Z1158,(R Z5063 u106 106),Z1158,Z1158⟩,⟨Z2044,Z5809,Z2044,Z2044⟩,⟨(R Z2885 u64 64),(R Z7144 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨(R u91 Z1370 91),Z5182,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u60 60),Z6138,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7637,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4642,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5380 u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2493,Z6418,Z2493,Z2493⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4850 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1911 117),(R Z5667 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),Z6788,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z291,(R Z4014 u78 78),Z291,Z291⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨Z2068,Z5849,Z2068,Z2068⟩,⟨Z2909,Z7301,Z2909,Z2909⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4378,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5233,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2328,Z6214,Z2328,Z2328⟩,⟨Z3198,(R Z7678 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),Z4718,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),Z5404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6492 u64 64),Z2576,Z2576⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3800,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R Z4868 u78 78),Z1076,Z1076⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R u117 Z2784 117),(R Z6942 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4048 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1234 u96 96),Z5137,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5294,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6280 u46 46),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3292,(R Z7796 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z864,(R Z4767 u78 78),Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5532 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2661 u123 123),Z6606,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),(R Z4887 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1998 u47 47),(R Z5766 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),Z7062,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4184,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1300 30),Z5160,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2210 u47 47),Z6070,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),Z7501,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z645,Z4546,Z645,Z645⟩,⟨(R u30 Z1520 30),Z5352,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2472,(R Z6348 u64 64),Z2472,Z2472⟩,Z3341⟩,⟨⟨Z916,(R Z4788 u78 78),Z916,Z916⟩,⟨(R u4 Z1822 4),Z5551,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2703 124),(R Z6660 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u27 27),(R Z4793 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R Z6672 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z176 1),Z3877,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),(R Z4893 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 Z2012 111),(R Z5779 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2844 117),Z7074,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5167,Z1322,Z1322⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨(R u124 Z3089 124),Z7520,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z657,(R Z4566 u106 106),Z657,Z657⟩,⟨Z1568,Z5357,Z1568,Z1568⟩,⟨(R u111 Z2481 111),Z6370,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4838 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6744 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,(R Z3988 u78 78),Z251,Z251⟩,⟨Z1164,Z5072,Z1164,Z1164⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,⟨Z2895,Z7191,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),Z4286,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1384 91),Z5192,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u124 Z2285 124),(R Z6154 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4676,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1614 32),Z5389,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,(R Z6446 u64 64),Z2498,Z2498⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4855 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z6828 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4023 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1209,Z5109,Z1209,Z1209⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u57 Z2920 57),(R Z7342 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1453 30),(R Z5268 u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2377,(R Z6232 u64 64),Z2377,Z2377⟩,⟨(R Z3209 u94 94),Z7703,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4754 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1726,Z5414,Z1726,Z1726⟩,⟨Z2607,Z6514,Z2607,Z2607⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R Z4874 u78 78),Z1088,Z1088⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R Z6981 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4142,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5144,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z6014 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z7460 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z595,Z4482,Z595,Z595⟩,⟨(R u30 Z1509 30),Z5328,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6302,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R u124 Z3302 124),(R Z7833 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z890,(R (R Z4774 u78 78) u106 106),Z890,Z890⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨Z2670,(R Z6628 u64 64),Z2670,Z2670⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z958 91),(R Z4798 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1838 4),Z5561,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z6686 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R Z4899 u78 78),Z1137,Z1137⟩,⟨(R u111 Z2021 111),(R Z5785 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2857,Z7080,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),Z4230,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1335 u94 94),Z5172,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u111 Z2226 111),Z6106,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 Z3093 124),Z7567,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4586 u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u79 Z1593 79),Z5369,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2485 111),Z6382,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4842 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),Z5583,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6773,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z264,(R Z4004 u78 78),Z264,Z264⟩,⟨Z1177,Z5079,Z1177,Z1177⟩,⟨Z2059,Z5837,Z2059,Z2059⟩,⟨Z2902,(R Z7234 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4298,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5224,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6170,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7665,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4690,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1623 32),Z5396,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,Z5692,Z1947,Z1947⟩,⟨(R u53 Z2761 53),(R Z6873 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z323,(R Z4034 u78 78),Z323,Z323⟩,⟨Z1221,Z5114,Z1221,Z1221⟩,⟨Z2080,Z5966,Z2080,Z2080⟩,⟨(R u57 Z2929 57),(R Z7397 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u94 94),Z5278,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6246,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7726 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4759 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨Z2623,(R Z6532 u64 64),Z2623,Z2623⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,(R Z4878 u78 78),Z1103,Z1103⟩,⟨Z1973,Z5748,Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z7027 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4158,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5150 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2157 u46 46),Z6030,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7475 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4506,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5332,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6322,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3318⟩,⟨⟨Z901,(R Z4778 u78 78),Z901,Z901⟩,⟨Z1808,(R Z5542 u106 106),Z1808,Z1808⟩,⟨(R Z2690 u60 60),(R Z6640 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4817 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5567,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,Z5059,Z1154,Z1154⟩,⟨Z2032,Z5800,Z2032,Z2032⟩,⟨(R Z2880 u64 64),(R Z7114 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),Z5178,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2243,Z6122,Z2243,Z2243⟩,⟨(R u124 Z3097 124),Z7586,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4614,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 Z1597 91),(R Z5375 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u111 Z2489 111),(R Z6398 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4847 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5662,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6782,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4010 u78 78) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z5084,Z1181,Z1181⟩,⟨Z2065,Z5845,Z2065,Z2065⟩,⟨Z2906,Z7295,Z2906,Z2906⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4310,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1422 91),Z5228,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2322 111),Z6202,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3158,(R Z7674 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4702,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1689 65),Z5401,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z4864 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,(R Z5713 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z6910,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4045 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,Z5130,Z1231,Z1231⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z7428,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5285,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6270,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u111 Z3247 111),(R Z7787 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4763 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5528,Z1761,Z1761⟩,⟨Z2646,Z6594,Z2646,Z2646⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R Z4883 u78 78),Z1115,Z1115⟩,⟨Z1977,(R Z5757 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7048,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4174,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5157,Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6046,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7484 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4522,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u30 Z1517 30),Z5336,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6336 u46 46),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3331⟩,⟨⟨Z913,(R Z4783 u78 78),Z913,Z913⟩,⟨Z1816,(R Z5547 u106 106),Z1816,Z1816⟩,⟨(R u124 Z2694 124),Z6654,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4821 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z5572,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6733,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,(R Z3984 u78 78),Z228,Z228⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨Z2046,Z5812,Z2046,Z2046⟩,⟨Z2890,(R Z7159 u46 46),Z2890,Z2890⟩⟩,⟨⟨Z461,Z4270,Z461,Z461⟩,⟨(R u91 Z1372 91),Z5183,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2267 u60 60),Z6140,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7639 u46 46),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4646,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5381 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2494,Z6422,Z2494,Z2494⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4851 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R Z5668 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z6789 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z302 u15 15),(R Z4016 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1187 32),(R Z5105 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2070,Z5852,Z2070,Z2070⟩,⟨Z2910,Z7302,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z548 4),Z4380,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),Z5234,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2332 111),(R Z6218 u46 46),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3205,(R Z7681 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6498,Z2581,Z2581⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1079,(R Z4869 u78 78),Z1079,Z1079⟩,⟨Z1961,Z5721,Z1961,Z1961⟩,⟨(R u117 Z2785 117),Z6950,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4122,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5138 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6000,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z7438,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4420,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1505 30),Z5297,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u111 Z2432 111),Z6286,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3293,Z7806,Z3293,Z3293⟩⟩,⟨⟨Z879,(R Z4768 u78 78),Z879,Z879⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R Z2663 u123 123),Z6610,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),(R Z4888 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2001 u47 47),(R Z5770 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R Z7064 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4186,Z387,Z387⟩,⟨Z1302,Z5161,Z1302,Z1302⟩,⟨(R Z2212 u47 47),Z6074,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7508 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4550,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,(R Z5353 u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6350,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3351⟩,⟨⟨Z917,(R (R Z4789 u78 78) u106 106),Z917,Z917⟩,⟨(R u4 Z1825 4),Z5552,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2706 124),Z6666,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R Z4794 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6674 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3878,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z4894 u78 78),Z1129,Z1129⟩,⟨(R u111 Z2014 111),(R Z5781 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2845 117),Z7076,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4218,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5168,Z1328,Z1328⟩,⟨(R u111 Z2220 111),(R Z6098 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3090 124),(R Z7538 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4570 u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u91 Z1590 91),Z5362,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2482 111),Z6372,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4839 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z5579,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6764,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z253,(R Z3993 u78 78),Z253,Z253⟩,⟨Z1165,Z5074,Z1165,Z1165⟩,⟨Z2056,Z5828,Z2056,Z2056⟩,⟨Z2896,Z7197,Z2896,Z2896⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4290,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5194,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u124 Z2287 124),Z6162,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7659 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4685,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5390,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2499,(R Z6448 u64 64),Z2499,Z2499⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4857 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1937,Z5676,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R Z6852 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4024 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1211,Z5110,Z1211,Z1211⟩,⟨Z2077,Z5954,Z2077,Z2077⟩,⟨(R u57 Z2921 57),(R Z7384 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4392,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1455 30),(R Z5272 u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2382,Z6234,Z2382,Z2382⟩,⟨Z3211,(R Z7704 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z780 u15 15),(R Z4756 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1729,Z5417,Z1729,Z1729⟩,⟨Z2608,(R Z6518 u46 46),Z2608,Z2608⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1090 30),(R Z4875 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1970,Z5737,Z1970,Z1970⟩,⟨Z2806,(R Z7005 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4146,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5146,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7464 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨(R u30 Z1510 30),Z5329,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6306,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3304,(R (R Z7839 u46 46) u64 64),Z3304,Z3304⟩⟩,⟨⟨Z895,(R Z4775 u78 78),Z895,Z895⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨Z2672,Z6630,Z2672,Z2672⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R Z4814 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1848 68),Z5562,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z6688 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R Z4900 u78 78),Z1146,Z1146⟩,⟨(R u111 Z2023 111),(R Z5788 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2859,Z7087,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),Z5174,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2230,Z6110,Z2230,Z2230⟩,⟨(R u124 Z3094 124),(R Z7574 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u30 Z666 30),Z4590,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1594,Z5371,Z1594,Z1594⟩,⟨(R u111 Z2486 111),(R Z6386 u46 46),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4843 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),Z5586,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z6774,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z270,(R Z4006 u78 78),Z270,Z270⟩,⟨Z1178,Z5080,Z1178,Z1178⟩,⟨Z2060,Z5839,Z2060,Z2060⟩,⟨Z2903,(R Z7237 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z493,Z4299,Z493,Z493⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5225 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6174,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4692,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5397,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1948 u46 46),Z5697,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),(R Z6874 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4036 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1224,Z5127,Z1224,Z1224⟩,⟨Z2081,Z5970,Z2081,Z2081⟩,⟨(R u121 Z2931 121),(R Z7407 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4398,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1496 u94 94),Z5281,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6250,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7775 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z811,(R Z4760 u78 78),Z811,Z811⟩,⟨Z1744,Z5524,Z1744,Z1744⟩,⟨Z2634,Z6570,Z2634,Z2634⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z4879 u78 78),Z1105,Z1105⟩,⟨Z1974,Z5749,Z1974,Z1974⟩,⟨(R u53 Z2810 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5151 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2158 u46 46),Z6034,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7478 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4510,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5333,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6326,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3319⟩,⟨⟨Z903,(R Z4779 u78 78),Z903,Z903⟩,⟨Z1813,(R Z5543 u106 106),Z1813,Z1813⟩,⟨(R Z2691 u60 60),Z6646,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4818 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5568,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6710 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,Z5061,Z1156,Z1156⟩,⟨Z2033,Z5802,Z2033,Z2033⟩,⟨(R Z2881 u64 64),(R Z7117 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,Z4258,Z436,Z436⟩,⟨(R Z1340 u94 94),Z5179,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨(R u124 Z3098 124),(R Z7601 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4630,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5376 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u111 Z2490 111),(R Z6400 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4848 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5663 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6784,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4011 u78 78) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5087,Z1182,Z1182⟩,⟨Z2066,Z5846,Z2066,Z2066⟩,⟨Z2907,Z7296,Z2907,Z2907⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4311,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5229,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u111 Z2323 111),Z6206,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7676,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4704,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1692 65),Z5402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3794,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,(R Z5716 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2782 117),Z6934,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4046 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1232 u96 96),Z5131,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),(R Z7430 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5288,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u111 Z2428 111),Z6274,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3259 u123 123),(R Z7790 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4764 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z5530,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R Z6600 u64 64),Z2649,Z2649⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z4884 u78 78),Z1118,Z1118⟩,⟨Z1981,(R Z5759 u106 106),Z1981,Z1981⟩,⟨(R u53 Z2821 53),Z7053,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4175,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1294 30),Z5158,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7485 u46 46) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4532,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u30 Z1518 30),Z5338,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u111 Z2448 111),Z6342,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3337⟩,⟨⟨Z914,(R Z4785 u78 78),Z914,Z914⟩,⟨Z1817,(R Z5549 u106 106),Z1817,Z1817⟩,⟨(R u124 Z2697 124),(R Z6657 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4822 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z5573,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6734,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,(R Z3985 u78 78),Z248,Z248⟩,⟨Z1161,Z5065,Z1161,Z1161⟩,⟨Z2047,Z5819,Z2047,Z2047⟩,⟨Z2892,(R Z7162 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z462,(R Z4274 u106 106),Z462,Z462⟩,⟨(R u91 Z1373 91),Z5186,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u60 60),Z6142,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7641,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4666,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5383,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2495,Z6426,Z2495,Z2495⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4852 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R Z6805 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4020 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1191 32),Z5106,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2071,Z5856,Z2071,Z2071⟩,⟨Z2911,(R Z7303 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z551 4),(R Z4382 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),(R Z5248 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2334 111),(R Z6220 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3206 u94 94),(R (R Z7684 u46 46) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u32 Z772 32),Z4732,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1703 65),Z5407,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R Z4870 u78 78),Z1082,Z1082⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R u117 Z2786 117),(R Z6967 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5139,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7440 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4470,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1506 30),Z5303,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u111 Z2433 111),(R Z6290 u64 64),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u124 Z3295 124),(R (R Z7814 u46 46) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z882,(R Z4770 u78 78),Z882,Z882⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨(R Z2665 u123 123),(R Z6614 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z4889 u78 78),Z1125,Z1125⟩,⟨(R u111 Z2005 111),(R Z5772 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2835 117),Z7070,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1305 30),Z5164,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z7510,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R Z4554 u106 106),Z653,Z653⟩,⟨(R u32 Z1555 32),Z5354,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6354,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3352⟩,⟨⟨(R Z938 u27 27),(R Z4790 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),Z5553,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2707 124),(R Z6669 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32011 ok32011)
