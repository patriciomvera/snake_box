import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s30062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 125353386082400) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1022438071222370318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 8191201127926667378710) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1384593) (lf 3424615) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 117654187327516) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 1022435873809694758) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 1153022671488221232) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 810734803271188510) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579221) (lf 1135001672419639340) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184308420) (lf 7674485122781442850828) (lf 134155184308420) (lf 134155184308420)) (node (lf 8523800663) (lf 1153043564893814872) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 14362083414) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364418639) (lf 7674593210272011567118) (lf 69825364418639) (lf 69825364418639)) (lf 1148553160883421374))) (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 837756396002066460) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022438071625023508) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 846773490995822618) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 909820592747806859) (lf 3449251) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 9150359766565317345310) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 1022425979412856888) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906513073) (lf 1153049059767681072) (lf 15906513073) (lf 15906513073))) (node (node (lf 810731505810817156) (lf 1116979577932939294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 8486466139891008454702) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 140746883809292) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466033208)) (node (node (lf 52228882882575) (lf 1106016) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399665325) (lf 138555109113976) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018385) (lf 8117459183229922230286) (lf 53332690018385) (lf 53332690018385)) (lf 3178765))) (node (node (node (lf 565253) (lf 3457357) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1144008871808172060) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1044959918186889238) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 140751447654426) (lf 1958059) (lf 1958059))) (node (node (lf 81605370651179753903570950) (lf 3539327) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 138549069316126) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 1022424880303865918) (lf 122609439662223) (lf 122609439662223)) (node (lf 811091) (lf 1153030368875036732) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 5972893719) (lf 5972893719)) (node (lf 12819259543) (lf 927840485727911988) (lf 12819259543) (lf 12819259543)) (node (lf 12691792317210438467608) (lf 7231979437793722482700) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445854497302006923448)) (node (node (lf 1297053187236364304) (lf 927853682350473292) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 17114325179) (lf 1135033558256894048) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 140747420680212) (lf 64328208785445) (lf 64328208785445)) (lf 3326229))) (node (node (node (lf 335889) (lf 3277145) (lf 335889) (lf 335889)) (node (lf 6862972516324592599178) (lf 13690830876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1022418281489170468) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 6789194543922755797030) (lf 16980484325) (lf 16980484325))) (node (node (lf 139277) (lf 112159246352412) (lf 139277) (lf 139277)) (node (lf 11879686289) (lf 1144001175227203614) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 1022438075651555408) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 1153030369411907652) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845128286226) (lf 12080021509) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11511308765289616048152) (lf 963872581281824826) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057741) (lf 675618011176157198) (lf 68725987057741) (lf 68725987057741)) (lf 1153060609204256988)) (node (node (lf 55528894275619) (lf 1117005966212005966) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953832472922519257092) (lf 1022435872064864268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 1153035863748902932) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522851)))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 139646903238752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 1022399588717477908) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 1153025968278323222) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646761) (lf 3309929) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 125351037239324) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 1022420481317765168) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 1153024870511509552) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 10604290078) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 112161863598126) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184144532) (lf 8117234002149041668108) (lf 134155184144532) (lf 134155184144532)) (lf 16712130775)) (node (node (lf 2080563215) (lf 963872583764852794) (lf 2080563215) (lf 2080563215)) (node (lf 104466155454634) (lf 138552827412566) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967038159) (lf 1153018271159943182) (lf 14967038159) (lf 14967038159)) (lf 141304291885304))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 86867861291036) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 124804636295190) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 140749299908634) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 6862999530218191224862) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 1044959920468590648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248690353) (lf 8117540271112959230008) (lf 17248690353) (lf 17248690353))) (node (node (lf 10256777027746147745798) (lf 1144001175697211422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 1144009971320225838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1153011673955860492) (lf 122609976533143) (lf 122609976533143)) (lf 136905775456473)) (node (node (lf 122608365592719) (lf 15436128358) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916332548268) (lf 963882476886474828) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321745) (lf 8191291195521168441358) (lf 6510321745) (lf 6510321745)) (lf 3293453))) (node (node (node (lf 1613957) (lf 3408207) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 12080021532) (lf 3959791659) (lf 3959791659)) (node (lf 1679563) (lf 124806381305882) (lf 1679563) (lf 1679563)) (node (lf 1071986468854513834) (lf 140753058463770) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 113810124955787) (lf 86870344319004) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 9298077834343338311710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1022435875822960708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 1153035866433257532) (lf 2007267) (lf 2007267))) (node (node (lf 466969) (lf 1144008872278605868) (lf 466969) (lf 466969)) (node (lf 16577454231) (lf 1035926877187604532) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 8117504218126684389388) (lf 14564384969) (lf 14564384969)) (lf 1007675)) (node (node (lf 1297089471254298640) (lf 1035940073407561804) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 17114325167) (lf 1022398488668962828) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132933) (lf 6789149498030877360148) (lf 130307766132933) (lf 130307766132933)) (lf 3277079))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 15301640220) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 1022425978070679588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 8560118003799113007142) (lf 16980484269) (lf 16980484269))) (node (node (lf 663569) (lf 9060483100) (lf 663569) (lf 663569)) (node (lf 3557187619) (lf 9372062969021915398174) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1022439175700070488) (lf 14027432081) (lf 14027432081)) (node (lf 16712114357) (lf 1153040265016705092) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946378253) (lf 918833289090400308) (lf 1946378253) (lf 1946378253)) (node (lf 16711622825) (lf 117661435084876) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441746460) (lf 8191029986742780477454) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 117656670437462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 140752723214348) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 846759197344481302) (lf 128108608413863) (lf 128108608413863)) (lf 3260709)))) (node (node (node (node (lf 286731) (lf 3178809) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 1117018059967332359) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 1022413882368851988) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 8117540252421261557782) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 1035953265466703900) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1022435874480783408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927409) (lf 1153030368069730352) (lf 16040927409) (lf 16040927409))) (node (node (lf 83417800140907063963435012) (lf 918821194462494750) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 136351119769646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775721031) (lf 8117243009348296425484) (lf 52232775721031) (lf 52232775721031)) (lf 2089207)) (node (node (lf 6375596047) (lf 13691297868) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860085) (lf 16643981408) (lf 68723570860085) (lf 68723570860085)) (node (lf 14966972575) (lf 8117414147233648443406) (lf 14966972575) (lf 14966972575)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1134993975837704220) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1022420479572934678) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 936852081955274778) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 3506557) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 837756398552432670) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945543) (lf 1022425979681292348) (lf 122609573945543) (lf 122609573945543)) (node (lf 1153052362329948336) (lf 8117423179721670639676) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 118208171532435) (lf 837764097616855084) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416606375) (lf 113261777895476) (lf 12416606375) (lf 12416606375)) (node (lf 999917878962077846) (lf 8117360102938608271372) (lf 999917878962077846) (lf 999917878962077846)) (lf 141303956185305)) (node (node (lf 122058542669966) (lf 16644104312) (lf 122058542669966) (lf 122058542669966)) (node (lf 138551150149804) (lf 963883576398102606) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 1153042460416114702) (lf 827491) (lf 827491)) (lf 3244303))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1026919677798285340) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 124807857881114) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1153018272636338212) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 98964972404764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 9150512888952648220702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 140752723673156) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8191345264005464424508) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 918829990555516974) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270038) (lf 113262180548666) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117012018962432152) (lf 8191345237617185357836) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 14020088513050675216444)) (node (node (lf 2886000675) (lf 1144026464464650316) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1022408384273760268) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 7010609506107596963860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163))) (node (node (node (lf 1253511) (lf 3473761) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 17046683676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1044959919126413348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 8191201136722760400934) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 126452897726492) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 837764095133827116) (lf 12148170915) (lf 12148170915)) (node (lf 14832836757) (lf 1044959922884509788) (lf 14832836757) (lf 14832836757)) (node (lf 2007269) (lf 8191327260602071187536) (lf 2007269) (lf 2007269))) (node (node (lf 51129237069837) (lf 98964972765236) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638710399003) (lf 138552156323916) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 891790796242763790) (lf 16980353229) (lf 16980353229)) (lf 14093884496544365527102)) (node (node (lf 125906229436579) (lf 1035945570965700694) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 1022407284896333838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 999881586956779542) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1135043454465704056) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1022424877485293588) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 990882084149297178) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3473779) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1144040757645852700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784587) (lf 140752723509296) (lf 52232238784587) (lf 52232238784587)) (node (lf 17248919785) (lf 8117540266714912718896) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190675) (lf 86867861291013) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 7896134300734210031662) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 846753699786342412) (lf 52232641372183) (lf 52232641372183)) (lf 2039929)) (node (node (lf 52228882915351) (lf 14362001413) (lf 52228882915351) (lf 52228882915351)) (node (lf 33538661785629) (lf 139653278580836) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 1153025967741452302) (lf 140202699579551) (lf 140202699579551)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 94564442800156) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1022431474689376278) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 140750105313306) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 10603986974) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945487) (lf 1044959920737026108) (lf 122609573945487) (lf 122609573945487)) (node (lf 958563) (lf 7969876248729490063420) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 927836090164428844) (lf 1253401) (lf 1253401)) (node (lf 16577454265) (lf 136351522422836) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 7674692288364302270476) (lf 1777753) (lf 1777753)) (lf 9445854497302812360920)) (node (node (lf 6509813785) (lf 17046683653) (lf 6509813785) (lf 6509813785)) (node (lf 69823216705567) (lf 1035945568885276758) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859779) (lf 846758097832853524) (lf 1859779) (lf 1859779)) (lf 3195157))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1144013269854748700) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688581) (lf 127558583386138) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941733) (lf 1153024869706203172) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 229381) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 9371909846634584522782) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 1022439174492110918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 1153049060572987452) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1026916381478387758) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (node (lf 14899970250) (lf 6936642382528994508814) (lf 14899970250) (lf 14899970250)) (lf 141304224653501)) (node (node (lf 12013838499) (lf 113258758144078) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1022421578413490188) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1153024868632461332) (lf 1892455) (lf 1892455)) (lf 3211553))) (node (node (node (lf 1253509) (lf 3424613) (lf 1253509) (lf 1253509)) (node (lf 103915728511147) (lf 1144026463994478620) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1022420480646676518) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7969930279830390702118) (lf 7449731119) (lf 7449731119))) (node (node (lf 936845489248256140) (lf 139646903238684) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466515) (lf 138550008840236) (lf 1466515) (lf 1466515)) (node (lf 16443482309) (lf 140752723886174) (lf 16443482309) (lf 16443482309)) (node (lf 8523817079) (lf 1153042464845299792) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093878285) (lf 1116991672560844852) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550600218) (lf 126457662455886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001951) (lf 7305649321597894688782) (lf 53332690001951) (lf 53332690001951)) (lf 141304358756543)) (node (node (lf 8412490009117514285188) (lf 1144031962022789206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 1022425976594284558) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 8117396137233185439766) (lf 57731273498697) (lf 57731273498697)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 126452763508832) (lf 56628003266595) (lf 56628003266595)) (node (lf 113812943986883) (lf 1022439170734014478) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282196222757367775272) (lf 1153024868766679062) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1646737) (lf 3457383) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 1035945568885194780) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1044959919260631078) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 7010609521500759752752) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422740499) (lf 810734803405406238) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286629) (lf 1144008871808598060) (lf 33538930286629) (lf 33538930286629)) (node (lf 120960776175764) (lf 1152999579327774732) (lf 120960776175764) (lf 120960776175764)) (node (lf 7986798679) (lf 1153043565162250332) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595983) (lf 12483338298) (lf 2080595983) (lf 2080595983)) (node (lf 104466222637234) (lf 125358687682646) (lf 104466222637234) (lf 104466222637234)) (node (lf 52232641437727) (lf 1153012773601722382) (lf 52232641437727) (lf 52232641437727)) (lf 17249067261))) (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 10603446300) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022439171136667668) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 936845484885409818) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 95668115193886) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 1022431476971077688) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248886993) (lf 1153024871048380472) (lf 17248886993) (lf 17248886993))) (node (node (lf 1237015) (lf 1116979578067157022) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1026916379263762478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 6936714439023520940044) (lf 119311441649815) (lf 119311441649815)) (lf 141303956300009)) (node (node (lf 105014031999119) (lf 15301640197) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 139654620758136) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338137) (lf 1153030365788028942) (lf 6510338137) (lf 6510338137)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3490125) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 11677319196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 140752723296278) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 140751984590874) (lf 1859787) (lf 1859787))) (node (node (lf 96216999387275) (lf 95666437472263) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1022431477373730878) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 7969930291925018607676) (lf 811059) (lf 811059))) (node (node (lf 204821) (lf 1035922481221517356) (lf 204821) (lf 204821)) (node (lf 12013854871) (lf 8486430114392524308532) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 8117423153333391573004) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9445854496202495295672)) (node (node (lf 10625756948515482959888) (lf 927853682484691020) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 105015911243935) (lf 1144040757645852768) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 6936714443421567451156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162391))) (node (node (node (lf 598033) (lf 3293529) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 13825064988) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1022420480512458788) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 6936768496512700645414) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 113258757996572) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 8486529181489698734110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448521) (lf 1022439175163199568) (lf 14027448521) (lf 14027448521)) (node (lf 16980582645) (lf 7969930296323065118788) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286218) (lf 12080685108) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1405189058262794264) (lf 1135009369001033786) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555702301) (lf 6936651389728249266190) (lf 53332555702301) (lf 53332555702301)) (lf 1153060609204256956)) (node (node (lf 55528357437477) (lf 1135020364721520718) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 1022438071088152588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 1153040261795479572) (lf 131407277777095) (lf 131407277777095)) (lf 3178789)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 10847144907794660253702) (lf 139647037456480) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 124804502077460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 7674728322658879438870) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 126450683084828) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 1022424879364341808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1153025970023153712) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 10603446279) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 113261375242286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 8191020978444014092300) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 4228112407) (lf 102263641866298) (lf 4228112407) (lf 4228112407)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7305739393590442262542) (lf 17114587351) (lf 17114587351)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 1026907583170199580) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022407285433204758) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 990893079265738778) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 98966650126366) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 140752723574840) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153052362330144976) (lf 1153040264211398712) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10256777031044749778950) (lf 1144001175831429150) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9002857884217955877012) (lf 102266661453876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 1153012773467504652) (lf 135804653068439) (lf 135804653068439)) (lf 141303956283625)) (node (node (lf 104464276177038) (lf 16643981317) (lf 104464276177038) (lf 104464276177038)) (node (lf 1135011022429913260) (lf 1026932871938179148) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510288977) (lf 8117540248023215046670) (lf 6510288977) (lf 6510288977)) (lf 3326221))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 3154468899) (lf 918833285130780700) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 124806918242330) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153012775078117412) (lf 1941613) (lf 1941613))) (node (node (lf 113811198828687) (lf 86870478536732) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 7896134291938117009438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 1022438074846249028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 8117540273311982485564) (lf 2007219) (lf 2007219))) (node (node (lf 729113) (lf 810743599364210734) (lf 729113) (lf 729113)) (node (lf 16577257623) (lf 1135006070466150452) (lf 16577257623) (lf 16577257623)) (node (lf 16711885015) (lf 1153035863212032012) (lf 16711885015) (lf 16711885015)) (lf 2072701)) (node (node (lf 1297089471120080912) (lf 1035940073541779532) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 17114325151) (lf 1022399588180606988) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 6936768486617095995412) (lf 130307766132901) (lf 130307766132901)) (lf 3293463))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 15435874332) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344237589254090412032012) (lf 1022431475628900388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 1153022670817132582) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 125351036682247) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 783720899605282860) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 1044959922616074328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 8191327255104513048646) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878299) (lf 927840488210939956) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 13690994764) (lf 16711622809) (lf 16711622809)) (node (lf 1810637) (lf 1153003977508569102) (lf 1810637) (lf 1810637)) (lf 14093884496544902529118)) (node (node (lf 88255274378863047984037892) (lf 117656804655190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758963909) (lf 1022398488803180558) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 855766396733440022) (lf 135805189808295) (lf 135805189808295)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3211577) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1144039658604183652) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 1022418280415428628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 1153040261929697302) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 1117018059967332380) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 1022438073504071728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 7969930285327948841008) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182728842672787832836) (lf 927828393583034398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 138550143057966) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 1153003977374351372) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 6375858207) (lf 13825064965) (lf 6375858207) (lf 6375858207)) (node (lf 33539064438813) (lf 16912449632) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114587295) (lf 8191201123528620867598) (lf 17114587295) (lf 17114587295)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 1144001175226662940) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1022421579084578838) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 972880879511109658) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3539325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 112160789856286) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 1022431477239513148) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153052362061512880) (lf 8560145037491505184828) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14429642899) (lf 11543085061) (lf 14429642899) (lf 14429642899)) (node (lf 12416606359) (lf 117659824472116) (lf 12416606359) (lf 12416606359)) (node (lf 1108007568621101206) (lf 1153018271025725452) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 141303956185273)) (node (node (lf 999903581552427150) (lf 16912449541) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 9371909873022863589454) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1153049057485979662) (lf 843875) (lf 843875)) (lf 3260687))) (node (node (node (lf 581639) (lf 3260753) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 1035926877187244060) (lf 12550774955) (lf 12550774955)) (node (lf 1663171) (lf 124808529051674) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 6936804524210208047140) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574581174406) (lf 98959536390151) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 9371873817837565493278) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1022431477910601798) (lf 53331750412365) (lf 53331750412365)) (node (lf 135256306630834) (lf 8560280145480326545468) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 14563877015) (lf 927837189810274350) (lf 14563877015) (lf 14563877015)) (node (lf 1107986675349635222) (lf 117660227125306) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967087307) (lf 1153042460281896972) (lf 14967087307) (lf 14967087307)) (lf 14020088513050138345532)) (node (node (lf 87650737709102135901454371) (lf 963883578881130574) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1022413881831981068) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7674692292762348781588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315))) (node (node (node (lf 1384583) (lf 3490145) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 112156629106716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 140752723410980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 1153024869840420902) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 136348368306204) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 140752253116508) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 8560262142076933308496) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 1026919680013271092) (lf 1946329101) (lf 1946329101)) (node (lf 34638576050203) (lf 139651667968076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 999877188910268430) (lf 1826911) (lf 1826911)) (lf 115457101795695841518534718)) (node (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 140747554897942) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1022425976996937748) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 140748494503962) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 1144050653250650140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 140749300523056) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906709681) (lf 1153040263674527792) (lf 15906709681) (lf 15906709681))) (node (node (lf 10268876947) (lf 86870344859678) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447573) (lf 927837187193028654) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 972854491231764492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 66527500640313)) (node (node (lf 34636696870927) (lf 14362001415) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 136354877866086) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699514015) (lf 7674728318260832927758) (lf 140202699514015) (lf 140202699514015)) (lf 3260681))) (node (node (node (lf 106501) (lf 3260743) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1035922479140667420) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1022435872735952918) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 990896377800671258) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 125354929586206) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 140750105632828) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 8117450201319434911804) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 963864887183458348) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 138550545711156) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348809) (lf 7969840193544191967244) (lf 53332287348809) (lf 53332287348809)) (lf 9445854497302812360888)) (node (node (lf 6509813777) (lf 17046741118) (lf 6509813777) (lf 6509813777)) (node (lf 69823216607263) (lf 1144031961552781398) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 936830091722440724) (lf 1859747) (lf 1859747)) (lf 3227925))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 12482723868) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 17181728794) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 1153025969217847332) (lf 2072813) (lf 2072813))) (node (node (lf 139279) (lf 1089564) (lf 139279) (lf 139279)) (node (lf 11879702697) (lf 1026907583170740254) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632502292496) (lf 1044959921408114758) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121131061) (lf 8117459209618201296958) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1035923580867362862) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (node (lf 1802442) (lf 7305577264003856629774) (lf 1802442) (lf 1802442)) (lf 141304224522429)) (node (node (lf 12013887651) (lf 1026933973664432206) (lf 12013887651) (lf 12013887651)) (node (lf 1017924579749298371) (lf 1022424876948422668) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 57731273252903) (lf 1153029266679037972) (lf 57731273252903) (lf 57731273252903)) (lf 3244321))) (node (node (node (lf 1384581) (lf 3457381) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 113256140750876) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1022424878693253158) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 8117504232420335550502) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 139647037456412) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 140753059471464) (lf 14832672917) (lf 14832672917)) (node (lf 8121147495) (lf 1153043564356943952) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241361933) (lf 1116991671687872519) (lf 6241361933) (lf 6241361933)) (node (lf 94905178115550791936065562) (lf 136353267253326) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701903) (lf 8560027918612425900046) (lf 69825498701903) (lf 69825498701903)) (lf 1153061708850118878)) (node (node (lf 8412526037914533249156) (lf 1144031962157006934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 936826794463068174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 1153022669743390742) (lf 57731273498665) (lf 57731273498665)) (lf 3375405))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 10846892702916925472774) (lf 138547391594592) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118210990497987) (lf 1044959917650018318) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757233557544) (lf 8117423158830949711894) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1384601) (lf 3211625) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 1117010363385823260) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 140752723427366) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 8117414165925346115632) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 837756401169678366) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286613) (lf 810743596881182766) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155184308372) (lf 666609712409772044) (lf 134155184308372) (lf 134155184308372)) (lf 17114800375)) (node (node (lf 4228112411) (lf 12483354682) (lf 4228112411) (lf 4228112411)) (node (lf 104466222637226) (lf 126458199326806) (lf 104466222637226) (lf 104466222637226)) (node (lf 69825364418591) (lf 6936768483318561112078) (lf 69825364418591) (lf 69825364418591)) (lf 17249067257))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 918821190502694940) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1044959918052671508) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 972874282441244698) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 783713203023888414) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1022435875017654328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886961) (lf 8117504242315940200504) (lf 17248886961) (lf 17248886961))) (node (node (lf 10256524826167014998022) (lf 1134993976442454046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002857885867424759972) (lf 1035923578652721198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 7231862344203410636812) (lf 135804250415255) (lf 135804250415255)) (lf 141303956299993)) (node (node (lf 122606218043535) (lf 15301910628) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 139654889193596) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 7969930266636251168782) (lf 6510338129) (lf 6510338129)) (lf 3244301))) (node (node (node (lf 1220741) (lf 3539277) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 95663954444316) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 124805575901210) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 140752253059098) (lf 1859755) (lf 1859755))) (node (node (lf 113809185431691) (lf 1105925) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458745999) (lf 918821191845249054) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 1022425980218163268) (lf 131406606491791) (lf 131406606491791)) (node (lf 111830139851395718072385586) (lf 8117504244514963456060) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 1116987274514333740) (lf 3825410069) (lf 3825410069)) (node (lf 12819161239) (lf 963869282746941492) (lf 12819161239) (lf 12819161239)) (node (lf 103972048137830297584074776) (lf 7969876222341210996748) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1024123)) (node (node (lf 1297089471254331416) (lf 112159112298572) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140200551866543) (lf 1144052852273938528) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 7231862348601457147924) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211543))) (node (node (node (lf 335897) (lf 3342681) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 14362001436) (lf 33538393350181) (lf 33538393350181)) (node (lf 59929625468997) (lf 1022421580024102948) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676909) (lf 8560081975002093977638) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 117656804573212) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9150620975343705309214) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1044959922079203408) (lf 14027448465) (lf 14027448465)) (node (lf 16712114405) (lf 8560226106682844512324) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404224881745549475850) (lf 12080701492) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11511308765289616048152) (lf 1144016568389992506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057693) (lf 7010438366023221690382) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609204125884)) (node (node (lf 55528894308389) (lf 1144027563976278094) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 1022439170599796748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 1153042460818767892) (lf 131407277777063) (lf 131407277777063)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 1035953267547095140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 1022407285298987028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 8117504223624242528278) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 136347495694364) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1022425978875985968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 7969876242132420296752) (lf 16040714415) (lf 16040714415))) (node (node (lf 97866602414227) (lf 10604306462) (lf 97866602414227) (lf 97866602414227)) (node (lf 93091568025198314593337364) (lf 117659421818926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721043) (lf 1153002877862707212) (lf 52232775721043) (lf 52232775721043)) (lf 17114783975)) (node (node (lf 6375596055) (lf 1026922978548154426) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504365) (lf 15301640288) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967038111) (lf 1153022669206519822) (lf 14967038111) (lf 14967038111)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1035914782559158300) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1022408384944848918) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 140749836845082) (lf 909355) (lf 909355))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 8412526032412612132894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022421581634715708) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153052362330144944) (lf 7674701321951836094524) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671562903) (lf 783720902088310828) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424645268) (lf 837768493180338228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 7674638245168773726220) (lf 135804116066455) (lf 135804116066455)) (lf 141303956283577)) (node (node (lf 122056462221454) (lf 16644087928) (lf 122056462221454) (lf 122056462221454)) (node (lf 138551150198964) (lf 1035940071327137868) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738600517712) (lf 1153040261392826382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383))) (node (node (node (lf 122887) (lf 3178833) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 927840484519739420) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 124807186710554) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 6789194542823244169252) (lf 8389501029) (lf 8389501029))) (node (node (lf 6420178585566483398790) (lf 94566925828124) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 927828391100006430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1022439174357893188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 8191327249606954909756) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 837765197128482862) (lf 5973155865) (lf 5973155865)) (node (lf 855785096216887446) (lf 1144013269855109172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885001) (lf 8117540246923703418892) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675347548)) (node (node (lf 1335331) (lf 1117004866700378188) (lf 1335331) (lf 1335331)) (node (lf 140200551768223) (lf 124803965206540) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644005) (lf 1153018271562596372) (lf 134705812644005) (lf 134705812644005)) (lf 3326231))) (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 16643981340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 1022435873675477028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 7010609516003201613862) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 125353386082332) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 98967589650476) (lf 1482931) (lf 1482931)) (node (lf 14832836805) (lf 140752723837016) (lf 14832836805) (lf 14832836805)) (node (lf 2072821) (lf 8191345269503022563398) (lf 2072821) (lf 2072821))) (node (node (lf 6241361947) (lf 927840488345157684) (lf 6241361947) (lf 6241361947)) (node (lf 1116994424494424216) (lf 126457528238156) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 2072797) (lf 846754799297970190) (lf 2072797) (lf 2072797)) (lf 14093884496544902529086)) (node (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 1022399588314824718) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 891795194289274902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3227961) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1144039658738401380) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1022420479438716948) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1153042460952985622) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033385995) (lf 3359091) (lf 5033385995) (lf 5033385995)) (node (lf 6936768500368374268044) (lf 1144039658134208540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 1044959919931719728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936113) (lf 8117504237917893689392) (lf 17248936113) (lf 17248936113))) (node (node (lf 10182836929063844724740) (lf 927828393717252126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 139649654702126) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 792710503452590092) (lf 48934106488855) (lf 48934106488855)) (lf 2023655)) (node (node (lf 17044242358287) (lf 13825515598) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 17046683744) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 1153024868229808142) (lf 140202699579599) (lf 140202699579599)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 11543085084) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1022424877619511318) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 990895278289027098) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 113260301500446) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1022435875286089788) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153051262549885104) (lf 1153025970828460092) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14429708439) (lf 11543814188) (lf 14429708439) (lf 14429708439)) (node (lf 12819308711) (lf 12080382004) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270018969750) (lf 8117396131735627300876) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141303956054201)) (node (node (lf 999903581552427150) (lf 16912523388) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576082975) (lf 1035941170838765646) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876195) (lf 7010438369321756573716) (lf 1876195) (lf 1876195)) (lf 3326223))) (node (node (node (lf 1171591) (lf 3293521) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 1116991671687872540) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 124809065988122) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 8560118002699601379364) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574514024582) (lf 98965106622492) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369121227842846736) (lf 963857188119035934) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53331750412361) (lf 1022435875957178438) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1153042463503122492) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 963865986695086126) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 12483035194) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14899970250) (lf 1153043559793541132) (lf 14899970250) (lf 14899970250)) (lf 114852565098911132447113276)) (node (node (lf 11208532131) (lf 963883579015348302) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 1022418279878557708) (lf 5570650179) (lf 5570650179)) (node (lf 9003056068993060733092) (lf 7969840197942238478356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083))) (node (node (node (lf 1646727) (lf 3514795) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 1026932871938015260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301387) (lf 1022413883576811558) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 1153025969352065062) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 136348502523932) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 11543511084) (lf 1532083) (lf 1532083)) (node (lf 14564237461) (lf 140752723869788) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 1153040265822011472) (lf 2007221) (lf 2007221))) (node (node (lf 4093878293) (lf 1026919677798285319) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 140747018027022) (lf 53332690001999) (lf 53332690001999)) (lf 141304358953183)) (node (node (lf 125906229502117) (lf 1117010364258517078) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1022418280012775438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7305658333195195957270) (lf 1908841) (lf 1908841)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1022431474555158548) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 828753594659684378) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1022420481854636088) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248919761) (lf 1153042462697816112) (lf 17248919761) (lf 17248919761))) (node (node (lf 12147925139) (lf 1026907585385365534) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 8486430111093989425198) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 990868890009681932) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164312)) (node (node (lf 52228882915343) (lf 786437) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 138553901154406) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915261587614) (lf 1153029266276384782) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3293449))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1116987273641295900) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022438071759241238) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 999903577189629978) (lf 1958115) (lf 1958115))) (node (node (lf 43433863667727) (lf 3473791) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 126454441230366) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 140752723607612) (lf 122609439694991) (lf 122609439694991)) (node (lf 974947) (lf 1153029269363392572) (lf 974947) (lf 974947))) (node (node (lf 204823) (lf 94566926254124) (lf 204823) (lf 204823)) (node (lf 16577405095) (lf 139650057355316) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769431) (lf 8117414146134136815628) (lf 66526963769431) (lf 66526963769431)) (lf 9445854497302812229816)) (node (node (lf 6509797401) (lf 17046683655) (lf 6509797401) (lf 6509797401)) (node (lf 12819325103) (lf 1035953265466703968) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 990873288056193044) (lf 1876069) (lf 1876069)) (lf 3277077))) (node (node (node (lf 139271) (lf 3211609) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 102261024309276) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688525) (lf 1022408385884373028) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941709) (lf 1153035864822644772) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 229383) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 1035914782559698974) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502259728) (lf 140752723689542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566565) (lf 8117540274411494113342) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437539397651) (lf 1116988374025961518) (lf 32437539397651) (lf 32437539397651)) (node (lf 1405154423310975000) (lf 138550948364346) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1818826) (lf 8191020979543525720078) (lf 1818826) (lf 1818826)) (lf 139104664395965)) (node (node (lf 8338730055520019054755) (lf 1035941172919189582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8191246162823429537812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277089))) (node (node (node (lf 1646725) (lf 3506533) (lf 1646725) (lf 1646725)) (node (lf 103915460059301) (lf 1035941170838618140) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 1022425978204897318) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 8117540261217354580006) (lf 2089199) (lf 2089199))) (node (node (lf 1543675923) (lf 774706006252159006) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 918828888426643500) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 6051171644292049518604) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 8191345279398627213400) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241624093) (lf 1135006071070359604) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559987) (lf 138552290541646) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332689936415) (lf 1153011674090078222) (lf 53332689936415) (lf 53332689936415)) (lf 1153061708850118846)) (node (node (lf 8412526040113556504708) (lf 125351037239301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1022431474152505358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 7010609507207108591638) (lf 66527500754985) (lf 66527500754985)) (lf 3440941))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 138547525812320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 140752723230734) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257893) (lf 8191210135125922136086) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646745) (lf 3228009) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 1144031961552699420) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1022418282294476848) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 8191201142220318539824) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 10603446277) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915709076) (lf 6936642381429482881036) (lf 134154915709076) (lf 134154915709076)) (lf 16712130791)) (node (node (lf 6375596059) (lf 927843786880041018) (lf 6375596059) (lf 6375596059)) (node (lf 103366643826858) (lf 136353804124246) (lf 103366643826858) (lf 103366643826858)) (node (lf 69825364353055) (lf 7674638246268285353998) (lf 69825364353055) (lf 69825364353055)) (lf 17249050873))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 927828389891653660) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 140752723279892) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 990888681219162138) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 9150368773764572102686) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1022438074040942648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 1153035866164822072) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517438318590189256710) (lf 1134993976576671774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 1135002771931267118) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 7969732107153134878732) (lf 135804653068487) (lf 135804653068487)) (lf 141303956299961)) (node (node (lf 122608365592727) (lf 15435874309) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 927853679867445324) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321753) (lf 8117504219226196017166) (lf 6510321753) (lf 6510321753)) (lf 3260685))) (node (node (node (lf 1351813) (lf 3359055) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 837768490630152220) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 124805710135322) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 140752387293210) (lf 1663147) (lf 1663147))) (node (node (lf 96217938927759) (lf 1089543) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 9150503881753393463326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297862) (lf 1022431477776384068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 8191291220809935880252) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 1135001673023848492) (lf 5972893717) (lf 5972893717)) (node (lf 16577454247) (lf 1026919677798645812) (lf 16577454247) (lf 16577454247)) (node (lf 12691900407449987383320) (lf 1153030365653811212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1040507)) (node (node (lf 1297089471254331408) (lf 112159246516300) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 12819226783) (lf 1022395190134030348) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076771388835266596) (lf 1153011674492731412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227927))) (node (node (node (lf 598041) (lf 3342685) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 786460) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 1022424878559035428) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1153018272770555942) (lf 16980484301) (lf 16980484301))) (node (node (lf 401425) (lf 6442680327) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 9298275992726942973982) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 140752723771472) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 8560262135479863541828) (lf 2040053) (lf 2040053))) (node (node (lf 1946378261) (lf 918833288956182580) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 113263388508236) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 7305586271203111387150) (lf 68725718491165) (lf 68725718491165)) (lf 1139544861982818492)) (node (node (lf 55528894341157) (lf 1144027564110495822) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 1044959917515800588) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 1153043560330412052) (lf 135805324288199) (lf 135805324288199)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3522869) (lf 155659) (lf 155659)) (node (lf 11745435815) (lf 1117018060839911524) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 1022408384810631188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 8191291199919214952470) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 3457387) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 138546787385372) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1022431476434206768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936169) (lf 1153029268558086192) (lf 17248936169) (lf 17248936169))) (node (node (lf 1220629) (lf 918821194328277022) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 11677728814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 7674521151578461880332) (lf 48934106587159) (lf 48934106587159)) (lf 17114783959)) (node (node (lf 4228112399) (lf 13690830853) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 15435874400) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114587343) (lf 7010609502809062080526) (lf 17114587343) (lf 17114587343)) (lf 3416479))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1116979577059786780) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1022418280549646358) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 855787287454646298) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 102265185058846) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 1022424880169648188) (lf 114912858300559) (lf 114912858300559)) (node (lf 1071986469257216176) (lf 7969849227131725791292) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671546515) (lf 810742499852582956) (lf 10671546515) (lf 10671546515)) (node (lf 12819308723) (lf 112162266251316) (lf 12819308723) (lf 12819308723)) (node (lf 1108007568621101254) (lf 7969786150348663422988) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 136905641238745)) (node (node (lf 122058542669974) (lf 16643981319) (lf 122058542669974) (lf 122058542669974)) (node (lf 138551150198956) (lf 1144026463994642508) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 8191345238716696985614) (lf 1859683) (lf 1859683)) (lf 3211535))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 963869282075574300) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 124807723647002) (lf 1695947) (lf 1695947)) (node (lf 7315693645) (lf 8560081973902582349860) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600770206283894702214) (lf 95666437472284) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 8412643126002923978782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 1044959921273897028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 1153040264479834172) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 11678031918) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270054) (lf 112162668904506) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711884953) (lf 1153040261258608652) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347516)) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 1022407284762116108) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 7969822183543728963604) (lf 128108474179749) (lf 128108474179749)) (lf 3162395))) (node (node (node (lf 1187975) (lf 3440993) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 16912449564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 1022438072698765348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 8117414160427787976742) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 126452763508764) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 102266124582956) (lf 12550840499) (lf 12550840499)) (node (lf 16443482329) (lf 1022439175968505948) (lf 16443482329) (lf 16443482329)) (node (lf 16980549813) (lf 8117540284307098763344) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944730714125) (lf 963869285229969460) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 855761998686928910) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902398014)) (node (node (lf 99517413499043) (lf 1026938371845161046) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369609413) (lf 124804099424270) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 990874387567820822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3277113) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 1135033558861054054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1022421578950361108) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 1153043560464629782) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1135033558256893980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 140749300326448) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 1153035865627951152) (lf 16040730801) (lf 16040730801))) (node (node (lf 10182836931263069331460) (lf 963857190736281630) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 918829987938271278) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 828739301008424972) (lf 65426915254295) (lf 65426915254295)) (lf 2023639)) (node (node (lf 34636696870935) (lf 13825531982) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860061) (lf 126459138850916) (lf 68723570860061) (lf 68723570860061)) (node (lf 122609976598687) (lf 8191210130727875624974) (lf 122609976598687) (lf 122609976598687)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 918828887084204060) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022425977131155478) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 999902477677985818) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 117658348077086) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606508239) (lf 1022439173821022268) (lf 131406606508239) (lf 131406606508239)) (node (lf 974965) (lf 7674728343549600366652) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 918828890909671468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819308695) (lf 125356405981236) (lf 12819308695) (lf 12819308695)) (node (lf 1108007568553853078) (lf 1153022669072302092) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136904835801273)) (node (node (lf 6509813789) (lf 16912539772) (lf 6509813789) (lf 6509813789)) (node (lf 69823216705583) (lf 1144027563506270286) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 792714901499101204) (lf 1892579) (lf 1892579)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1135006070465789980) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 124809334456346) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8117414159328276348964) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 102263507337244) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 9150548917749667250206) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632502292552) (lf 1022438074980466758) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389599349) (lf 1153043563014766652) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877013) (lf 95666572099630) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 125356808634426) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1818844) (lf 1153049057351761932) (lf 1818844) (lf 1818844)) (lf 141304224719037)) (node (node (lf 11476967587) (lf 113258623926350) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1022420478901846028) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 8117414150532183326740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785))) (node (node (node (lf 1187973) (lf 3375461) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 1035940071326973980) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1022418281623388198) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1153029267886997542) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 138547525812252) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 16443449493) (lf 1044959923018727518) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 8191345275000580702288) (lf 2023543) (lf 2023543))) (node (node (lf 6241361941) (lf 1035926879268028468) (lf 6241361941) (lf 6241361941)) (node (lf 94905178124558541550665754) (lf 13825212494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 6125057700878335901710) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 6641602578041397330052) (lf 1117010364392734806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 1022424877082640398) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 1153018271696814102) (lf 66527500755045) (lf 66527500755045)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 810734797835190300) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1022435872601735188) (lf 5436416069) (lf 5436416069)) (node (lf 16712016041) (lf 140748628738074) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 774706003769131038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271347279) (lf 1022424879901212728) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248919729) (lf 1153043562209460272) (lf 17248919729) (lf 17248919729))) (node (node (lf 12147957909) (lf 1035914784774340638) (lf 12147957909) (lf 12147957909)) (node (lf 103915996881045) (lf 963865984212058158) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 999876089398640652) (lf 135804653084887) (lf 135804653084887)) (lf 13872496543863466164280)) (node (node (lf 52231030431771) (lf 1089632) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570745373) (lf 139653412798566) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338141) (lf 7674737325460087685134) (lf 6510338141) (lf 6510338141)) (lf 3326217))) (node (node (node (lf 303109) (lf 3375437) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1135001672419213340) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 1022439171270885398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 140750239547418) (lf 1958091) (lf 1958091))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 136350046027806) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491847) (lf 140750105829436) (lf 131406606491847) (lf 131406606491847)) (node (lf 974899) (lf 8117459208518689669180) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 94567060471852) (lf 3825410071) (lf 3825410071)) (node (lf 16577405079) (lf 918833286473154612) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769417) (lf 1153024868095590412) (lf 66526963769417) (lf 66526963769417)) (lf 9187586568371679461560)) (node (node (lf 6509797393) (lf 17046757502) (lf 6509797393) (lf 6509797393)) (node (lf 12819325087) (lf 1144039658134208608) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 999880487445151764) (lf 57731139018789) (lf 57731139018789)) (lf 3293461))) (node (node (node (lf 204817) (lf 3227993) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1022413883442593828) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941677) (lf 1153049058962374692) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 1105948) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 1134993975838244894) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 1022435876628267088) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566517) (lf 7969885260326791331908) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404098780955983101962) (lf 837768495663366196) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1405189058262892568) (lf 139650460008506) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1810525) (lf 1153002877996924942) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 1351717) (lf 1035941173053407310) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1022431474018287628) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 8191291198819703324692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326241))) (node (node (node (lf 1253521) (lf 3359079) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 1144027563506122780) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1022431475763118118) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 8560118009296671146032) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 783713205641134110) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 963864884700430380) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 6493893502061884063756) (lf 16443285653) (lf 16443285653)) (node (lf 8523800679) (lf 1153042465382170712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1144013270325116980) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 139651802185806) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 6936723447322287325198) (lf 69825498701855) (lf 69825498701855)) (lf 1153061708849987774)) (node (node (lf 8412526040113757855876) (lf 125353251864672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 1022435872199081998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 8117414151631694954518) (lf 66527500738601) (lf 66527500738601)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p30062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427638582f521371b9c369509980f601b400f85d9042e39de2df85d90e1601b4010804900fa1b9c39c854b081e39dc2ed8ee0a12f23047d8509587563962849c2f5077a42461d88380a11f010c02382d9049e0a62846c26f10f222843fe50898dd24222845c6410d610cbe19786d2a113011402382ed06ce0ca2843c1e718c5415e10d8c829af7415c0354d779aee35ec2ed8d78a10b01dc03d82e299fb036c021804701c233f2841c67d0ef9420633d85eea0ff011402485070a1214e483ec55f0b5941e62da9078a0f70bd41a750798dca184c2e8507786ce0ec283ac54b0a5d21ee449887a8f5b013445187ad018141ce1e382e28bbb19bc2ee507190a622443ee479991361e64035506f90ae070c41287dea0631374818806aa0db2a8c1db8aaea07301ac81c81e8a0d71b7432685b106520c9c0ef838b0b8a1d3c834c879114222b242fc89b10be151a833c151011541961598216a0c7216c3e1c8a30f8541868308aef07222bb2830c39507362caa82fc1c32087410c3e35059a0b2044c82ec85d0f7322943dc505ba08a072a82cc4210a8d415e8208796a0ab1f6c0e5505382923e02828c0fd024d1e8e40a880682c7058c3d143f787ee3e02827c40f099d413602b805906ad225e45088970d89412e44d885ea0931f5c823c8a30f59411642f904391361f6a820c8a50f4540fe0d38352a07b015c02c8352a0770e541c8892e940310e439c49ff93fe280404550398fca1e5a81bc5470f3701ac3cd8860a06b0c6c1d65031a0621e62819c85f2063226c428502f85c2022a3f3c89b0fcd28565098a15011540b6078808aa057056404550298a9614ca813c289075d4096124839506f1408e16c90218d020b327d5c68b1f553e1e2b68f86a03f056411e901d81ee022a80dc827104540664498882a02f10242f65015916a206c3b6c7470eda1afc1ba50139e9a229a423c8b7108d17862d985e0a0231bfc337876aa01f03bc067500d8c86156a805c3f90bb9402632d8f0ea00f158c32b80a51e913e3e1e182591f1d401611e836ca00713842645001886e022a7ffc25305ea0e1a7fec4490ad6156a7d0cff7070e156c17d82fd1f411f3e45187ce9ff71f747fcc79b00d53fde323855a91571f6c40ac89b1029223644688ab10913fd6431881990d220627f9c65d0d553fc634086b09fdf223c319477b8cfa1dea7f6c65f1fd7113c7dc4fe98d020b227f3c70f0ef53f96323855c9fc70bec17e8fe19f421572454c4490aa91e3e3c788a89fbf0bd47c94fdd84b219227edc6cf07113f6606584ca9f6f0fbc24548599f6e21627c6c2531f193f5e3348f0e8ee31d1c3b84fd584be0e1a7e9c4091e193f4633a87709ec319fc7b048738cfa3c223c8c79110e53dfe0358f7f06c93f3e2ae8fcd877e191c7c74fcb84be3f261df8f8e9f8f1bb42824f8d85ea3e327e2c2f5077e0e0a7e1c5ab1ded3eb632a8fad0ed53f0638b85369f7f0f047844fbd8e2e04d41ab4fbb8cbe0ec27dcc67f0c913ede45088ba889b114422680369f6b1d1c3a68fb39f223ec63a386ff0cde1db27d7c5b70d0a102438985f29f5b3e443a94fab878a1df27d4c3c90ef9222e2db85bb042d1e4e3c9888b0c653e9e3aa8fa58c66229c45b888a9f47197c7b2829705b2085a7d0c45508a600da225c44b088e00da7cfc88111753e762dc85bb006d3e6e2c6855c9f331c042c0876a9083224c4204f978e8e1db27cac5b50dd619842e94f938e2e04d41a84f919f0a22d27c7c2f50711220645088809e273c4c31945e187f217827c6c3bf07013e2e38b858d1f1304d429b476b8e8e1daa7c3c6ed0ec13e1645b88a69f070354069802b00fe04da7c0c36300d63dfe40b879b91221e6a2f2c3d708190ade02c85e5056e085a196c047045e07540fd432386461b2c19640b180860a240584f7d828603fc08881c51ef71ee40b1c8a50fb105860b1800f02c13de607081c09eef04243694f7585de0e027b9c717026d3dc617683509edf011417682f902413c3638a8f0c9edb147c3694f6b808a05540454f6983aa07e27b3c6f5064d3d96118822f052d3d8e215842d09153d8612986489ebf0164119808a9ebb093c3358f5b889219227acc05b0862022a7abc5b70e1a1b4a7aac04301611f9645287e4906b228c41a4f538876022a312c6250eaa229c3c9881b112a0dd431786c48c4b189431486c506ea225c450881e9ea31a342674f4f88a610327a6c8b710353d2e79c85ac836b04d40da4f4989a6110c2374f238cae3c8a78ec5b10dc2194478e4f47826a14ca7a2c2ef06553d0e2da85d09e831f1c44d87b09e7f1c5c3694f3d8892156a79dc4350e713ce6788886a9e6f0bd43694f3583e6022a799c5891e63113c2aa4f2f8b123c5a796c1f50b6a0fbc2eb4f258dbe19541cd874e9e331d1c796481d8e8e3c943c988a71e3220743c788b91e5b1dbc3b886b70c461d3a78cc3770d763c62795c57f0e8e056c2b28f250f26229c3a886b70d761dbc1bb8f2991723c9e455881c9e4b1d1c40d88b506ee1afc3b74f23814a09ca790c2e706e93c7e17a825907013c760f385c69e37134c2d64f1986f218a43a74f17889e157278ac7470cee091c3b6863311723c4e455888c9e2322dc45a4f0f8dda1d9a786c5b70d0e08542f94f0b87b2104a784c7110f013c1e2b685549e0b15d422183f90949) (ReplayFast.packedGroup 6 0x14c1ff43fb80a60fea200c05308011dbe3a3876e8f3b22dc3ce401991220062417c891105d1fd644887f48fd322443f447a791221e9a3d9c8910f65214e44888529077224441d478b91361e2a41cc89b110d20b644d882c8fe7226c3f947c791361f1a3ddc89b0f75209e44d883883a7209c0e9480f904e203a400c8271001210e43a884290d3224c7f748679142227a406c8a1101921964508878904b20944334833904a20ca42bc82510c920f641288569057209441e480990d222223fbc86910111fbe43487f68fd721a43f547e1914a20aa3e8c8a50fa11e7e45187ee8d8b2264362479d912a1b120e9c7e103a501ae3cf806a8f2f1e7403547958f2e01aa3c6c79500d500663c680188f171e2c00c4fd18e8e3f421bac74906e90dde3a4837686f71d241bd474d8e8a1d323aac7450ea91d4e3a287528ee71d1c3b945c58b6217122e3c5b10b8d12ae02d84aa9cb7197c72d500f80aa403a6a0c65d1a81408e1279022a157163c7984f7380ae3dca15bc231056d02c607980b08bcb016c2f24f998cea3e627b4c22f1ed1085e02c8216881f016c207441380b6104a206c05b0819102e02d840a8823016c2084f0b80b63c2a0fcc04703f1423e2b78f3c816f010c05b40b3808602ca0eec5bb03b90f6e2dc83da8243011409040d180aa034206ac05501a917ce2db85f2826f015c09b40d380aa034a066c0550199033e02a80ce816b010c05a40b9808602e22e9c5b50ba517562da85d48be316dc2f845ef8b6e17ba2f6c5b70bd907de02381f683ff011c0ff41fb808e07ea0fec04703f90fc602483f09e4b1d1479245d78b6a175a7a7c0551e9d371e0238dc6a0f3196483c488d8cbe423a445c059111518ce4468632a153106481850a7819a0274851c09f0c91428620785b90da5427e369810d2125425e32286d2a12b3b242d58ecea12719148495059828e010482c50938c8602847ce503fa07e0d3a840cebf0bb639ba7a7c0f1095e4202255c4ab1e9d424636486cd0e71420604f80cea09f09641de82cca02f015402c82ca90ef16dc10a8876a02b1b9430987389f0b0bd41df8fbc9e771c2433f85b70c1a405a790c05b0a6139de2dd864503f60a6273ac44309a6129a72dc2e109c936666cc82a51ce90da61b583688ba31b9479d85d09c3b38a40b48d329c371c24373854b0e7911460178451209d1d0e38485328e831d0436387429bbf059c0b98d1c9bbb054c0a8873c86d30da40454dc9973a0fe45c44dc780e6009c0fd4d5d9bbe357424e8ddc9aef2b045c981b714dd350633f84e10d6134a6373854d0e71139633f84e50d61208e4118827212d33f636e8995849a231e1db8677116b1d147c24883828a3e0240dc6dd0c9a1d3e3a2874e8fff16dc43b45df84a60a62036c06d110511668528db880db01b484789b5009241e402382ff134a24d41cd81e708b24252266c8930ffd1166036825905fe423c849406d910601b422c89b5009241e436f86cd0e8a26944a789830c9a0e442668755114e22dc40d887f07660edc46344cd8d920114024845d8abe1422036c88308b201b432286d1071101b61df8909003601dc03680cd136a012483c89a50dba11642db89a900f6222c36686c90bbe133439d845d066e39dc62081891809116622c8883a112258a3a8c7450ea121fe1268f2090ef18343839080901738740b38dc88ffb09e43244459809241e44d2870b136a0bfc03b807b08b20b8c44785df0756011c49a839b03ce39622efc07700f60b8c32685b10dbe0bfc17a880b137624d41cd81e7129e26a433b82470dfe220c1d990910c821ab42fa85c510ee21e445b88a110fe1ff42ef82a304dd220e3268745008e396c4d486ff129e19dc03d806d003e085c2d8807700360efc0668909132a17d42e28877116e22d44418772932b26a40368021008e01f4356867f132a103405e8d76911f1834410c67b0d59202e1e0908288b326d422c8d29101620844a783b71305208632685b10dbe1d140218049129e260c33b8391049a0b9c1ba881b104222dc4498877114e223c84f85c690171c2c40588c7a10626ea405c9b508b234a432685b10dbe1d1403b8039003601b438c83b3118e253c4dd898307960e4412682e7019a0dd467e881b116e21dc40585c70b8a0c2c1878423028a08b47c04d2985ea094c1c4845d80ee006c03683bf019a1172441c5730b0e3c5c4ca445d808a010c0238dc71afa34a48518e1a88b326d432685b10e161b7c3a280430092220c84189bb129e19dc84c89830722093417383b706ea206c41088b71126229c44787550c66157c22084931322117422c8d409f0b1d3c7c290149097224c425509985ea094c1c44883a13218344d490990bea0ecc4da864d0b621b7c3a280430092253c33984cd13060e4412682e721420dd2266c94f0ce617d41d9864d0b621d1403b8043003601b4023825307820efc14c829d1376033448486910d4e0e2c37f88db214e1d5445788a7112622dc44188b50bba1dcc1f985730b0e13344ca50a7808601242af8567092a2642852c16702e6346284cc70b213226a484083350dce1cea851c16f0306232284cc3b3136a19342d886df0e8a010c0249099213a260c4a78391049a0b9c1ba86732143206c41088b7112621dc453888f0b86427e3aa86330abe1164220849313213ece3a28fb30e9d)) (q (ReplayFast.packedGroup 6 0x440a8edc61f00da022a8ecc60d08211cbe39787290da5475e1558204a3ab036c0c181c0a3a70c1c0f451d182161b4a8e7c09701da3d54059917b019a111434691aa892b053c09086f51ee63dbc369448d892a18e42464489891211ec324506f81d241bc26c51cd82220d748e5c8190f7d0b0e16191aa840f176c103482b81d21f6c42881c309b205fc24b917a8ff320ac3fc51c98f861e7c092820502fe0a8406651c781c200ec02780fd0f2a47163dc91c0a38705cc05551c182e6044a8dfc0ff02ce044a034c06900ca018482dd05b0a8146f639b843d0c4246f42eb41e58fc21ee403480650226045c00b81e507c9172621b865d0b9146f639b86590c4146ee41587cca37316ac78051b787c220cc3d551b5810a15423bfc71107961dfa8d9c07f0aa146c60928015040946be2188410a35b1b1c28251ab8cd644423e0c8330f811eb604987aca35310743cc516b85da45aa7c4c7171f11469e38a8687042a17ba377c6690dde1d9a8d2c477090619221aac225007e013c09f8ff8869b0d54367834c8fd7073c02f80610fde20643f5820906c217dc0f644f389e61b4a8d1c4b501a11b1680c86c48b9317241f851a189e215528cfc0fd0225467617686d283b307640fd4321847600c47bb8321233717340fd51998222003c0534333867e0ccc369519786861b4a8cac7170a65464e07f816f0225464625885290815463e303840ca31b1fac3df518b811e03040549189a0821eba8c3cb9516e615845d2518580fe13aa8c1c2f9006d37166e287b0a30304040af81270f8e1f4a8bfc15f22fb1f3c3d0517b812e03b4067476d9e223d343b651798da21b341a951778d7a1b0c8bacf9722e73ca41ba5171813203d4059516f889e16442ae516d846e07ea8b5c70b069d45a60c4813d22c204043d887c7024d400602490009d9b3b342d28ec2a2cf1bd428346bf8d7e0dd28b2c1010249458e0aa831b06d9458604980c09d1b109420f8e8c9b8b1f1c09244db807a010401f8dc489af135c03184daa2bf1c542f9515d884a33928adc79710121812795c42b1e5545660e781e8a2af0a140fc5155872629228a9d153071a0e3c51a515395de0e6452d51518ae615728a7c2b901de0b8a8a6c39d1469452e0248043091d425e17786e9212d452617a8f3ea26b0bd489a51478e16426a8a2c685042617ca8a1c7b90f89450607680b8a27f19dc3b9513d908e20fa7edc2271ff13eae1e282591fb63eaa89dc6d70ea144a617a83c122521df289cc2f507820e0a89bc7a70f7944d61de913384b20e22898cff910c2150a897c669074a1d8a896c21506ad44ae3298752a16b0d9c85a477d8e220f043be51298c820e2288dc6f50e16446a893c1df07ba175a884c6f92211449637a86d2a2471a1438984090bd944860f386e10b8944761dd911ca23f0e4443f511d8cee1dc285ac2ed21693ea6388868b1f51446e1b3873ca23318a43aa511785da0d9c1925115849e0a6a889c24f059944461278648a21f079c185510d87e614d2885c44d0c9144263a68f910edd425e84b8386a1bf1a1486f51078de63d0a880c6df0caa4402882c097006d433e36f90cea20707d42e9510187361d5287fc2ef07053df633c8f7c9e5b1bc479650fd83ea175a87dc39d0dbe1d423cec79d114d43e60748ffb9ff6070287bc7990f6143d636b90aca1e71bc421583f08f471e8c16b50f182b60dda877c57f0cea3f440c78e74a1db07d433285d6a1d70e8c3b3489987722262874c64d0dba1d32873c09d01a943961298f74a1c703d4870c0991ea9437e20484c68a1f143c44b486d9e0e18e47c3486b90da21ac3c78f1121bb1d34311876aa1b714e438e50d99f221d3a86bc2e52135435607882cca1a70f5c205506b8ad642dc83583ef087a15440ab8508a04b158485684d3204a22c2868c74f20260dda704c1811c11030e12d80c30599433e1ce8754a19b0f84419806aa197198437587608ba318642e850c986b20c92859c6612165431e373854d0e7943163c7889c9f4f110c7d350c38db217dc38f50c18fee1e5a85fc2210f3142f60aa8120a0d7198c83550bb9eee048285cc7970fee0b5285bc56b07de140285ac6e9064d42ce3758f429f6f198c7db50af889242ba858c44f1e0d42be2b58554a15b1584854c6530e99429e33186f120d70fbc7a1489589a62252832c0f101a5414629e8f008ccf199c2b88760a04b1e442d64fa78e8a09341cb8fa6a0171b8c39d4fef8f2e1fdc16b4fad8c9a1d527d1c53d0e393e0e07780d29efb091c4344f2b87ae103a782c053215139de3a2906a9bbf1d147d646258e8a189245bc055214d22962da8e7688a3008c22848a380b23e8a450c1671ef917462da85d0913f1c0c805489b84520d7244cc3971e5522563388f04912705dc6ef489182ea429243fc74910fd222602790508bbb16cc2ee488780b2419243cc749204921d602b8f8286f31d241bc45c38b62170a088c03d022107ae01f81ea83db00fc0f641e9807e07a21f1c04107c50f8602083e087cb01041f240a78076029a054c03b015102ae01d80aa8253013c0944127809e049a095c04f025504960278124822b00f408a40bf809a02fa060c04d0181081e028820684130144104420580a20812106c0510419045e01e811687cf01041f3420b80a2082a089c03d02250ff602983fc87ff) (ReplayFast.packedGroup 6 0x484e15580be845f08bc90952d1893a0302967c19522c14a1601e9284a59b0f4c2ed83fca45b197c91647658dda1d9225dc0ed1ea912be25784bb0c914b2e34487808ddf0e9c37742bb8b221552158c2b105761922964c515024d4b1e07a8477013602d2962c0ff060e044213ac21f06b909b6136862904e941160e190450a8117362e6832ca587054c2908136a583014420e85db0f2e1fbc1044fdb807e050402784291fb54afe09e81010302417c09252bd828e044c82e8540a5771d6c3c452b9844a0d7295bc4110826020c01780d0a56b130420552b38b3a113c2ad52b18436073c0f652af8a961b9c2835143a286044a956c83b1ff200141fd52ab89d6197424952a9813a0ac406852a782ee4a960e18f7b02254a8e21584c121a53d4e07b8f52a54301042108ff8a53f024c05f4891912234140b58d06a5034a040bc816b17994a7614b829d01e602ca94dc6450b6a16ec94880b3010203cc0fd8296a53314546204f659eca221c1a851c381c2470a94bcbdf0b562f8267bcceb0b4633da8b4c0db22d14a5662a85ab18a54a463229290982b30546308c9d0612304a949c0db17f94a4614e916d05354a3e1b3824aa51b1b241ee85068157118407280aa9687176c5a1528b827649ce07e8124a4df49bc667841f19c9415e939905718e14a2600a81e8a2b30c248ac52878296050c60f52859ff21ef4089528381da025c066524ba4960702940cc4d02d22f5a93fc04700860a7293ec0e124f70244053527982d6299a8b6c5b50b7645b260ad279182a0c0c6065279860a0c1c6315277996616ac65a5275890202ca939c22704423172938c041007e319a937c4270846331a81cc1cf207149b6936817502d6302a936cc1502ce3132934d2690f2949ae07080e917bd2a369238a8ca3331ee48cc52698f72045a92fd25f17ae05cc60a525f82ea497a933c02300de02ca932c31d0495498e67285ab19d5498604b80d0a4bf05e45e44c83a4be325410e8c82a4bf08ac1108c74a45310bc9144ce999d2337c2d18ce299d316ac2d28ce8a4bb307c2d58c1ca4b7059c627525982ce314a92bcc1b0a2a3022926c0e10122493292ac08100fe0db2929c12720c61502927c169249d487e0a7921ea4a3411c05f524f81c202440c0924d814e058e0b181c2a4971f5c3e18124a49316d42db82410c42021c1b6424b8b6a16ec12552478b6a16dc54585f7151149163648500988b312c62283071815490e25a840ca4830cb48bc523f827a049a91ec053009e30da91dc0e71fdd48e6059802b024148de36685b70b7214d429984b1081948d667d8ced0e3632aa919c56d201948c62da85bb047607ea917c4b922f548b617086b0a45701dc04080f501ee2292404c8090f2d48a62db85b90a3a103a46ad041014d234646888d50115489e67685ab19cd489623e922388660fc2910c2df04821ab281ec6cd0da240f290dc6cd0da216dc2dd835106a60f1c10b521998e230941838ca8a32f012402285088487083c12143e780d620cc1f3510391723c9c1bb4823876e208c43f50c7a18e2f8c0b98c20a18f05dc0bd8bc89feb31842df8c9e9c37386c5f1816918ad386e0bd816d179936ce678816d18b1368e43085469b3b0564045823d04720a626c6c0f509d5280636686c9087628025d8c6430ab92b362c08acc85d3161c5d8424b847207ea101ccd919d2145461f41e185b21ab20e9c24b0406078417481d294231bac3b3497b8d12166c78449758de6440a1a1c04f068635aa3cdc79b0a8117ae1b18ff50a8514b63cb8819113513ce31a863b05990d0e0288d83180e014c6d183430bd6465c0298da300a2360c1a185e91b6617ac90c8c070d961bc419d832d1b1a35f44bd8dad09e613dc6ce921b1abd0d0e90c80511b06014c6d18057180e0d2c1a1833b1b1a25d4291852d1c3636b4378832d218e35f44bd8db292eb36340288d8300a6368c7958d9d14221b9c378832d1afa431c6d9897b0b7e36b44ba84f72441431e11a92229423014c6d18f2b1b1a01446c190a1011210bc21890c71b5a28447a1c32d242619963328f42942336cc6ce8d7d0baa2842911c4310c4125ee37886e714221c6c6ce897b09fe48861838d5ea43f041c09052198dea01446c18c072431284638d85bf142148764178860a4370c1c2df89748a5b14b436952198696465a90bcf73232d48566af83071b19484e0ea81f68ccf1bb4333521181e63d52731c2ab1cc5483e07980f7091d4836393872d0da5482e35086970c91482617a8fe50711481e33e8fbea40b196c7f3520385de4492897c6e3225d480633d860d0d55432632685f721911ece3d987d48d6b43643b546b38d6a18d4359489f8b66227a8ffc65b1f0d47f6862871ca3f7162c3c050558f32415279bc70b1e6d129622184a4a3f33e6c3238388a3ef1b9c8a451f59176219c38e51f39e2240428f8c6f5064947be11b82e29fcf15b4787487d8c0e19ec35548438cfa3f9a2e1c5c308d2210c43e51ed886e0fc28f5c3f91f32160445e884b094947a6388919ca3cf0fbc83c51e58bea429a796c66b1e59478e22490fd88a60fc2864c8bd117621ec43385c50e3e077c864461b9646098c58b86630de60fbc87e8aea8c33198c24584931e8603d430d86190115478614f829b03de095401b51df8e160d9c7b851dd8dbe0e443a751038cca))) (q (q (ReplayFast.packedGroup 6 0x5a40b153cb81fe04429e4c3b31e11225e2d98896a72b0bdc9ca53c7889e3f6288bc6e9222d44b61e3912ca78b19c43c9468d8d1a113c32453c382d222429e0c215069d4efe19a82cca77b03a495f48978e06225a9ddc5f512e907be17881ee85670acc0ee482b8f3220aa0f7c25103dd4ee634583c91e114ede22284909eb719747ad53b587163c7a9d9c08500fe0b8a238c44308e102d607980b4a763195c43453afa75e38040c88d62a75f06340c48d92a267094c17783a1070d43961d090e49fcb3f947f18386890f11e424386489c570f148994d359c5605a469a53ad813202ca7c6c3a51f194eae07980b8a75318d431f848a9e3f0ef478f53a780d620f426c53a58466085a775c3f91dd54e8e0a98136a25b1c5489653a185364be4889539f80ae01540d9500f8592403c1684fd98d1a3f629cec25907860e229cdc65f0d614e6610a8715234e0d3c2fa83590e3d4e5e0838136a72b095c10881dc8b8b193436e85c49fc30bcc7f0539388a615520f7c1ef03b91fee32785b103ce091c1cc87930ff63c8a9c3c8a70c5a4e1a9c8c24f0cbe19229c7c43108153d8632f844f1ec1348e05283991a45436686c8f96a6e74774809911ea1e30b9c1c790f0803300643ea815ea5ab050c96a52e1827a4b822f5c14d0bd5476e30e91da8c331b9430c521d884248728e2c14323894a960a192a4a5f704f497d505d828e417296dc41725b54d0609f9340a583088496052ad80a64ab2953c143254d47360a291cca31f10b48c750a180b642829a6c42926e537160ca8dc4a0bf040482f52b9827a4ae2994c6f926990a7e080829ea61f167c987529b827a4ca2926c169249947ae31b929aa38f04f48e351d58292475224ac107092946f633a91eaa2ef09048de462b8c5645da835c6f120d5229631b88a4914300f4450536d88524db29b4c14526d14b160a292c4a663037c99852d181be4b42250c0df09414b3621192cca5930504964537588a6156a8acc21b22b1493e09e924e83a716c40e952218cbe48828e0c1432381462e06c918a840f088410351d3844a474a8aac38d22a945361cd914ca1871bec861532184764c82832c4b920c94bd611d9374a33708ec8cd52d3823a459a954c14f25e94a4621b92d28577113c15d522b8c6e48aa93ec637252149460b4927ca2d70d9c8b5489f8ce2227a43ec65910f946462169190a28b1c548a25157846e455a85bc6f1216d222609d88888bbb1bfc2ee48878462221a402c0dd05aa494440244bb812e12ea930c0ef25510d0e0268342a1db03b4930497b879625ea379c6f321d9434e21590d2895710b425545e5885617927b4c0471ed14e3634680cb05a14d7e179935ea7170b6488a5389a03622cc3a8477b8e0a1dea9c3cf4d06e94e16311862922e940ae11e902aa70708dc0fb538181ea02e29bfc6f10ba922163f08884a6fb10b42588410a64310dc9905065834a4192883c1f7220e07e29bdc2210b7e073c0f553798dca174a851c0ef01a24aa485153778d1a13229bac5cf03f54dce1169371829a1e629b7c65f0d5d4db60a6871b0a8d4dae020882d0f3200341f040018002000c0af5369860e045a8ecc4b10a3a47642a8536783064a7a9b2c6350c820a5a9b1c4ed0aad4d8607880d09ea708fc7a9532d81ea4cb29afc2f1006d4d7607b84eaa6b712e407884eaa35b197432450f3a35a141428190f30a69487690e83e08ef71e143bd535985624d5e07788b6a6ab110c23451b3885a10326e2d2cf02023712167c08323650b1e1678641058d28463308a10918323043b85353872a29729a8c8af10f6171a9a7c58b0aa9400632e823f0d4e4004245534d8dae1ad29a5c15f0f9e1eda8a1c0fd22854bde20f83d309364bda8cfc13b233d4d262948136a68f19642e953458d8e141a9a1c26303f94d061b087cb02494cfe17c810ca67b023c06c80a8a67709fc3245339839e081299bd1a501654cd6020841f1ff14ba61e9841707c1046e08d92e882c7058c0545333885e022a998c09325a10a7e01d80e9027a0604027829ea45f0694917532f885a12d4205505d822641742a1532d88fe02ca995cff90fba070a93ac0f524e94ca60b3818103854c9e27483f0853f3fe43e48124852b0a5431d829e9c43059c710532580a64a12094c50b02514c8e8dd83fea643173c310521da43a150298fc15925dd4c76218840ea63710f42a8531983ee19940fd5317890a02ca98ac47f09d54c4e072846101514c4604880a8a61f050c0c692faa61b1c3c2ca92caa0bf04f40c0905f024d49ce120808a95b716fc56d47cb90321f2a8a1c13b228649ca985c08f01b20302984c613260f19643565305a3a204da455c1c111560d8a981c1591ebd4c061a083490da54bfe217840aa5fb1f640e552fb81fa4a9a97cc09701da02ca97bc51907f54bd608381a3026d0cbe19c832ea5e713dc19952f1925624a404552ef84820db2976c4390aa14bae02991a8a5d30074012808aa5cf006c011808aa5cb106424d84d8a33341048cc51cba396045a8dbc017001e119c8db80a8a5c7119c05452e1809e06047fd52df887212c428e840a9eef04843738f76a5bb1c24383840ea5b7014c1e990cca5b3090431052d7863642f28dfc143237d026604c809b0c914b5601e81cb0fb21f6c3dc87990012044a969c5cf07e1128625081910181) (ReplayFast.packedGroup 6 0xbd438b94c3224a0db2a61c04500924aba79fc5a90b4e3bd277bd1831e7d3bb630e861f011536be77b8daf093a3bb2344c44f0d11530603880750ef6154438794bca00719fc02d8055088a400aa48c443237951a633a94908d071a0c38693ce9fb33f647d2946887b31a1c10a83d922214f5630693d4901f0e7487d880f061d52fe019840a9f9b3f347cd54bd80ae016c29b54bb816602e432f8098a667016c99941c78c8e18ec0e354b38cd21d9aa0fc4d30ac23be29efc201283d4f661ca8249076e4e3e33b85ee903b0ee40ad881ca23322e435d9118a3e747cc453481d872e20726cbc1831b2d1a2634484cea2e719a41d38fe69f4b10b42074e6f8f0647fa2f0c7030bc11b0e37a864308aa4f62360d3df0ab91ae680685570ab6113c22984550b3a460ca5946278b6219347d2881a8c4b1b0435c86bd0d861892239c24d1cdd11ae239862708d522d62db85b50c4117ce43d91208bdf22d42f786bb22e517be7cb86b711690f662f985ef07b24e3aa1ac2e7223e0e4436f9434a97308ec0fc54b785f609741c454b59c0606246ca54b38e221b4a2f0c6710bc147a637a91e8a963114c1ed543b8ace194c867538784a63f229c2d38528764e1c3a754af8dea011c0228328a073014481c4879872a21e4809881aa95b0f04a0250d1872e43427d1c6fd1f4552ae218840ca717197c9c554a9872e29c29aec6ab26ba1ab2a53ce8f0b7e39429f8c0ef056a4fc22eec5f70bb952961c5881aa8a7514c45e549fa93e0d72a12c6772849528e33f84c6a94309cc071826ea93f17fca4ec2250b894fde36a86cb27ed45162bf911c950b1c045424e6f876a0de26c8ce851b220a9473750df8812512486f91450266113235fc7710ede18b435f53e98b264fa2a4dc6210d653e9e2b38fa6a2333c9c3c7911906f14f0636586c727811a6e34d8648a613513432f82d9041e1ab4358843b0c411b967fc881706b91746372867d0e0a1742404c8090c05407e217840ea02b42e4114822b0e3d174632c8613261240542e886ab203e1cea939c43b24e552662279468a92f113c2c88f06a92b1e0c84154938e161cfa439c59307970f2c43954918df21daaa47c10f0621523633e859883670f1c0d9548b8d5e1acc32d8788a073086c81c51b18f8e1fcc8d85489811e02faa43c6e30ec1521621a804900aa03bc815505982e6416294dc18901b64a6c824929ea9070e947eb54818f121ab2a3fd0af0b6a41ac7b690b69fab3f5405b547d805651ee03f81209fe7029457d463189c219fc7f9446f8c6211baa3cc5c520d243a2a21c681049e0b64a21829aa8ef5154001879aa8eb03f4942547387222cf28eac16b23a9511e3809446a7db19749f654718c8a3f229e3c591278d44863289120a1931b74864546f8cba1ab2a36c143250951ae21c84eaa8d3032c7a8535589a64d52a33c24d06e951263899448a8cb0b649b754638bea13449b7546187ae0fc2332c6f10cc9517e16c86ae83c3197c34081e0a8bb19fc264545b88720b3c27553b18cea4ec2252c4d309495166329864d14e9515e37890a707de17d486d8500a21719fc88554558282494a97ac1d525e9514e3a48677049a21a2a1ad435103d449e8938f22a8a3093c9d0544f8ac605a47a4544d849e1a0416c82c8a89715b42ab4f1b8af63c6aa24c4090a6d511e33a85810ee5511631c863f0d59510e97c82ca850f09dc1438648a883115405954278cea509aa1fc25305c550f61cb8a66a8774e1486c50d182b64342303c67b0e26181c2f654398cbe1ab2a0ec67b283950de31c855aa86b20341855433847a3daaa18c05700aa06aa0e3c0490086124a0e2c1c500be071aa17cf911f3150b697c8298a83b1964a0e542b887613aaa14c44f2721509e3a482492763110c9d851f98b1a3f8c8fc542587763e5aa11c2e70df245d61db8677049a45d2881c15b0772440c7cb542183063feaa0fc0bb05a1507630386ac8f2719e42218792a837197c14c5419a306505e229855ca82b19d42c3876aa78b16cc9e248c7872a092432a88c68a5b08a4296534f88924d3a9c4c39127111e76173879d23b9504e1da9372a8231c5c09a858d0a65503e2c593b8a3070bdc8c1540d9d9e3b6438d8ea2a81702dc04d855aa813162c2ab54078b1a155aa02c67d0f01500e0b38dd4a803011c022832aa597163c96551fb8e1e47ea9cbc14f272d4ffe7e580b6a7fb196c3b353fb81960b1a9fcc24f0cbe0b649d053f7878e4e62566ce130302390a174c2e90b0a2b32174c2e915a94fd633b93f49ebb2a3c8748a888c5f1a047ae462b8c5e18aa9fac67516354e269c4887ea7e706446ca4fdd8d023f729c8c68127214fc611882e2a7df37940b98d52a1071c441e59082a7b74f6c1c453b78cba13849db53ed89c211142474f098ca62eaa2ccc3cb0b323c22749c5a91d254fae0d5877903590f361e693e78b364b2a888c66924664442345c70f0d1616649f353e98d164f9e1e68780a7cb11242484469908211a29f1c13302194f8630391a6901f203c45953df8c861b4a9eecfc91f8a4f6e12983b09fc30bc47f053d9a6be1b4a374c70b0dd20d9c39f438587120e1417783b0a7af109c3cc47a990321ea29eac7070bd94f4e18c83ac9f4f194c33c8fa6a7a317d48d353cf80b2016c2f953cd8c8e0a623fac2050fea1f220b1c09101c2)) (q (ReplayFast.packedGroup 6 0xe1c2da8b99174a2d7c2e28865115a52a440d45fb887a141a121c6cd0d9217ec39f9231048621e436886c9023e0c9a121c6cd0d9217ec39e873f0d4a16d42dd94b90c3e18749188243008e40f436885b71dda20241a89179042e0b0463a8327023a1e2a63ac28f01f1202636686c90bf61cfc81e873d0d4a16d42dd94b90c3a48c44048879863e025436885b50d922e6473b8ba49013011c36886c9064e041c3c545fb848640f431e86370bf61abca7b81530a9a25fa2fdc047207a1b3431e85b50c6e16ec364861d0c3e52e4398922d0d62022c6ee94f68487090c1fbc6cd0d920bae39f86a30e79090e04a84390e3240f436686d10b6e1b241218ca90e761aa464a89b90452152c1fb90a119b5090e0ef85b50b7648c435394b917322e942e28865115a529421c86d10d920c9c0ab8ff4812b2e9404a82eb29c6202412186cd0bea1b2439f84390e761aa436885b50b6e16ec2fd81fb03fa0cb410c826306a641dc5cf89bd137217e463b8149247631d22fdc1df0d9a17d4364873f0e761aa426886dd0c9a1c643688879064e0e2c40d88af116221ec26687910b8e0f7402084230bf531d664685db18e931de63b85db194117ee36886c9064e0e2c0ef86cd0b6a16dc5cf8b950bf6413c7b48afb196e0d3c05182730492091c5af83bd1629413e4de826314e206fc0de90532476321a65bcb95008e14e481e86cd0da216d43648f69069e0d4c65b93e3025e2e2c56185090af241f265bc6cd0da21b2484981a325861b0243cc047087240f436686d10b6a16ec0ab831f1fea07e47b48afb069e0d4c0838f9d209e0ecc36686430c8a425c0508b5f2552068c43c83950a422b0c0c38cb6a09f1b3436886c9012e425ca6883cf034e1b027fac0470c8a18dc14d81f301ea022a121c6cd0bea025436482eb0e7e202421c873b0d52538c38c903d0da216dc82c94af222e0ca40ab8243209e022c10c84f524e2452c7fa504fa07a1b34368808101ea03c44458353020e424a121c6d10d920ca40ab94af087240f432286370486022c81680f5209e0a641d751e18c8a18dc14b91e0a0b31b342fa80950d920bac39f864320b24b06278855aa3c32cf48c3c67315f5416636686c90bea0254175873b10121aa4a71873f0e3216dc82c84ed24e23fd4116914b8292452c0738b9f137a53528a5cc5f0b7e322a82ccb3d012a305436685f5012a1b24175873f101210e439d86a90c8a16d431b85b907620a645e1902f88fe0fc25e1c6c90a112026a7182eb0d9a1b242fa80950e7e1c6481e863d0c861b442da86370b721abca7b815320b241dc4bf8809009213d41f884ed06521244079808b05be08c45e1902f15f5421e66b85a919a540be0f38b3c978716dc6358c6918de31742ed85a9178525fe2da85bb008e08dc81781f8901318f431b85f50d5e40f432186d10b6e16ec4048231042e0b6416e94e101164ddca57897f229628244a489e503ce27442698c6a90133fd42fa926f101141de2db85b90a46103a82cc6cd0bea025436482eb0a9a1cfa404c22d24e205247de805120b231ac63480e90bb6202282cc5bf039e331c66280e925813ef662e85bf18f53cd632988978ac21d4a3e9d03d0d9a1b4416c82df0512222ca7a834e8f173e7431b85b923c202b479a44e78c6e18f4a4040958bea18f431b80950d5a139c3c446738736421a273d4e30bea18dc31e80950d5a1abc5d28645251e0d9c39a8b3d09c6206c792838b052e2bea271c9bf13760c2c5ca8367167a4a3c32683590c8a18dc457884106222bec915829906d2028c27184e716fe461c7a48b72862322b440686dd0d920e6c0f3831087d71b241eac55f0a010c46a478506861716d42dc8433264e0da204ac09505d7538c2db8b9f0bee2e8a04ac6370d9226fc04a8049008a01b439a8506812b16d45cc823d174a1c642fa928f06ce53e439a86a920ee0bac16c888b0c9a1cd41b38359167a2e5458a81d316be51cc04a91dc83a72e54a388ac3036e29c204ac5b7173e22cc0e988a71e9a22b440688af108219cc4dc89bd0dba19343a286d10b5e1b241739413049a21fc1bd830d158621a41d9809501fe043c7de8b8b112e0f54283878b07d61f4c8b78b7302be513c5bf42eb85a60d64a71864d0dba2cf457d839b1e4a22b440688af099a21ec0f38c6d18d6171c136830b062216ac1759058a0ef17d4a7c86a906d20b8439a8367174a19143689077070e418465a8cb30b562e52a7cc63d0c6e1aac50080f706d153de36686d10b6e16ec1a8888722f153d636686450da218dc14c94f305b20d4c1e7812f0346424aa79c6450c6e0a6416c82df111553c618391cca9df069496154ed81da022aa75c2e707220c2aa74cc731932099c5f454e798e632ac1838c26a9cb08d444554ab8b6e16e4a5543f7992a014c65485b70292039c5cf83f71715538e2da8b98a9c31b3436882b9056a0d3aa6fc5b50b760a0ca6ec23703f1536e1a282cca9b310d428254d7801e4702a6ac5f91f01534e6348cdb0b7e3312a68c63d0c8a083c16554c78b6a531aa67c43b1169533631d86410d59413e340904ea99705b40bd8d20a99305dc0bd8d0ca98f1bc48a4502d887240b277ccef90b4a3c0aa62ceff0b563be272ece971cba099c6a553dba7b60e0aa61c39b073e23427efc8f9073e28727c2c3bf1f0a3f7c119888b00f2) (ReplayFast.packedGroup 6 0x6c64f8145007a16d42dd8ccd191616846338c4f01fe044417f8305065a48c40fe8caf18f6333c131828f22962f6c8208dc68b430b243de801b0b42327a666c01b193e043c1938c670b434b1462742c9996e331c3f485a101d6037c1648c8b17ee31ec15ac231056a222a2d0ccb7198e428400d8c9f028a00f431e86371ff2014c028804d198a31ec5fb85a1011210c444582b50d5d168601e8cb7198e428400d8c9f028a3fe40268bf700a6331442985b70b72103483b84970982332466685a109b9428620a8425083243146644cb7989e03fc00d8c9f196e0bfc8804cb7989e03fc00d8c9f214232dc8e65101a14247326e3c09101c6029a65bcc4f0036327c8508145021e00f436686d10b6a16dc2dd85b90d920c1c1828c67195e011c19381fb2462371c0fe832d051e322c0448ccf04c631ec5ed80e300a249ec3d2879925d632dc6629243213d42861168229199e1a9c645509784564baa00dcc4f00361fc63dc91be8593331c2da85bb01d6037c0728c8b17ee2f6c0589157212e32bc633826322b1006e3e2801b06760cd461a8cc103164a2a105c2410e6e533a00dcc7b0fe21f64366863d230e0cdc00d8781012a33441648ccf0442082c2ed8cc5214208140e78c67251e43969198788a1433304366863d0f02025466881510c8a1b4415582a307760edc5fb8c8b047a03bc3548389198e260c999925b19d2050c58cc0e90385082e66085b70416082415183b7039e322c5ac8c6722da439418542c9999a3304366863d19a231ec32186450b6a16dc39986a325b21a946638431087a322c1648cc5098e14bc66482a30a22126c58c401b82860cdc66087f1007a16d42dd91e12142006c6678cb7229644040e78c67049608e40fc831921ca32bc9738bf701ba036491252e78b6e16e4627837116b2176c66284c1245714a42095101a3ae08241028bf70bb60a840d280d30982331200dd1e1066e33040a8805700a21fc4120922b18ce073c8eb820517ee0a8415181a5019a322c00d809725ce2f6c20a91010f2948ae12085b50b76011c947808b299e1054663879501ca03ac912cbdb22ae322a850c21d0442322c8508ccea3c3054402b808323c2086c10e8c6712fe322a8f0c0d701060cdc66080510fe216d42db8795196e333c96c928f0e6e319c66481cf084a475c66380f117ed461e3e28c35251645760c08c4ea29701441108794a203039406c8cc717ee01547a94cb7882a32dc20e90c5a0ee3312193c6d10d92537c193916ca1431a946685097812e4842058c09701610c0e6548c71060632e2846c63d0c8a536ca724bf381b6039c5f95085934a448449a507d846a533a82cc18103062fb2827c7d70381400624b85e49feb3fd4214842719bd3fd68ae8cea9f9716d42dc92249b67193436e935121d132de211842919912e662db85b9081e16242064afb998a16fc63449bf8c6e191493f863d01160b849b78ff5052d26f667d8cd10b7e31ca3a6cb5f29522e922fdd2e71ea9138e21e831087d705cc0b48c0a87ab0904a674311847e22d2185c5b50b7653720e9cc6b0b5631b204ad2330b6a16dc36481d3137a090418880950c4221e48b185fa812b0c441c58ba50b6a2e6432689bb137e26f40e980950c7a18dc1b3836b1dda1cdc3998b3d07aa1ac4185922b09c60fac57d43d585a60b8416e8afb162a079c890824721190c464dd8ba5137e16d45cc89bd03a60f54947836706d63bb459e831105c2461a188c1d307aa0d9c59e89bd0e661cdc4dd89bf251e2e942da8b9906b218f432286370d620a5c1858afb06220fae1f5910087ab2e942da8b990dba19342db8b9f03a626f412083590d922e8c3108879087a430c44e878f07aa1d32519c1a501a526f65388095137a30940b38c58937b28cc0e989bd012a0c6c62c94711586487c0c08c409467074c81a89bd812a32e45d286450da20e1ca548b5e90f316d42db824110f125265eb8caf08c232ca43cc4370c411f4e44689488f174314861424383f20c6414d41d384861b4436481d3065226e44de89bb0b6a2e643c587d3207a0254366863d14e221e41a8917914662b0ca38921b075e53d410c823504c632a49b78c951b66052427d84812476333c1ef8b72946721e48bc86d10d9a0d44538809502fe28cc5af83cf02b60b04646cc2918ef06245f7487990f226ec81e82430da21b240e98329020e3e745388ba50b6a2e6436e864d0b6e2e7c3c587d30716025432286371f9604d41d78b8b053202bc5b985670eaa22bc80c889f22de2dfa63ac235042d074e121878b0fa6074c1d64a338d9a1b442db85bb06a245e41de8217046a31040c08c5890cb21944568f248fa71b442da86c9064a2e648f08ba48f17090ca7b878b0d921b44192921f182a2cf23c5c2430d9a1b443c5828929e60d3c3e983bf10f329c456181b717291f4e368878b04861f4ca5783ac8f170ebca7b8243207a025436886c9226a51c41d8878b06512026118888a8f17041c84293b30c8a1b442da85b907121e2c4049093229e3e0c044823f276e2f9c67883f11b66333c2338a789013190c07993ab0976400462c8c051b66060c519478ba72e041c366863d0c6e1b24278878b01e64eac1718481047e1aac39f87888f1742148498f2f1f05139e112822918bd090e121878b22da48c4273478b8da221e40ef80950c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1214546926b0fe12a36806801b0b6a16e421583f1090a13ec7e58ce90b5649749208bde8fe3052c2a0903310ae2f7c60e803b02e6239c03545c38296006c8068fcb0b6a16dc2dc8ce524c603a42e185e508563cac24b83f10a16115c81945c399b6014c00d900d1f963394074814b1fea13ec612803d1519029e00d900d1f963fd42da85b91992170c05387f119ca2f9c07484fb090a30941f8803d0856336c0298a8d8f2a1ee48df8c588fe3006c80685c3014e33247e58ff50b6a16e427d87f119462f5460980e9090a00f41f8842b1942014c3ca87b9237e312a3f8c01b201a3f2c27d91e10b86029c36686c90e7e33247fa87f1009a329460c85ab17be2fdc5fe47f1a01a006c27d8fcb24a6337c60f80e9151a1e543f89294a4a7403400d84fb1f961c6c5c885ab24ba2f7c24292f924b24a54662924381fe4a128f0c63d0c6e32bc19386ae994b006c80685c3014e1b34364873f009a478460ccbe117ee2ffa546c79500d61ee442b936d183e46fc62a45c38b8608ac1168227190e306463045c3995208a41128c95183231c2053c0a701c2006c8068fcb1fea170c54684fb25aa3092546c01b02e613ec61245c3a01a006c2e18a8d02e613ec6094a8d814e1b34364873f1519170e05386cd0d921cfc00d900d0b86478427d8c1e8b87029c36686c90e7e05cc54640a79992006c8068fcb1fea16dc6749263244a49742e18ca5045a029c66a8f2b0a52471c61d40a7845a05cc070803b0b6a16ec02992eb0f2a1e943dc91c1022e4da400782ff18da4d0c05345c3803640347e59263244a49746648ff50b56328c11685c2a483006c2db8f2b0a52471c61c45c382e6006c8068fcb19d2038405185b7252a490466985e50982170a920c0ff2649489600d84fb2019478638d8b90a39b0fdc45a51898b6a16e421983f10b6e014c0268bf9230f13842f2515d8456088c1148c7124ca32a286ac63d0c8a16dc2dd8233042e3d7c19a80f721a945665e7926517a933060c18cc0a20b441462b8167184144160b681771815440667081771839431602b90c4a067109426c90330a8142860c19330a05f12744ec4f6b8302313a6d1c0e701c22f4a668c14b027a30ea667c5150f35332e029805118f933260a581491949331e10c888b20ad33160749292998312748374caf807a00fc60644c78c7a190c87680cd0352131a64fc6cd0da216dc2dd821705820d4263dcceb2532336a633cc41083a30da627c10128a930d63998878983313ec1934bf7890a4be25edc0550092190c2da86370b7210d4276815907e253b42484acf84823daa540c31f246128c625a85e4944f18f431b83110d6104ee09d9474944b14648c0486388364dc2426c5b50b721b24a6c83f08f5b037c05d863d0c8616dc2f28f2b092e132c26c8529109a41643d645c39f96012431e86430da216dc02d85e51e56424c26584fb0a5204322a1c51528a90d862da85b9086640ba101c20306c214442898c3686c3335428c8c3a869f4624053412b8a82216c3e1812a85d71b3402b805b0a6904a602a910480372ec48068c4f0abe04a45678719003630642da90a11992052c1758c35243e15b42b582ff069e142c29485c3198a06141b3841b1982327c2a1834510c631ec40c821f06c10d3e00d8c1905d630d490f90a1159e0d3c5d845c38b1a16245148a2b144e28c451285ab0dd2516436e84430bea170a1a7c6cd0da24e5c0d381a50dd20d9c88d834f0d4a4232175d0a11992052c5d8900d189e04a48ae82eb18ce2e646628515150246042d5808d0122331c93a8bda85d7142c175918101262fda633d0a1199204a4633842d198a14545324c67882a45748508cc91762313c09485b70b72331c2d58a29199e1644209843e85d7142c2c68589230245ec0488bda8253190c2ad8129159e006c60c86cd0d92313c63384f102d632bc96b82ea98cf313c094802b24ea05a45ed42c985320ec2094c6430ab633445678c4f02d632bc094816917b6331c07487190036306402285bb0b720b24664814b084a332c3998c9f199e30d402b8107243e00dc18f80970a8e319c9388bf710c208940268ff8999f052c8ae810124a616dc2dc850b0a2a4c746624ccb99921c6400d8c190d9a1b24667873f1996499461a8c671fb6368a094ccc7003630642d58128900b0a9c40250a180363064572c64325812b3e8068acf0ada4282568c15725d92b3e6688bb10b1616dc00d8c190b264e5c61a87791982062c55e8bb10b16164c2c787791982006c60c9397186a062c55b85b70b72104c6628ad1003630649cb8c350b6a14541fc8cc9159e055c2a885f7087a333a568cae515ae0fe456850c5820e3e72850c78919a1332e00d8c19243e1ba400d8c1909e2313c0b68cca9f4b041ca774cb785fe487a645c48127012bfe2db85b91f49168657f80a517510b2600d84f1183104a62788cc881d714e4283401b8036496c075401b8036327c0878229044a322c1938c6681d732dc663801b193e05141648c3501fa16845ed90a1022204a407594f71915428600d8c9f0b6a16ec17f8307060a319c6578ccd851e07f22d0c2c9186a03f465b8cc70036327c0a285b501ca04a408882ff060e4904633412981fa013c663801b193e051401e85b70b721edc3de87c31ff2105420c8cc50252103a164ccb7198e03a416487bd2142) (ReplayFast.packedGroup 6 0x1a9c8c487ad028603dc22b804901b61fac02b81532126022c07d821902264a143de87a7267a2f9c20e8bdc9057167c31b801b000a13b427a884d0c86150c24886a919f11fae3d6801b000a18dc27684f5109a190c2a18491014e115c3f5882b267a1e943dd919f0d52310a415d14317951fae06d8143007a006c002863709da13d442686430a86124435380a708ae16dc2dd8189031e2f2c6338c4118664cf44439041229630b23d6c6370036001427684f5109a190c2a184910d52309a2a1c01b000a13b427a83610f5a150c61085a91839150e3d6801b06c2001427685430fd616a42d28c0118ae33bc8df92290f6e421c82390a08fd7006c1b08543198a050c3d685bb0b6a455c00284ed19c231ac5fe8c530b3e01346718ce724521a948438ce5044e1ed620e8bf68a87050c3d680f300360d84053800509da10d427a80490da2015404b82b51f3a03ec086815320ee022c6659087043208fc2a192850832107467245438286029c00d800500aa012404b8f9d01f6044c3df8819290a16ec2da915706c203a42a18c6b060e328a3d6c0f30b7616d48ab801b06c2001427a843500921b443d680e9198a30746358c5300aa025c15a9485237e3e7463f8ca30f7e04341838153011608fc3f58ce48f5b006c1b080a7000a13b427a884d08ae27f460e8c0b10562fac0c18a8d0f6a411c41e87d70386019c26c87ad093a306a546c1830036001427a85b7214245848008c1a905716ec2da91570036001427a89fd181a0d8460e8caf014e13b44268457086a01243688055012e0ad4a428f9d181e304c08680510436052483b8c1b083220aa4fec0f30036029c002804913fa015404b94851f3a03ec952817f29c203324fec0f30b7616d48ab801b06c2029c0028435009227f48158a8d17ea301461485bb0b6a455c00d800509ea03cc0248435205631141b08c530da21b24194863d0c8616dc0a990770116132411f8231188e314462c849d1685301607f818325492fd60a1801b000a10d45fa8bef17fa2fc45f6822520ee2fe4029841917ed2a360918c0493fb050c02b805b13fa2a34602c0fd254a416463b4a8d8036001427684f5109a115c61b8bed1852106466049fd998a006c00284ed19c22ff461c818925f51fc620e8ff88a87006c1b0806101d20d7465140a78036001427684f52209001600d900d0b6a16e400284370ad60fc2002c5b50b6e16ec0028219014e33ac3f8822b044232446409157180a085a053d225000a0864053801b201a3f2c7fa863d0c8a16d431b85b70b7616e44fe8227151a12141f8842b18320cd410b833b0a86092c0fc915706324e822a1cc0d18d631946158c690b5603f40c58542983316d42dd8c8322ae415a546c00513fa088491280a7003640347e58c1918fe16ac5464c19a44a00144fe8227014e0864115824300c20cec60c42438c8a16d431b85bb18be090c1254c198b6e16ec10b82a1066a0ad46028c0d179e31946158bf1031652247a0928a980b16d42dd81f929be4e2a546ca8d043216d42dd8bd120ae30b40fc8263249e311a546c06500c208642da85bb0676303c5e89057049607e417f826302e630124fed225000a01940308219014e006c8068fcb0b6a16ec9318c2513fa092c0fc82ff0632098c65c8175151a2f9c602d19925f92a369128c25201a029c002801b1f96498c4fe824b063232e40ba85b50b7616e4242915707e2320c2158069067631ea4fed057198e31c415082230676325462082b5180a4a6c62c47f199d6089c63640058036403427d8005183e4a1c05387f107fa006c8068fcb19be03a47fa8bf718a91fc63f8801b201a3f2c0028cdf01d2029c1ac8ff50b6a16dc2dc85e50856125c1f884fb08ae12149438c1f09b22f844fe817310a2239c3cc47f1800a006c8068fcb1fea16dc67487f117c22a34795852909f630ec8e3925c951b029c002801b201a3f2c7fa83fd003640347e58cdf01d213ec9438ca524b91fc600d900d1f96001466f80e9014e3fd42da85b909f61214943925d07e210ac1fe8ca4800b006c8068fcb151a0014053801b201a3f2c7fa87f107fa052c60c8ca597ee4a5260cc005003640347e584fb24b9170e3ca904117bd0016053801b201a3f2c7fa87f107fa170c0a58359000a115c27d8ca5183227f43cc879b0fb6334c5e4925707d6302c0e18185066e305a669c3fd02960d644fe903717ee2f341f592469833403400d8fcb1fea029c3f885b90b6a001422b84fb194a30641f8808701060ff40a592f9016600ac0468cd3007a2fdc3cc879b18a22fbc3d8850b0a2a4b44614817f026d334e60d8c0b17d6127485087b5107a1372652c01b1f96331497c926a800b006c8068fcb151a403400d8fcb1fea029c2e187f1000a0ff40a58359194a334c4fe806b107a3f2c27d84df1839334e00d8fcb09f6121460e8c1b093a4be45f54ca5a01a006c7e58ff5014e1fc41fe814b007a01ac41e84df1831312ea6b80a897bf05a498849fd807a00fc01d915917910ff6665833b247900160a5801b0b6a2f7c60c84d910a21eec8258547000a13ec60d91bf18a1001641392eb000a0ff42fb89fc9833052c00d8fcb19a6014c6298bf709f630725fbc16724852f7e00d8fcb151b035c662926b012e4c5a3f8c01b201a3f2c2da85b70b7217942158f2b092e0fc428584fb08ae)) (q (ReplayFast.packedGroup 6 0x33d4914908708323fe4115822919e230d465345e580360d8408a87bf10321ef40dc80650286012c00284ed0b52167c6478c3919c6339c0279229210e135c6518229060a0d7226bc065028600f400d8c3519ca135c3f8430585fe16d42dd8305060e32cc6668c6a822b06e4032811502ee16a48cf8c38822b06e40328143007a012c00d800509da33846498c3d0b4a013c07e919f19de04540db922905fe421c20c85e51ff21f2494545e58b6a16ec10c822303f631ba2a1c01b000a01943dc91bf09da13d442684570a862f341b0820b8372006c00284ed18a616a462b41b980ca050c01e804b0036001427684f5109a115c0dc83611b46431c10585e50f5a1f643ed854317a6425c5ee47ad8036001427a84ed03720d84863804b1b4601940a181ca8bcb06e400d800509da13d43da884c8417006c00284f509da06e41b090c70096368c03281430416179497e801b000a13d427690c70096368c0328143109a115c3dc8543022e2f5417f830724622f3a2f2c01b000a13d427681b906c2431c0258da300ca050c426845717ce150c97e420b8036001427a84ed03720d84032884d08ae082c4fe4543a0821ee462541b98c7a18dc02581b90d5d135e0258005003618f432285b70b7608646418bdb277e085a0dcc005003606e439b887883730b540328143007a012c00d800509da10d427a863d0b6a18dc2db86b10e624c843108085043208d40dc85e51996135c3dd87990a8610648808ca326d231aa2a1c065003600142768cd718d232840bb936889af0b5403281430036001427684f5109a115c3ed885109ae137c20c8cd702ee072a26bc2d500ca050c00d800509da13d488081ca85ab012c07480e7191d06e600d800509da10d40d0cf330aa10196025801b000a13b427a884d08ae10d42db8c211822039c03285e5245241dc24b8c231812167c0c6813d09c230740e4907109ad0196053801b000a13b427a884d08ae012c60880e71836068460e8419184216a426f883d0fbe21543fb86370c8612440e281cb00ca0b541508c0b030606145f58c1701da025c26341a18036001427a81a1184a006c00284f50d46309a0d0c01b000a13d41b08bc9007613b4863805300963044073884d08ae10d4024863d0c8a16dc115841d0a86304c0ac90d50342303c07885db05962fac99e82a50f4a1e845928799208e06e4a4445438096006c00284f5182208ac1b08bc9007613b4073884d08ae05243d641a18096006c00284f518220d845e484ed218e10d402486450c6e16dc0ac8f5f181e176c0d08beb00aa40b46ce8239181a099c51d41a18036001427a843502b201247af8c0f0bb62f2427690c70096304442684570c7a19142db80bb267a0a9416587a512b61fcc04582070472073c606404b8036001427684f5109a10d402486430c6e150c24880f70d4e0684612882b1836012c116822118264c0c607404b8342006c00284f50096304c0a485431792038401d863709da213432184910d4e309422b87ada5d61e945ef8c0a8097150c00d800509ea06845e480e1007610d431b84ed109a190c24886a7184a03dc0538457009252148158beb00ae012c02d933d1812306c3d2813d235106863d6801b000a18dc27684f5109a190c2a184910d4e1b442db86c90342038406d8be7178e28c415a948517ba2f44193832917aa176c5e78307169106860a1801b000a10d431b84ed09ea2134321854309221a9c07b80a7009206843d287bb022e467c17f916d16864864620805720552d0e053801b000a06843d287bb1056050c08b82ff22da13b427a884d007a18dc321854309221aa466e8c73044e4baa415c01b000a18dc27684f5109a190c2a184910f6b16dc8c341a18c6e006c00284ed09ea21343218543092216dc5a1882b0342461c5ee41a1968620ac3da81430342006c00284350c6e13b427a884d0c86150c24886a7014e115c546933d0152001c007928517c64c3c5f6907718a12fb62db8c6714622fb25f1c005003616dc5f18a3118a12f8e5fc922918052d0e00d80050c6e13b427a884d0c86150c24886a708ae27f65f38a8d18b120ae0298143007a18dc00d800509da13d442686430a86124407b80a708ae10d4024841d0f6a04ec3ca92850f72003c08b80a905fe2f2c8b68057179e40ac9b48bd48f6b18dc00d800509da13d442686430a86124407b8435009208b411382210f6a2f549818bd08f6b006c002863709da13d442686430a86124435380a708ae4cf48e182630616415c15a8bf08343006c002863709da13d442686430a86124435380a708ae30845f18cf10342050c0708cd700a610743da933d0152470c600800f04c60ad4942830b20ad1ed600d800509da13d42a18be301c230840a187ad014e410497e47ad8a86006c00284ed09ea213422b87ad0f6a1fae5f180e113fa315a0d0c01b000a13b42a18be30c6e13d442686430922029c22b84350b6e1794518922920ee125c6008cef187a06848c547b58036001431b84ed09ea2134321854309221a9c3f582b5290a0c9c82b85b71462332c3d686a90286006c002863709da13d442686430a8612443538cfb17d2316c66e80e10f691fae3d685430036001427684f5109a115c41592290fd62f1c5f78a8d81c227f68df913717bd1fae00d8637000a13b427a884d0c86150c24880a7086a) (ReplayFast.packedGroup 6 0x6d229bc5730366022c0108491078e14dc09a87f10fbe3e2c20685b7234e1f8c3fa45378a6e06cc04587f713a615dc4eb47f78af616044f445378366022c2b993b913ca14dc4fc8575141114de0d9808b0ae64ee404a8491078e01140108049026a1c5c95787f10a6e10348d387f58bca4bba3f8c717069a085420685368fd71e1ca4347e3a34e085439b834c8fbf1c5c7a347bf942a16044ed47b586da4f022f5c6a7058d12460d9808b0ae64ee424892f10bd6113c8a847ad90ce436c28345eb922615ec48d45e58e2e150e37a919c892306cc04585732772124426bca09036e23e2248c573277206cc0458491089e011402485850afe27a47e98f33255e42bc7838a030abe2e444e28a050dae194c0c98fb4892312442c3857f13ad12464f2857d141110ae37a82ed280106ce2b993b900aa016c0d9842b0922279a215c05b0ae64ee40d9842b25e23e244fd85751415131e02c80550c8e18fc16841b380aa015c2b984c709ae06cc2a189170b0224522a1c5850b0e275226bc05b00ae15cc7e044c780b601542b98491889e3d42215c05b00ae15cc2c18fc113f50d8607884b509d50c96215946085fb0bf49ce4309a3a64634962430583364a7a16acb1504eb0ee458340df81be4cd2105c181027a492a0dcc4f70da504c613d90e082531c6c2f540c9800a0f745e140b1896206e2030c0430b7616e4094405d8d9a017429a405f800a0f74922405d885a48da00dd28d0009006603180d7000a038406d801b00be49ac5e386a7056a2f9c5e882d517ba0f4c2ed801917962f34080818100ba01841ff91bb247d018616a8bdd000a0f7432185190a2a2f945f084b9087213c4955405d80be038400c8bcb00c649ac06d8bc700360ad45e886a717ce0b545ee85db179a060402e800507a6015406b8bc900c214545f0843906090186991888880bb00142da85b7008e0184506401980be038400d80db178e0ad45e8926b0d4e2f9c16a8bdd0bb6015400286cd0c8a1b442da85b7179a0064022814f00ba2f5c1c38b5906e22f6415c81a3255241942978be5205a061c11b8ae300c316fc5e7405d80be038400d80db178e0ad45e8926b0d4e2f9c16a8bdd0bb600142da85b729be2f3c2df8b968033038402f8bcd0036036c5e382b517a249ac3538be705aa2f742ed805501ae00142da85b700c2537c5e785bf0032283408a8f9d17b206140978ae28033017c070801b01b62f1c15a8bd1179e073c002926b179203fc0b382d517ba0f4c02e8041011a02c45ec8185003102c600286a717ce2f3c2df8bc90da216d436482b90346419419b8be517aa0ca40c38307155901865e68bc902ce0ad45e886a717ce191436886c917ae0e1c03080b117b20ae40d19065066e2f941938325182a061c50f40b18b6e0dc40c28b591442176c06481b917b9018615a8bd10d4e2f9c02a85b7022a2f641b8818511ae2d645108f9d0bb604c457f8bdc80bf006c074805f01ae00141ee86450da216d42db85bb0d92010c8ab820b198a02c46358055012e0ad46598f9d18fe03ec03085bf19ca314c1c38491218a04541b0832b183a330c3df830906e2061440c88a1155209d40d28ca322ee33a2248c0e90416006c00285bb0b6a455c63580610b7e339466282b500aa010c04b8f9d01ae1b34368810d06ae08fc04b80430d9a16dc2dc82b9019a131c0d4931d1eb2055c29943619966010c248406181d216ec00d85b522ae082c6358cc5056a31fc0e780550086025c7ce80fb016232cc02f83610fc61fa43de806118721246862926d183a0c24088406180be018406b91c886c3073c03081eb04c64842025c05f00c6012a105c01b01b6082c3548c06860b40aca7b42d5896a06e2121c00507ba2bec2ed8fbc8417025c32192750ab506e62db85b9236504560d182b9019903f636686c08097012c09340a787a60fea032c7f50249012e3e4883b07f5006e07380e917e6368c6478097003649d4649401b8abe4032002c01b009600146d1836105a9001607e801b000a13b427a884d08ae019405387ea81fb006c00284f509da029c8638637109a190c24881b900ca050c02584570b6a16ec2cf80fd060a086408a8a8d0486082c3d287bb022e467c17f8c5b03f61a8c82b921906763102121c219045608b41138243190d045631b801b000a13b427a884d0c8612440258bd30456045207ec0a700ca006c00284ed09ea213422b80fd151a2f949148bdc81fb006c00284f509da029c86385430f8a18dc42686430922019422b85b717c6135c07e919f03121ef491f87a70a164cf47958bdc89af006c002843509ae336483b8c3e89af48a462843058036001427a84ed014e431c2a18637109a190c2488065028600f422b80530f2a107408a8a8d18b61a8c62c420b8036001427684f5109a115c03286370c86124408a8a8d009616d42dd91c304c6316435194b929d104565f486a317cd029e0dc80650286012c00d800509da10d41b0811502a641dc84380a70416014c2a191bf10261ef42f285a90b3e323c6718ce70a42135c2a88ca30e3208a418283648bcb006c002806506c2045410591bf0f7a029c2a187af09da06e421a9077210e014c0a98057028600f40248ce1083242847fc8c01043253b208ac01b06c206e40328143007a012c00284ed022a1ef42f28ce1192630f42d2804f19de))) (q (q (ReplayFast.packedGroup 6 0x27b20d0c07900ee01ec03e94c3048e19dc3fb874700f201dc03d807d1036189c457887b0342029422d8f1d11a1068640d88af099a1fdc12386770ca603ac03c807700f601f413981e712e2234442a896f1f0a06dc48040398fee194c01c83df126206844c643dfa07626520d0c5b10cee194c3a382470342231c457895f10f61334434839b03ce3c7422d827280731fdc32980eb0072230c4a5892d12b2253443c839b1e4a079c12482e7115e22b443d84cd101a219c78e912104de5284a75830f07be08b40a290151f010d3e3df868b0fd61d2c1a747eb85de52bc1ac86f5008a011c7a2838b0092269436e881b115a219c8448507135a14e437c87208f7f011402387bf0dea1fac1d08f448fd71efc3f5898300921bcc3fb865301d6269467e894e8fd70e2c21547bf8fee194c42687eb0f7e4dcc4b147bf8cbe1efc1c5927f04a6260a3dfc8890fd619dc42687f70ca61d3c86c88a70df21c0437f87bf131227d44f882f50b6e451a3dfcf1113061efc4d648898dba1b7c3ef487981d6011402486f90e0225749578954909b03ac42683b7129d2136075894f077621344c148558e0215dc35a484d84a63f24484483b8cf64f52415c24d271d1fde7fe89908fd703ac4a747df8d1625ca3dfc0eb1f0a1efc37f942512111efe0758f85121244742bf858714063cec4eb448d876e447a22ecf4d1e2215fc1dc86be88b3196c3f541c788b2011402193c281d71fd44da87df091a1f7c07586e7009201140e3845d21d1071e03d807900ee01f40d981c7114e3c4480887bf111a250a3efc0eb0dce012402292af211201ec03c807700fa06cc0e380430caa1efc3ef901113e225dc3808f991e4a0e6c3b589dd115e22c4316907927da21ec2668791141a272478e81e704e6118483f8a028fbf0124075908911721e3c79287df20f225ca3efc65501d6422436e881b276a06823dfc87701d51236075804920f2123209dc04f02751eb68b787be8dab1b7485644d7873a2332246c88d128111be1d88d2283433c943a7839512bd03ae0e38045009201ec03e848d0fc616f423786f90342271407585f50c42223449b87f5139e20ac3e989c109ae140c2af947903ce459c4b344d780f201f43fb40eb891a06843f1846f0db2071c37c807900ee0114024807b00fa06cc8d389c90bee404445d882b10ce273c38e86ed01d506863fa87e308de06842fb85f510761b640e386f9008a012426b86d50dea1eb450b90f50a0e22b429c88670e420d640da47ad8dea01e4022804900fa448c3ef46d5834217d43f1846f0bee135c41d807900ee010c023804900f601f436a888d0f5a24bc4bb912311a215444b780a50a7a35142df8d268f5b11bc41d90f5114e3c4445784cd0fc606842fb85f5038e1be403c807700f601f40d991a70ed6250c31681e707363c8c47746d58fc611bc0d085f70bea1b5226bc7e308de068441d85f70bea1b542fb85f5038e43d44538f110fa6135a327c7d31f2243d20d0c83b038e11bc37c87e3111a193c0d087d312721fd44f185610f5a51e437a81e712d51ed60f39478834320ec0e3846f0df21f8c03c807700f601f40d9888d0c9e40443b783b30fea06842af87b5142e250c3d694790dea079c4bb47b580f20114024807b00fa3f4c2a885070dea1ed2327c82b0fea193c4a3483b8fc611bc36c81c70df2011402487f5140a20ec0d0855f215222bc456887b10ce213438e85390a0e1bd44b89121111a24f2426c7e308de17d42fb91a7140520ee4eb884d14064f440e387f5140a1be403c807700f601f441d484d838e1fd450286f900f201dc03d807d0bee20ee41581b328d120ae36c8045009222ec45c88670f1e1c7487485390abe140a40ccf1b1e7251a23fbcfd30aa1193e45e88bb10f6219c36c80450092448438e85390a0e1bd4376897c88df12344e68b9108de134c4f084d1278e24840db88f288df12343f18b910fea22344a28a19139a01e403b807b00fa06cc2b090e911621e4445784cd1082193c83f86f512f2079c1cd88f31e46029423747e38d1626923d6c6f9008a012436b90f50f5a22b23e9c57b28d11b568d38a1689af469c4ee448d808601249f680770086012403e856b08924aac24643cd8ae642ba0e3c3cd0d02025426b81c713a11a2e02380490de2175e32c85d6838f15ac0e38f5a89af0f343fa8a1d079a1f4c34584d6834301e4022804900fa068428144d79436282487a88af108201e403b807b00fa135c978916f13ca401c47c468b879a01140108049255e1b9c34585091412157c2b6856b143a23e44e886530fa641e40528fdf14261b743aa88af10823d244f2844f0b2221dc7ec468b879a135c49443cd8fee1a2c40c86d5079a242236ac079008a012403e87e28d171fd434588190fee0114024883b0a0620ac283855f0ad6244c48d86d51192243c85488af1082401c44688fc907701e403e940f0aa11a2e40c87f700f201f4492868b0aa220ae0228049268a4fa240cc7050fee4fa448447f7933e06dc46d4459808a010c22c47f58dda15b48cb47f1808a012437a85088fc71b1c38787df8aa2141a2f5cd0702d236e229bc1491b9d12462ba8eea869f0ebc21541b585da52ba06cc08f01b20d3ca4441b38366022c2488537036a032c1e380210ae64f1ca4c840f234e08542f541b5892214dc06583c70ae6) (ReplayFast.packedGroup 6 0x22c600e935e914b007481548a1803a3d4a30cc01d0c31226600e8fe2911b00744524889803a427a43cc01d21250da600e836890d300747d0444d803a1132225c01d0895219600e8f9c90c700747af4855803a3d6201bc01d006d022e00e808a909b050466747a98f520d92424c6dd1f5920ae00e84392039208609f81248417040410547f980a6218a1ecc71507b1189e3a286268fef00fc81c47f18de251fa1ddc65f2885037e02680de84eb0eec13a47eb88764732053c417014d045607781148fbf086c99c47bf81b64d9a344c58f0d110be617c93e286571bd419546eb8dea466a330c6f52191194637a8e768c531d1c9d846078dbe4e222e6c43b23b1141602092da803f12842d2904909ad001e230936b0f4a02a40038013003d11ce37a85cc88cb2b04557839515390ffe1ff8ac30afa2dfa1ffc57f0af62ad21f8c651073e0e7457643758f1e3c9c17391dd0c520dd2014c05500b600a4227945c8603056c239420d9ede06e20e8c6e30ecd00a60148a0b125606dc47d4029860226840148075132e15ec0e88f3d12220fc410687bf0b3a1fac41085391032248a106c9110ac6232a0e8c1d113423cf441541d19342265c2bd867506021d1c02d80590052015403a845709a6110c1f885050c0e39d46d48d9f1b022fec6cd88491096167423283d3082e3c4c45e850b03a2451480883ff0ff20832303c4d30a0a115c02b81891c16119c9338d0e8a0b015402b884c8603268418085050c0e24544b686df0cc222e43c790ad0fe2270a330c57f00b6451480889df1e1a254a303c3010cc2268430385650fe22382303c661134215ec28283010f7e167430387f112d1181e2bd805b0fe2181c4e5901111721e3c87d88e08cc326842bd85050602015402b856109a61efc7068da70b3a062448186df204a42b429c88a70cc23c443e989228a0b268418085b50fbe158428289150af61bac3df450586021f7c4d085610a0a015402b87f709a6213670681891b4d1f7e28289a106021f7c48a87f7930e226447147df8fbe3cf448847df934215ec3ef85b50bc914164d085050fee2444415c1b711c11fde4cb83011342158417786f50e9616d42bd941f0f7e16747b686610f11141603780230cc64f947968f5486030c0428289b68dd717942ce45058b6a17942ce944a86030c04282892712461e1c86545058a0a28444db466180b6015c3fb45058602265c4db89a10a0a261441589648a0b198437590cb00e200940138073074a07dc09085d30a0a1cc44d8482ba19615ec1dc8fd111723c9c878878711e90c064cb890d136e26842bd83010fbf16743ef87be86031f4c45d88670af601c4012802900ae1fc44b28301024243ca3f8c4491f6d0c0629c86eb0df216d402d80550db620ac3f8872105ca0c042fa8f6d1aba13d4859482b8a7228441c586750df2009c03986db0fe217d47ca81f72906237c88189849043016c02b854b0fef1c2429a47f58296052439047f18df247d4a0a47eb80b6015c28087e38d8e14d23efc05500ae16a46d481891c1d1efe02d80551b5d1eb61769146898b0b6425d4309839e0c2225ec4c5097a19223c0c1a7026d0ca637a83288eab052c0b685a703851c367c184c526ad1b8630788208d333d3c06980cf09d6027434091ac8d17007493946698a32417a0e2c16b0389170e01d85c2824f06040934651a29a29222efc3d3082e0f922ccc41f008203a40a4879489af06440e144aba65a49d4281446f8956482a215c0e101d2352a1d5c4c122f50e367958411085e14021bdc70920e90db6373850484df03845ef416f871a092417381e70dc2194445788ad114e21ec266880d1e9a3c7413794a104e653ac187837b084608a40b781452485085e10a938d07b1071e6ec81731a7d06d607891a2834310841f0402182d20082075c8d91ff501f67bd81ca80f705040934079803a022c815823f0e7501b600e80f71ea640ac39d40498cb2184c9bc404786a2221c1a94043803a015c833403982de4b12010c03b01c24b8200fc04108c2107c866401d803a06d400e842b071606843f186dd0c9a00843aa88ad10ce007c00e842b06260d644d6803913761f8c37a90c31eae26a2010c01d0abe1fc200fd089003b258c01c89bb00f601e4036836d03421f8c00e85f500f601f42de8621003e260c89486a50d32008449a88652109008602180470bbd007e38683aa803b00740248982803b1c4433e8079003a007c4d485ed00420f047df82f526920d4200fc0eb003e01ec2ec8217038d01263888049134a0eae32680eb129e4dcc075894f0cfa0ecc1da87810b262422024c04700924dfa0e3c711078241ea010c70d0cfa008403e85ed0b3225ec205406d8fea26d43fa846f0f0a01b4894865f20c20eac0e388da88df00e44dd445b8ec219a41d443df8dc2443a1a7c2e722e901de32d86e300ed00e601c81a18fea26d203bc7870ec501161db882a80731a2c1a787bf0fee03ac01c894b125a25640f380eb125a252c3a58043008e11bc46740398f7e0d3c44480390fee01dc4a0892f09ae19dc329881b114e3c44022893b10aa24f2022c0eb008a01249578f85128a23f437c942480ef1efc1a7888900721fdc3298045009206843ef839b1e4a229c78880770df21c0450792af13d901de33b876900f201dc03d807d0d6a509448e8fcd0f5a)) (q (ReplayFast.packedGroup 6 0x281618f8298940705247bf49fda7b60eb24fdc6370c8a0a724fccffd2882156a4fac27b051a19224f8c6370c8a0a6a4f6cdd302ce38c24f4c42f082127760b389dc939b055c85d44878502121c4e649e785da0ca2234c469115d0a46148933a93cb18e49e649e38e624c6a4f0c0f310f1277e6e48b7c93bb264c4edcf7b237d275e0a292849393050c5fb48ab829222aa4e2d31903b22722166c3310da6191416649b193962712445c0e713610a56002829517a6322464a826b18bd0b36166888a93ab024c06049d3821a2192332c22f0cca0cb24e8c1911ac1270e02789c2934b039c4d249cf8302062c0c68e3c939b0f74002828f05260a042e990fd0c91272e1158223045225e472a49c592f227124e4c5bb0da525e610c8f4312f12716112822d1c9d0f9e01f85bf08460f9a4e1c05300a237d24e0c45f175526ee02c8231011526e698591611a2924c60c08df6925724ac49849b5807a49a229bc14b0a6d25c664c86d29277015449d496f92de25c40c7818b1ac106660cc8a24936303840748d2c935b038407480db1a01244e385891293530154076808a934b036c0748d8680fb050c03e8116933f267c7498e98933f16ac2d38e94933b089c81b4999846e08f4194499781c2036c67f49958b523a5a304c43707ae0c94304840c840b08a410243658d0e4f3a102c14523960d920e6c1cd0409264e0a181c09323060c985498f8b7a0c92497c267125d2136027884c81830304823904e91ab16ec31b86d1220e0ca2417c08d11a916663dc8598832f04040cb400d828646fc5fb87bd001a20bc1f0498d8302450a4c4c42f0a46261e0a985509307010486649818ef21e224bec0e50f1a1e6482387a52616134c05443178dea0c5c36940b5850a02d24bcc97912fa08ac10e8e6892fb25e473082211cfd25e610f822d045239924bbce6b043a3a0205fc1c1209202fa3e0c7c10bbd198e9d58f550cc60262409c22d27ad204611292b91022204c3e187e525120492448ca2f014a2a822f5c5eb02f222424b9d153149117ae85285ea92e337ac0c48d6e92df06140c181811ac9003e152800e92db05a40b38d0c92d7060c0c081871ad125a65558b35036e29224b3cd89093a3a424b2c22504523942003c41f000d0fa61f4803692c715ec33a8653072a09246ef87530d7a18a4457496187b600da2e8c7850ba1257e37a85b70e2a4672204c707081125762b690aa92b719549ec49598a92141a471c05511c525560eb81f692a71094627494f8d9614024a6c6430c7a13224a5c0f508664c524a3c14b20890a1e0ea82b700b210dc2e78f69050e112c87e479d8e8a1e724a2c6f521d5250e229845511952506a1b8f86927b16ac720493b81de022a49cceab0b563a9a49bc05700b20d3249ac1671bcd24ce957832506f524c68dc8efa8a8b14542a2426b84d624be2df8af6925b1c24814492b8b4a168c77a4929808200fc01d8d248af315f42bc8bb2924f0ba45698ae10aea2b62174c2e90afe15ec2bb8aca924b37c40c48d7292430e3c1a7491d9ed2445a48dc45308aa00da178c2f103f1244e37a83670e750de612683b706f11b0e22986c292230bb41b38328921f0fcc41d412f842a04ba47dc31903ed236618d921e91a3099c92848c581c205a4105488f81fe53c213fc0f504fe220604c9336904300ec0718ff88393072482188209033169c0a5921c8a8b05042a2906300f5203e2bd881886eb0e441ba41338b1204ca342d30d27ce04da0cac101032a057a203c6ff080e3f3455e44078e021bfc5c24257a26a2c82032c22d2939004617691f0801f08748d887b1017e003c0088064825f1a148af840701960f1c168825b04ae232c01b812f225918461db913e899f08dc8f84361885a0d82204c6e30c1a223c90093cf20161ce421c815900d9084e38386111a5105360a686e48267448c7d782350426102438a8685279e234429794490266054c22688e3099d11ae0528841099a449c235461980aa03b45674447888e0f6a2e3d0811da511b636f880e87df269c4ce89ab11b211b44d9856d07dd11b61f7861913322674236856b131d11c62e389a288db194c44084711e5e264a1f7c619133226744628f33132600ec02083ef131e110c32984d308da220642088af121d0fbe01f8041115211242b9858b137240446d988b913461e3c1f74619933a186444088d98abe11644d9856511b122064d188fb1101231622c89b28c331864440c8f9136518664ce8619137215dc80888b90f1e22044c9844f07df231448783ef131d243e3298561121d220645e884b11762254440898e8c332314488898f08920fbe2b583ef216e153c30c48819102479444f49118082194c2b0891113264d5489e88949223163c3bd490f8ea623641ce8397073e25844c0913312652426309897483e307c48f149019a26353c28a8d468b8f19342e3884891fb227c7cf8f9891f700fc0208db291f3196c3c38f8691370c5436945c7a0d2171a238c03b008211c22e3c03f00821b742e347cba1ee03020cbc197027e20843e5889a91e7038c10e8d7b1b8d007600e90d491df007486248e3803a40b2470c01d1dd91b0e00e86c291b7007499948d7803a3bda35cc01d0d71234600e90de8ba300742e848cf803a442a466c01d1fc9232e00e9182919300748fc48c7803a5062461c01d1fc1) (ReplayFast.packedGroup 6 0x3b2c5ca8b55170216445bb85d9076e2c3c41d8877171e0fe475f90d30826104475d9079006a022430e8b8d03f2272a41dcb9516aa3b2c2c885d9076e2c3c34083b30cbe18bc16c94508bb32ddc5c08eb1288e069c45c8dff0f1e14544248ebf171a434c83c4441991a2e4c5ca8b5517022ae41dc85851d623b441e785d910ee2bd45c78655049219bc2f743efa15e2daa1ccc0eb1726299c2b38ffd16d503ae43480ea84ff0fc45378af907322cea075cc9304fe03ac1ca8cc281d7324c13f83951d9632340a585ab0e323b1476a86a90d461a4c7428ed301ce08ac214844107de16740bf80eb0926438c62043ef9d0a08ac38c84e1096212e49c0883b136234f41f790b922b6099c6c885bd1ed2395a1cac39517da2bbc1cf8b5c872b296c51a839514dd330e76585a31da1330676585ab1d89329665285a30b4a3bba648c59f1921328604391848c07169c2d48ec284ff21a41318c9304fe3b2c646814b0b56168c38c8ec51da23b5435486a31d0a3b4c0738429088117662ce9429079d110611582d7100e20e430185d926fa0fbc9758ebe84ff156c2278455089218fc323844119263284a62865f0e9a4a7413f938b09262c1c5378a6514c6296c5308f990ca633cca294b07960e2c4c1cb8a42994332843c44caf8af615dc5ba4ca79dfe168c7814ca59f863bf2650c55b08aa114c4659146992b0ccca494c939ffa324c2b2856316e1324e530856114dd31be2cf8c6e9923169c2d48ef0991b1e2476a4c8197262bd41cf8a6693ab036c4ea4c77a3ce2e32637c5a71e0128be5aa943d172528b65c98b5507222cd2515ca2b145e17dc5164c6d81e251aa61fc693187d232632f8fb887870f0c4644c698c72319e31f86b098cb0a046c684770c91317e5878b35172a508c5aa4323815e0c8a62bd1a50d61313e6278dbf02d2342a627c17302ce347a625c67b1852526a513c63d0c6e289c3554c47826a31161e3834c8d3303c434c4c4382b24012620d2c7187f1a743244c3d8cde19d49fa8f0d176930d621e84390d5d30ce619818b030238ea619cdef030a3812615c43926b530a621e84390d65308e0028423082e336a610c5f728f12a362308a8c983f0ed43034c1d841e0d3260dc6431f3523062c5877a85bb406c46042db85b60b740454c1985be0b840454c0f8aca43ea3fdcb6b14ce2ddc5878b3515ea2e3422187fa981b0f7483c40c78d02031c8894bd58c7e11544f292750d612c9e79486109047208c5934bd18af62f2617386ff076e184479494668be7193457b416f915e05bc2f9430997aa2f345e48bcf06122f42605d203075d30262d28bdf9bce05cc6aa4bc19df216a42cf8efa9697366415182a71b0528367cd8f2f08aa03420edc1db006d27465ef8dcc92d716940e148c788aa231a0c4c96b1ae206246f6496b830606046b3492592d624940c689d0824f04040934823978a2d8c5a588231781135e06d84d6803f03a400f4537828614da2bcc57f0af1102632d8408824f04f409341c5830a0712265ca0d0995301e39b931e91f708e447d4c05828251da10bc715042d01b621c806c86bf527c1af4b5f8d024c22330c6fb0cc1170e07085c2833f3a2c714819f1d3d0b5601488d684eb0b5413a83b516bd2f4e04c8bd29363014c0268da08997190c31e84ca92f325e44d84003800648fa601ca7114c615ec533419581260652455c0e7045222aa58cc5a916312f4e5e98f54800f0384003460b864a182c7954c0192be487a556cc0118062ab40b58dbc980705d4600cc01155a375a600caad02ce38d242cc149027a37e228dc7010ed6216428d491b9236156a441c03d11052fc65f88181030e385a5fdd4cb1aa605a47224bf7875e0eb414783289767038405440e5a9924fba071c0e301ca3a5a09dc13b13ae37ea4b6c96d1766370222dc45b0dda0eb222dc45b07592fd6112821f1c95265e073899697e705e40ba8d0c97e337cc0c68e4697db0e4c1cb8af897cb30545244be39bee450c6e64bdf82e634ca5eecd4b02e637825e1cbc31bca05b46e04bdb95462abc560860715552f660b381751c712f4e33582810c91176e2ed8ea0978f41646464a1b99ea05b462d48939126286c0b6817b1a092f0e0b381771c892ece0b98d208bb7399c2ed8e90941f3a5450780dd1b4d003e06e800e97570ae47c14b979daa05ac7224a0f941e3a5203cc0f300f1284627b8a1096b32d6471f818b1be52d660c28e08968701d40388550964308a47fd4aff85124eaa56ccad91aea06246f94afb9f5221d2571d4a71d412b660c181811ad524c64988e2895a737840b38e40959f27246e64385870a0eba565cdcd02ce38a2556c17702fa05b46dc4a2582423ddc0158f5507d1284e90189cc941f38347528e7b1b4e003e09f800e8927124c5098d3d02d238d2249c16b02fa283a225c6370c86122a1f4c6370c86124a178c2f11ecd0c8e22583e912c10bc61788322944313c42ab4a1f8d86156a50ec2ed1ecd274e36889d293973b4c2df8e568ffb296c5218a490c0e29ba075c8dd01d50a2e14587fc936326c44e58e4d044e39fa50dc8931b7a05a46844a19955e0e5c5604a17955e06dc5aa4a15811246d21f5c3eb1792059c5e64a1382f605b468c4a1183720c544e64a0f82f23472181c6d123e22aac55d8abd04860c0a506d229129928261c7839d16b9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23f2172cb910dae0bc41cb82e5069e175a3f8c6c90ae633f23cec14101861c2c3ce916b05da1ba4a72909a8f3b0bc4385839719c60eb465690d70ea745d49c286df160905061cb80c302fe05045c887290dae151c1db85d7963e175c329864d162e41ac59145d78e9e229c7888f9922de2c6a2a3cb910dae0e5c9c282e712be0b961cb8b05008a0d3c8ba86530c9a0b9459f87f1168d05063ff860d0dd20eb467183971d5e3acc21486e90e321c542db86e70e7e0dac19d8f77028237f46e8854720c64a2a286c5110e390bf65c08b350a1a1b7c3ce42b9a976197c1448bd318ca31a2061c8730186299a14eccff12d9030e061829d240a1e2467782b919f10a760618ffd059e285414e8aff0ea6175c1d283a30ff60b8c0ab82fd02411d4e0618ffd053a2bfc1c58b91059e2d0c50a85d70ada1fec3a982d9074e317a3a9c3a905c60c7c08e93951235175e3c4896d09e22fea14ec0c31ffa0b3c8b7946b142a1d4c3fd8789053a30a44b684ef09da289c05c828f0bae52ea3fdd1ff0ada27e467f45d78bae312a312c6251f4d1d4e0ab84f113c6156a394c6f91549142612c943e88831a04876439f82ae30d42a842b9888244cc640429da01a33745fd40c38572164c0614273a8e24272061ca6711f2030c04a8a0b057209cc14e88930a9a153c2c88ffd0ab6287c31c863f0e510a7614e827317d90a7613980c3012a282c1cf88930a9a153c60c829d0ab633d450f439f8a9a153c0618a0b183209cc15c865f0a9a16447fe829d0ab636346334273818613c428482730bd60ebc37380951e6d09ce0618bc50a122c0c1cf84f109da157c3738095014641e41398f3716c909ce5df8849115e13345818655049209cc0ef81e712222d32284c6e70186025479b80c3178a2d94276809505723ff45d785910aa641e45db939116522efa061cffd0ea6142406187fb10472fb45fd47fb8dce1c949ff889328e2284a3a9c50901863ff427886e727fe0fac79b472f99261d4a318ce5b0cfe197c636863123b650e2284d3870185121e34082d927350f6e6ec81671c710bc638086ff1771030e47c82b90b22030c1788bed075e124a178c55b08a640347fe854d053a2fec4ab872f19b10a762ad863f0c8e18e48068ffd0dce15342a787310e4a0bc450f8a111eee0c5c933829c85e3224c55684870a11030e7fe82b90b2213b4278907907b62bc41d78cef0bd61cd405c93ab016e020417887fb0d020f1c06143db89e213b415c85531ffa15342a785910cbe208c4ab8d0724ce363460c92010d6627a447083db0e5f0b840378d8d015a4e6c35988b10e5d255e51683ad19dd208e15c85911ffa13b483c84f10abe1b9c2a6854f0ae61cc43928d0128d6208c16f82d9183227fc5038957131619345584823a6de19b4340867b1a0a28b44118cf1114e3c4467187709a0341e41708d011a0b3414683c3eb0f5934166c6936f0c7a1eb2680c2e10102197c1d689c50bd64d946c686ae964f0edc593887e99ff224c3ad85ea99f32e4c1cb8b5487270e2c1c994b315e933ae69f817b1da918c60798c6d11c2306431893aa98db400c93342b998da42bc2a6916f0aba18e431f82b90e531c94394935c8573157422a864322de1b9c6758cf901de0ae40684b298b621b747d38b28926b24d4723456f8ade22a267ec6cd0d8116065c08b950b022dda636c6e70a9e45bc2ae90af0c86278c6368cf983624c040d64cf58e525112397c63d0e5d33ce2788dd899e3324c42490cf168d33be71c8bd902da37642788ed485f7097417d81dc99d74e7c36088c6813742bc059809b0ab91b0636886c093c731a44f184e0918f1c2c2ae88c7213533a6114819a99c72d545ca83b7161d338631c863f0d55250e2ae89430d8113ce2798ff0943f13c450f8f768ff71d1c9fa87fa889b11344b04cdd99b2156a502c9fd140a0e1266cc6390c7e11249d64cd78306462a652cca51c85334e10f82291ccd14ee29f853b170d26be12f80a0933726bc29e899a8c2f1b24366873e8c2b185c30a808a83af075ca6e48058122024c68146a19e9e1a8434b93588337024c0cd880489c318e431f86ae828f138433f9307244505060a081471b690db67e3836d0f11333e7438d93054a39c2666cccd030a365a666ce3d031e35ca657ccaf139e37c40c98dea998b18ec32086ae998703fc9a593ca816b02d4142802d270533062a9859124c21922657c1850302381a4eac18313a9329e0c181811ac51ece0ca87b3259d329670988c51a9d32466578b8b0aea2dfa174c2e917762b842c18bb696c741248b04b0199222bc6580839f072e2bc2580cb0107262d8a649c64d1e113246547935314712ac61cb8044954b1bf45dd4a9f95622b8456f8a9f12b62a92637cc6f1b551cae2d4872a98df16ac6d34955845e25549c64c419aa2168c6a64bed9ffa502a0bec17902fa354a395c99f0b4e39e41528da48e471cac39186d2869b08541a640c181b603022f9c6550be52c763b590110cea19dc58e4af98dae4422577d1ed24461aba075c05f01d52bb67b4903e945f324465240eba01203aa4e5d15322aa2bb24d8c6f527f9180e3018cc090d32e3485b8b6a90773cfca6245d998de329a075c86901d511065c98a6707330e7459a41f9866a524a075c0eb17022e545c98399145e323422081f91da2160415d8b7683f3) (ReplayFast.packedGroup 6 0x2bcc803908f16d10d3e919862f20460e345b4420f8cce2da2096c5470bae0114096820f167a2ce429e846b1ffa2cba107c045025a15d4178916f0b8e1bb42b693fd0752083c5d1853d0dfa1b6c7fe8b730ac6134c2d6887110de212c43388950e3a2e7c2fa867b07b21c542f683f30b41083e17883a907160114096916f1ffa1c042ba83f9069e158c5a7820f06d90d3e38086750aea1dac45f87910bc2181c1a78b5b0a362d3a303c7010cea15d43b588bf0f222c2428d8b108bc30f6438086750aea1dac45f879116da2e6c28dc53d1e350fe638086750aea1dac45d8867117a406442583f90bc222541008b6f169e14f436d820f0a361c84584812306b23112204c7870cf610222ebc8f905e10db61b68b088b8f04bc178412d825a151ea4a82f0825b0bc48ff916f008a04b42b18ffd16cd04b6022916f0b8e2dec1788b310dda15b49fe8547025a0ea22a3c6db16fe1c0464883a516a2083c585868105b20f642a385d68b8f1e1c17845818b563b1a178c87305e22ccc1788b3b05e245bc02285810aca2cf45988f9911721e3c8748b3723ce41aa2c0d16f008a0bc42b28b3d16622cbc7cc8653117a22e4420878f1e9205e4895446b8ac6203a1c6c0bb1ce90b761db82dd28cd0bf6269949085e345bc0228c9105e21e2417e846b27ba0eb4504838d0bae22e43c78c0f1742277c29e8ec113d23b3a235cb890aca186a17ec2f122de011464893dd075a28241c682fd16ea2e245c3856505c90bf62358b7d17420bf47cc86db1176219c8d385f51f4511ae38085650dbe43ec45688a710ce3c447cc876b16f619dc7d193d116150e366488b7f17462e2c5d286db0a7a1594812846b19190bc68b780450b020bc43038a09075a324430d85c70bae22f445c884b20321e3c87d8b7d173a1b9c47e88950bc20e345b845d7a0223e645bc45c79922186c5048b7f174a2e7c87d88af1096406444a889f0bc21b9c5b9838d8bea08042b5838d0b8d0bc643b82f08b033e3c178d16f008a324430385810c360bc49ee82fd21f6229c2eb8f11163a2dfc1fc8b9e8c372e2c5c48b8523e643ea303c55f0ac6159479e8b708b0345bc02293dd0c0e2e2c5868b53076e1602303cc9105fa43ec48785d685fb2e9458982fd16b9175e45788a710963c442d087011f321dac33b8b0a8b432dfc58a8679094a3ff45b9458197122d4c58685650c0d151e29e88bb117e219c3c88fa328c616b2286c6771bbd131e5958397167512a65a98921161911ae2b58b7287db02dca3e80b887270e4c0bd816d1a290e4e71381691a610e3e69a817b02da345a1bcc67107f2212c80c84a927be17821b6c3d916d90d9669f81691c710d369e9829885fb1c0449042f18e021c0c5cf42e5a8d23e4489d4215872e159c31242119ec61042107c38f164d0116439804483c31b3c39e4045808a299a061c2f527b501165ca8ffd0186011489981e103f30e8c90241e1990245bc5c98b8116d62ddc2b3942f2255030e022812f008a030c1d88fc482834e941ab412f8ada04b67fb8fc882373b3c70185131dad030e9c3804596aa2e547fe80450dda030c2b6850107ba001432d8f8702360db47f383150da6047418f831b292e434c1c99173025a2e44394812f078e4e5449b891a825f30f4671862b1f2e22f445c8f27025e2bac58b9427163504bea05824d06f2156c3238141123607741a3816d025d05064ec89c70c5224fa097c55b0c8e24dc76e8edb1a86246c2d081dd0a2a0d2c70240c78cb61a041e382d92046514406380cb0eb64e6ca1581e0823701140968b910cb61bb4061856d0a023e1c7f3836d07260ea47fe8c5f07ba001434083c705b24e44a2680c708aa114c2638211041e2bbc01b83ed023504b647c804596aa2e4c5ca812f025a030c17883b3072e0f1c0a08b91069a1b5c0228b250bae3eca0a0c3c705e20ecc0a082ed0dd20d9c30f86e70e16451c36081a7243505061cb87530c360b9c17286530c9a2cfc8f38b46825f04b406183b3078e04bc5c887290a8d04be37387ff0c1a07e2096c141025a04bc1cb8b910e520bb410a82fd0c961954329864d0f120d948358afd20460b6412781f528590d965af8af685fb0e5c5c8872905da085436b874f115e229c78882fd20220d9432c85b50ae61bd41cb90af0b022dac06593c70d1a159c81184d1048a11ac57a436597221ca41b242fd914e3c445dc8f9922de2ed210ac6d727c208549cc944d113a1e3c38f412f818604bc329864d10d104be0968b910e520e5c0a0812f0dae030c3a788a71e220eb43c48b8f19763b3c17e901086cb229c78888ad10ce22bc80c8b8f17022e342869010869b2e4436b8397270a0b9417386530c9a2cfc8358b46825f1b5c061871527c23c3410a8365289a04bc869871f115a219c1a6471f90361d3c32a8af6869b469c2fa93f70e3e141c1ac921f069904b60a080c30eda477c8b5911b0dd2015c096861311c21a9406383af12391db60a0887705e20e5c06183ad0c362e3c3b686530c9a31dc5b5476d8cde16cc4d086b505fa15cc65a88c68c371b7c59a42e5a70a4364173866f169105061cb814105e21e745c886d705ca0114592866f0bae338c86c450d8bee14342ee45d78caa194c326861b15d501161cb80450cee256c1db824d0ca61db4453913b0abe0aec79e8ba719262bf45d48bad2776)) (q (ReplayFast.packedGroup 6 0x1d7c7dd430d8cfe192425686b086072a9c5748aa10a1a2b9a007c869123a003c70f81691a5505f627e86d2828305041a8417982fa33aa0bac1750ac615945644175958a159c56f405d80ba0ea40ba928107da49b20bac30302f2017425d83a905a20fb45f68ffd05e20b5464580b9016e4eac02680db0b160f640409255005a05d4167853703ee2444254862b084a0f6c4c087030b4105e60bc830380ba0ea4902417980ba0ea405285eb092613c40bc921f05a21b044c087890b1e1dd41488ffd09fa42ec650850f08e90a4649f8936833724f4721415d805a008c0158255119d01ee216880680bb01740529205071a066c285858b0f120b543608cbd1c7233bc767810f243e473c0a58d77142e25a40b68ca71c06171c6ca86df0ea20b9c0ae8c8d00f6036c456846d09f61f244068ebd25420894186419b80ba48141c68ffd014a066c2dd85b70c6e16d436886450c7a1b3493e926d189a47ac97c8901243e116c653802b054607ec0908297010e0c447b28b990605066e02e9205071a3ff405284c70336487c148858f08b60d944c087770eea197c09690bb124201fc650896f275a11d40bc850f8b562ae21b2cffd06ca197c33e93ad01ea48b21b2c05d240a0e341b2445b859e2202148c38d014a1e242ce83651c0632ec65f8e3919de125c8e78d77142e25a40b68ecf1b2a1b7c3a882e722d222b428b850e8337131c02e9205071a3ff405285eb155a0b548e7855305e20f6c4c087770eea197c2d08099297627d4148927500fe4954167817507b24c14488819b08b625bc55c44c79ffa017437884c709fa156c24986390c8e1154480890f03f64a72263c05d240a0e347fe80a50bd62ab48e7855309de13e417884c70952013416a83db13021ddc32f85a1297627d4148820f01ae49540ba862b0a36244438142d58f120f6a02ec3ad12a61d6c2ad8455089e02949ba875724661e0c2ce895705aa0eb43ad8fc7243e1d5c2ad844f1ffa01724abc0a5075a254c3ad855b089e1e0c2ce84551ffa4dd43ab92330a3e224c93388d692a747fc1d6488189e227e424943db87b62f64440420f8036083a49fc18b030a37a249bcdfd030238ba02ec71700b9248606a947d01a5201e2408d8c8fcf0b3c7fe946a8e3b105c2108cd4873b0e741cb8aa88bdb1ac4359867b0c410d3e56988450e3905d6490816b02ea36da005c2d71fde201c3f38053009a002c1a785ed1ab524867108dca923b35d40b48d02922308a41118e52921f00b4018947b01652406040808524710fb67fe83ec894f355c0b48e4882f3129c0bc816b1a352246448890115ad1b0636083649123224456348fd98aa05a45f0486d82da05ec68d47539822059c62442a3805642f43a9424585460912304d2af0c120dea204d4cd283509b6112822d1cbd0296204826d10da029244fc03d0082376a360c16b02f2348230dce2d02d234da15cc6c101ea10b430d82b88d831acc35884310c3719ec20640a58c3602922a3c0e92669029644f80a50a8e029413686c107b5227e44f94070149227e0528409113d231e12990e0913f13c48ca4441a5f235042208c56913b3a8c7448e391b2a33a475a46c7824e38e20e3cbf3038d14be21684330a5e1b1c4ac417382e6378a440c16b1b8105de6e681771d3921c65a58e8b1cce0aac6c4486f8c76422a434cdf302d2344a422c41b08423b8240dc1691a9d199e33383ec901f1cd462144c5898a43b2136c0a504da501a405c5e918e90f9e11383e690032004507451f8a3e2732400c99f18de16ac7088e7d001e3aa23fdc0f511011e7630a90a68ee734440b48dee84db09b405284090ada04d449687888baf1184819451b8a36175a223c25f12c10176650805d2175076e02b852b0a52111c0ed86d28813163405242a3854610223b6cf9b18363362152ce6d1d060a946c74765858e513425d4753803602623a7cd2d02d2388a394c5ab1c4a05a469745819d9a168c2c04679845219e238ec41f08323b7a381c2a721711ba6a0880a48db70a0414986488d833f341c6468d809e3012303ce3b02d2350a001c04f0fae1f6c3e180030f31178630385e11de6108c7714679843a202a1ecc3d913d9181e21286068c5700f401f8dc2894f129c7194629806a00c42068625810e048230dc1350149181e20f84271dcd17b68e98d788bc310842148ee48baf108475b45c7809e01346b145a19c5e059c6e845479f9a0eb2168d15305a1146e212841f1d71131e0a581431ba912a6a018e32894f05a469d44759a7205a4718445b8b5638ca204c2a71afd0fe62d5895287b305ac0ba8dba871b2824263436d89e214ca1a7c053009a362a178cd5902ce35b2168c9cb165509b6a4680a4848b398c6c2413181e604c4244420f813212aa096c68127f1031e2b6845b0ec9029602282f1292a04b4178916f16ea32445c5834f170e01dc204878707162e14063912f041e2bcc37f87470cea2ccc22184d3200e195c052883f108a3c4442393c510021dcc253824505520ecc05d8b0d20421a0416982d104da08bc0f380491705031e2048b850dfe01dc1c5878708b22ccc32d8b5307522c9c586868105b244443588475018d0d3e7fe82f1069e04b45c5916f16ea1f4c45e884116d2401c7c68af2869f04b45c5916f16ea1f4c45e884b10821be433a8c9116660bc425483c7069e) (ReplayFast.packedGroup 6 0xa4c07c86a50ba63ff42ad85011fee43f403a80830112246c15982e281f3069c0058cff023e011437a817f1ffa156c28086d30c7e114c57793470d460f1c1a380f9100218542b1872b12a10a4e50a82cf20e60d3c2ad4281801e01741d7875b00164acc3bc829306361254005828125650a4e5f6889282fb1e243ba9202801f0174005800f052606a425d817d12da0c6c18a8f9285031c447b8417d801e0a4c8ff800b00ba12ec4b6831b034a06a45fd84f1194a052c18f84fb1252186c08e8315008a015417f83af070a0a049ce864704be05f44cd853b036a0d92149c00f052604d48ff82931ffa0ae2172c15313124bb426442b980ba0ebc02b800f034e0e14323800b27fe25b45fd811d09f630040be85910822020c04484310a125332149d1ff001e06ac02e83bf075d003e00591e9001d030e0618abe801f47fc00585e5001d05f61d78385296e111a007cffd00161bd402e83af05de0df436985530b3a003c25d8c8b016e02e401780830e2a103ca2e400f86fa0a4c00586f500ba0ebc17784f1092a1b4c37b855f071615cc007838516b2329412c830301872ae429e8ab6801f002c149831f06fa13ec18d861b0dea01741d782ef09e21254369859d0abe0e2c2b9837f0572003c25e84c10c960ecc0db889115862be4560400f80161bd417786d30aa62b6430d86f70abe15cc89a83470606003c06182e5033605f425342b9876624a42ce800b05fe15cc5c8838f15b22b3425c84c1108a10ac0a4834717ea0ae21c7cac515c22b7c3298af885273ff41be805d12da0ebc05b8aff017200bc12f829286fb0174411400f95b2003a1b2c88b0a5a1ca43a7419787260e3c3038c330ee604fc0cb8d1d1c32099c408431392360c4c369434f8c7e18e41cf431386960772172c6910d350b5e0ab8c291eda154215cc3470e2e1b942ce84c113850a4e00586f508da0b3c31a85530c92141c32c865d0b92488c35942818c8218ec66081aa84ab148422d405d80160e9c02e91e90f1106fe44d889280bb05d415c800b074e0174140829305120e841c5825505ae40d418a80de837b179400540df80161bd42c685910da60b94022855f04c60bfc22081ab09e20d2c7fe84fb00f61bcc189833912720d0c0de81bf06ba14ec40b8ef51dd2037c6d6433980f60d0c07a84eb082a06fe0df81bd06710b962a985910b1a002c0d483b30c9219b40229391068e15ac03d83430abe098c17f84f109f606f437981bf05ca0c4c19c84150a7613544038ef486733fbc3728e80862711c44d942e596a22d9c5bf8b0b16fa093432985ee85af0954005805d05020a4c14486f505ae0c4c369833908820cfc0d542d780160e9c02e83a105da2fda15cc00b0bca0174136804500161bd42c8828b1076252c280428b859e3372136c00b0bca4aca12ac05d00160a0414981db8bca11b202ec05d02eb47a4005405d80160e9c02e827907422fec0618175050625b481a858d0b22154c022828b0cf61a4430d826d094e0b6408f84f109f6066c49485e102fa0954a188c19087e4adc0ed42558352076e1a189ad20a505f638d881a82eb002c02e896d062a09e432f86f50da61c5c23640c38aa6482a02ec05d0cbe002c1d383a10dea2fec4b69035062a0c7c14c89e508120944127886f04aa10ec0618d4109d211f49b08175035650c40a78107011625840ed86e126f905d637a81a702fe1b4c1a3800e818710ec00586f522de13ec08e942b0da61bcc040806f0c42179c4b0405d8cbe002c1d383a104c62fec70e896d206a0c7c2a9861b053212549c8896504aa0f3c23a84f116b20d0c4cb8ca51572241c55f82d7029614fc860400b80ba002c3688645070e002c91983b100161b440be805d05120a3c06181750ef24f6a0bac17d00160174144828f018618f43be40c3814a18f431b87890d621ab492494cf12d2539c48084811435002e061800b02fa01740ba82f5211e3f520bac05d1ffe030e02e800b074a05f40ba8667018505d61d2875b17d9030e005856d1785002e02e800b2272002c0be805d05aa3ffc1f6407b99a625da005c17d0762002c061805d0aa61b6c3bb912880173ff43c4817d07620a4c02e8253014a030c2368365014a01741d8825302fa0a4c23680c30aa61b6c33d88c91fba473c147826315fe0df48a494c709fa13bc27c8acb09b601ec1a283370a5219e429b8175134a0d3c00541758686201c20a923a80f71c5c149853500f60ae43598035080a4b6440583528187030c02e817d014a473c89c80a5155a487c3c48b9715b23ff40ba40c39e7a05f402e857305ca260406142e5814a473c89480a507162f0c90f890115b2458c0ba8e451b62385406d88591aee2afc56182e51b8905f602e817d0da219141c48387078212a43c4875b1c3512a65f4816918b5003e70e800f0c3505f602e817d09521e0c3bc80c2895305f4894805c88eb035438684e5019905f60be8475092748143c444758d8205f602e80a502fa1e243ad875722924aca236cfeb0b39116e61a898682fb0174052817d17f6116c02e91ff1ec20ec222dc59d06cb0bd48a4875d27b505f6052805d06fa0dfc5fd896d09e2487c1b2817d08b616748ff85530762192416f867b22c6452438b87e30c52011a22dcbfb06ca01741bf8fea82fb02945fd836512da01741bf837d061a167438b817c86cb))) (q (q (ReplayFast.packedGroup 6 0x44c406f8292818b0b5c30b819705ae0fdc16b81191c361b24366873d25021d6c30b801b0b7616e43c286a50c3a187c5cc828b0a6a047408f859d129a015404580c5006d046602f92330d921b3416b873d0c2e1a8c2af801b0e321b442da85bb023204c437491f122ae04740308197211a40fa098c6450da20e1c2fa85b5068e04c48f881df04aa056c5ae947916ad095650c9277157104c6002921f071a32d46189277084204040c0813108622e6208cc6c90d9a0b5c39e86170d46046416b861700361ba408f8645032e015c47781a711c202b41c2411985ae1b24366873d0f0a095c00d811d00c2047c16b86170716157c36486cd0e7a15cc31e86450b6a0254352861d1ffa04645cc926711de423412a88e122d60b2c05683b3079e0b842d785b71aee06dc5598aa3080e2ad454e84430ca63c52170cc3d0ee222e43c7872f1aed046630b86cd0c3a187c5cc85350b3a253403081191351095e2af86c90d9a0b5c39e86170ae6006c32286d10b6e16e490f83ad07120ecc3bc80950c3a0b8445c876f04ae14d420684c1178e101a12bc7710cee1dbc380901104ad0b863c7896921f635da16bc573003600141ee86430c8a1b442da86370b6e499419c805f05ae4a0446c831b0eb640d41d880a5217a27f414c802b07661de404a86a905b20b8424780cd178e101c3b788b90f1e2ae45598ac10daa2aea16bd23306721ccc00d92650c8a18dc15182d719160d3e354829685af0b5c19c87330c8a1b4400d82a3070e49941a38367000a16d490f838d1862318c93b8cb903022b6a151c63d0c6e0c6c1d882a3051249d49b7433980360ce49408e1b0ada0b5636686c90e72090418d90bd004a055431b828b07621a9c16a91da8673017c00d81550d9a1b2439c831302eb48cc0ba4313890203d4933868a82eb006c1898ffd02ea03cc19c43478c8a1b441c38c4d142e0e5c6bb433980361914932863d0c6e02e494e911b05450c4e31e863706360a8c1d882d51ffa02ca181c63d0c6e517a16bc3670dd10b5631e922c85732fbc0b38bea85671914368877907122fda149c4e7190d0a2e44683b084db01440278c2c83b70a3c47d41758c7a18dc3584131943232d461885451961037e111821d18b9011e00591e90142003c0058131034e43fc02381750142002c00780570dea0bb419980df00220a149d541758142011c09881a5034e003c00586f505da0ccc369834b0eca48143c4889d10e22c1a098c00f0142002c37a849506662872050c175001e076c7e280a081bf03cc8f88f67050a047c908879d005a455a050c00f01be028413681310cfe13140ed81ab00161a0407986f505da0cbc8f8819b850a47ba06fcffd001617940ed80a125f206ac00586f5065e09b405081db25f206ac14584f1008a0ecc007800b05da257c00885430dee0d1c06f8493033605ac84a40df808a4be4007800b0dea0bfc2b98c8b22e20a4c15984b704c6197c0fa876301be1d3419c876f136626ac4d3866113450a2e0078a1d001509b6050800b0bca003c136828b01d509b67fe9266826303cc09894ba83b70284007800b03b60bbc8998ffd1fa9076e13680a100160ae432f827b03b50ae67fe93aa84db09b405091cf057225bc15c91cf001e002c37a82ed0bca1674902867f0f120b5450c8293273613cc16b9095153d0ae68e7800b079e1794340859d0526154c7fe895f29164e449bb80b7005e4c72159c693052703d424094ba837b013c02685c702d63582050c175008f003c24986c0801f003c91981bd008e3ff457f4047801e06f402386430c8a0fac477820f075e02841c282551f922eaa107c8ef0c86191417082d904aa28cc05041bd808e003c31e86450c6e03e402f81bd041e02bc1c28c8b13021ac2057c8ef015a02bc12a82930f12164c2c59396852718f431b86ad28561ac212ac5910b124e5a107c047001e03e400d41bd808e003c31e86430c8a18dc00581bd07d60ebc1c288ef135e2604358913520c903e631e863704a9011e00792330016011c18d80f9001e1914107823d07d60a2407983af05c60f141c242818512322a107c00b008e0c6c18c800f000a0f7431e86370b6e1bd410786af22ee006a107c00f008e020c4c086450da20e24007804700160c6c18c80f90c7a191431b83af0532083c2c5858f0fcd020e31e863701061ab2023c0f9001e1b3400580470f0626047b841bf80ea01cc45a41bd8c8a18dc14c831f07d5011e00786cd0da216dc2dd8047001e18f431b86ad0d6241f48bc40f9801e00141ee86430c6e002c07c81bd063606fc3c486a90eb6122c57f90c6837f309c0b38c5a837b003ca7b80f8832f1b34368921b046a0d4a07cc00f21ca03e20bec13d029230ba07cc63d0c6e1ab4358907d07aa45e2041c3d50d6101760d39396801f06f4007805d001603e43ba80830eb6302a041c00f01f21dd402e80830976002c37a81be81f3017404184bb001e002c3c4875b0eb233fc18d8315063e002c25d878919fe03e40d281a9008a0bfc08e84bb00aa3ff42ad891b1fee07749f88197069e21b42b18b6f0a7a2da207ccff708d9020e00585e5001e002c04183a302f9020e007805d075e1d6c5f6800f050201741d7875b00161bd467f8315063e047404181ab28623fdc1894083801e01741d7875b001633fc18d811d063e0c5414087590dea) (ReplayFast.packedGroup 6 0x17c22b8015018a16dc2dc86c905ae1cc44bc80c9243e152c00c817d0a0a407c628820b186d0b5e00e82d500be00141ee826d08960fa407a80150c6e031436686450d921cec918829717ca055c51242d5802a18f431b87350e6e1ab2064c26d019102ae00280411406327202fc01d002a14e4062863700be09b40e8854b015613443c2809514c229bc533856105a909b600e8077002a017c00283dd09e24abc05584d10abe09b216aca6514ce15dc13342c98c6e18f4357405f80be2b9400a42b98b6a2cd45c98b8d0ce62bd202fc05f056718dc31e86ac84d33fbc132c26504d22f3a02fc01d002a1b4439b8f672462017a07ec00507ba16d402994d311d5007600e900c815718f431b86af002a18f431b87310d61007600a84f10d9a1b2400e80ab01fa1a9c354873a853751b460b40fd81fa0054055855f09a2152c3ad826d8fe214e406282670f0a0252133c5b504ce16dc8088a9115162a0c54b85ad0e021b744354267917222fc3c787910b5a3d72102c28f191503f636686c9003a1cec2fa80c50da216d407e923114d248cc3288a6e81fb007402f40ab803a1b4407e832706521b3436480ab0e7600543ad83b10a9a153c81e8c18815b050c05640fd8c6e18f405586ae815b052460940ab802a007439880ab0c7a18dc07e40ab818a007400a8731015616dc2dc854b203e074c0028ce718e6309c62d8cab044a166496240ab803a0054398805f818a1c6436686d10d9225c46138cab29ce081200ec0150e6a1cdc02f854b087216dc2dc901f18460ff41a38159003a415c0628019184e316c07f946c80bf005439b87350261005602f801b002a02b405586d10c2e1fac11d91f1046a487c8bc40ad8156185c36486cd0e7a1a9405641d382320ad46654175a3e2487ca7b40ad8c8a1b4400a801b0156185c2da86370b760d94056829b252e52e48f8825501be4a54010921f04d902b600a836524ee02ac32286d1070e185c06285b50b7602b4a5c91f112e502b61b280ab002a006400d8cc90c2e03143228637052e08ec056817524624a5408e8061060627540c18093017e125c0e082a129561f5ca72904718fa428463f4175843e087464340ad803202ac6648617018a037c0028041252a4b8413688ef029e025c056885506060464a10401581560fdc36486cd01561cf430b86a50d921b34055873d0eb6006c30b8a811992031438c80050032095400a83b105fe05d408e81d3252e001c6358ca318a6323c3d488d083a7031447388e90566023443241758d921b34055873d0036005430b8a8104aa006466480c5097605d418180df000a01040268ff90faa1d6c94a8183075e0dbc0b041758156006c30b8a8104aa006466480c511ce037c0ba4015803602ac30b8a8104aa006406f8cc9018a191431b82630532099c15c82ff023a018418180df000a010402687950fca3fe43ea929503a6060c04981e9002a057a15cc0df0032006c055861715020954133921f01be03140028041252a4b84136cc390b5630ea133c0ab199203144738175800a010482a40ab80be02ac00d92650b6a05d413689fb04ce1ccc354829506721914368838700ee0e52133c01b02aa02ac500801d24ca1b3436487390d4e03140ba826d04ce18dc3b189fb0c8a1b4415c426d82ea0c6c136875b0d520b22136c17505a9099e0028041196a31341458bd718c6322463c842104ce01444794175a4ca191431b927500560b5c64592d7069e4242055c05f02ea006c93280c5000a16d41be873306ca4a5c055927713f6498c13581d28157037c932800500821b442db85bb063623643ad89fd07620b2400c8cd1110e098c82b826d01550df60628175244e0df432286d1070e18dc3648763003649944fd837f800a0f743218637091e29cc580894886fb05d400d82d5a4660b520bac1750e66006c93280c5000a16d41b2926303a616fc5344365818a299a1a6c27f06710d1e00283dd0d9a16d436482390632271219cc0050b6a2f5c631892f19710cd603a806f09d50b26322863704960b22189c6450da218dc1c4834d070902ae3ca9041000a49ec0558c5286072ff42d58bfe85c300141ee86370b7608e488342d782aa0c4c02f42cd8e3a0012165c9fb0c8a1b4414982b9870e0e5210dcc7304363212159c0df018a1c6400280410f2a40dc8208cdf26262f82149c9fb000a0f743218637091e16d44a48c6314ea292c0f38a368517052c65a4257866a0b3212ac29309ce088c630411980a601345fc40df800a107c2108cde818b046493680c907d616dc2dc80c50a96407c06f8439000a010431e92750902322c40380f515fe008c015808d012e48cc2a7849708a223840458753057218c461182190b22013406e8735258605f45e387ca81bf046406f4197991205ac62440df97620fac0cb80c5014a1b3436885b524da037c39a8329051e2bb206fc197014a037c4894197976203141f5854b246649b406281970e6a037c159859d09964a0c18184ba832f037c098c63d0c6e1aaa06fc0df02332b9406240fd864e1ac206fc3eb018a03242a7856b018a1cc421e86cd0c7a18dc364926700f21ac2062c6d10d9203f400d86cd0d920b5c39e8617023223f40628057029e041c43c81a5272e4d241fb814b0a164a045408e1b0eb6001421087190082191436886370d4a222c50283451996)) (q (ReplayFast.packedGroup 6 0x228c15a93ab048606f422b84f118c632e414583e680ef00141ee86cd0b6e16e427881070d0a48ac21f401b81060184354808300c2007403b80070da2006c04a8f67064e49f4055409580c20254041408d81ee023200dc0f70da216d42dd91570656006c21c88a517c9020e9198061003a01dc003855f019200141ee926f00ee005436885b50b6e0cac0418c1511a629545288a530bee00640568c2518e2074465440838262203c00d4077802a1b442da85bb0016497c8ab832a803b018400a800f000e01dc00e808309e2537c057c6a9002a00141ee85b5246a26f45494083800e18f431b8083002a018403b80070d9a191436885b70b7604c44c0838505120b641078140812b03dc00d808d8872229203bc08d00c201dc14080f7002a1b3431e86430da21b2400d8571185651ac444852105c9023603080770502001c046800507ba191436883b1070a266413688d4811b001c03094df002a003c16c8cc700ee0a04a7982df04c602c461181d3000a010400d882b0272054c0ac801913a60c24417879480ef001c31e863700ee020e3ad86aa80ef0054003863d0c8a18dc03b86ab13020e1203bc007000a0f74937806129be0054007863d0c8a16d431b85b70512006c91481d301061aac16c87891302331c2c9858f00ee28ac4d68879052603ec14d4083800a30941358ce4800f018400a86a50c6e1b2400387630622021c35384e30c8a1b44913838701060234940837e811b15ac9d54083a44e037c041808d2502299a046c6d10b6a16ec8ab805f23e1020e00a800b14cd017e2da85bb22ae0b644048263002a401417f80c4800f48cc030801509c6003c35385b50d4a489c00d801d19922a241c585f505a615cc2af8005151e193442488af10f613342e2805f1472078c0418271000e339a041c5b51512193400a8b910c5a091c1249329148a29747d5809480bf537c35386a5051253cc02f4061a466018427880f90abe18f431b8083011a332435780b1059a02bc08c8c8b0032032400280410b6a095407e829504d20ce208cc6370abe191414b80c983be0322057c6370c7a020c07c808d0d5e02c41668cc900c202bc6459280815f0014020826313e249d404b81970232457491d408d810603e4030855f002a19142da86370b6e0d6493282970592322c14a833904ca2bdc9408a3f147a28ec3c590e88107005404186a301f2018432286d10b6a16ec4c08381011a02bca5c839523e249dc15c40af81f2020c00a898100c21b3436880af13e1023636886450702006406f80150b6e16d400280410b5e18dc93292d9052e10c41ca83fd191232c4145927718c632cc1e98a6717262e345aa82230b8240c48668fa72171020e07c806109e2157c31e86370d5a005431e86d10c6e1ac404194cf20fa02c410c823b19960b348f8800b011903e603084f100c205f407c80150c8a2604102838501f200544c08061002a1b3432286d10c6e0e241d6831f03f9081600a898105460c4a0bec0f900c200543228981070a00540be8a810d9a1914368863703fb0a64057c0af06a105f6120916281f3018400a800f0abe18f431b82b30d62020c54084f120fa02c412a8ccb059a023666482b30bea001402085b514de29a48749479193233b465588af003248ec950887b03ce205c1af4061a466006c16a8061002a18f436885b50c6e16ec07c8f67186a1abc04681fd03f627c450a8589100d03e600d806105aa18f431b8159186a0234170824b047226fa046c6370c7a1abc32286d10b6a0cac14b8c8b069a0a52030c01b05aa0b5c9148c23002a003c00280410d9a18f436886370d92099c35780f9040a00640be923d13a622240468c2b00c2115c3ca904101522f349708bca84cf0054007801b0a7215cc2af863d0c8a1b4431b832907620a6461a86af09a2201c165858f04ce025216bc015056618f431b815913021e2461a91fb0aa10b5600a801b087a22d411a85b70b6a03e496c91788597191431b82991e5e201a149c185031e2fba136c23d0d9a1b443648337229e2222135cbe7151a3162121c23d072a3c7c171421b9432288a064c0150b6a16dc5358a6f14d2308453640c599da31cc642801902961fda03cccbd02d6316a03bcf8317560b641c240618432327c641405f800a339c5f4821b000d007611e9162802b018481e805f00c2007403b80150a9a09aa03bc077243e017c03094f680ef01e402f86a900ee00141ee864300be18dc907845700c20c9c00e8c150da20ca400a80790e6203142da85b70b724abc2a6854f203e26ec5288a5320ae090c00c80ad0a0a336a03bc01d00ee00542a6854f00c2017c193801d182a1b4419480c518324eac064407980c240f402f86cd0d92018439d8015087a007403c826b8da23d9c8f8815712fd01e600a854f00be45b436686c900c21cec3538015087a007431b8763018a01e416541d1844a26d2064ca5707e20a4a030c36700c102ae00285b5197a33ec5f4826b18e5018602f80150e6a1cdc0ac86cd0d9200141ee916d018a16d4098806d137a23b202fc05f000a0f74136844b07d203d400a801d0da20b540648f6702ae10e431b81d123e2031416b903d0116086408e80610a9619141c385b70b72407c2dd83230232308c17f871900320e5405542d7800a0f7422583e901ea10e411d88df0115032616a800507ba) (ReplayFast.packedGroup 6 0x35c18384b909823a5c748842500a60cdc1a48e81020e373407d803104960b5c3789285043207ec4b243079c52060c6c481071596373407d802b047e3a6c0bf80cf01aa03c474b85ab084a0c2c28592bc847f05fc11a823f04a23a2c74092c30a4238a401580fb020e0d140c18dcd1596399c03d8d8900a2035c18380d506173ea42ce43078972130474b8e910832275a06bc0d701d2033c25c8e9684a33a7c0c38e28847f08d419b8e8a846b061471441ed8296052409e81431d363a046fb829b1b9907ae1218d8882f703d423f82a2800b49d464588070cbe00120bbc24110a9018e22b823f00c63a3c23381ec80c708fc22b817b00c605dc27a81eb1d3505ee0bd81eda5f234ca0f5c5a7047e090474081490476394401f82351cce014410c92f91a6605ec070838503d6263c748417788ae08fc1208e81029208ec72882351cce073c044855f02ee3734031936923a61ee413187d9228234cc07084631d2e0c2c0e54063846a08fc733805104823a0411d8e510432021404080730c2a1fa43de87ed10ae052401f83251d224da46e684f504a23a6c03180e901c2169c2a08e971a6614542888df7245e3a7a0f5c23f04823a040a4823b1ca208d473381cf00a208640f581ed04c60c1c8a08dcd1a660e04714430b8b3e4d6c74f425189ea3a6c2d3838483d3115c0b6823f04823a040a4823b1ca200fc11a8e6700a2086404080bb01b60e3c0f480b9071107a60b6823f04823a040a4823b1ca208d473381cf010a0204039826303d2169c2cf82511d363a7c08e88e109ee0c2c98d41e9843249340e18d330fb224043f282ff03d1094611f808100e6169c2cf942b1d363a7c32f800509ea0c34258825108990e3e6c48e29012637341838cc2871334cc2338e8f09ea3a6c2d38755070a1f5c748904707ae0c944dc8497231d0e060708219014600ec27a8e9b0b4e0e1474883811cba109423185c2870b106c00e932b0f3637dc0bf850b272d0e063078a3086ff35542d18d4e85c30ac405240998cba111433f8d4101320b84908437d86fa29ba0cdc0f303350df61c88a48818b031452f8365876e29c203cc46302c50136047804d01c200ec03c932a854f063c153806086c712c48d942cd9bba0b321afc00f0ab90d5e1cd83de86a7015c7904351828e0b24304434f92aa08bc11b93fa869b15fc1dc839108ba0dd445388b91e31027e873809f01a901de19e8076868f06f40524339a37a29aa199c5ab277904e665781930271027e04f81e0865f050471b432784521e8c1b14323859225b2190cff316e5057615883ac800b00140ae4317800a1fea189c00508d9028600280a0808f0014023430d800a0c32188c0050db50c2e002851e8613001485d420d800a0832181c0050d410bae0028cc085cb001418b42e3800a1c8a170c00513e90b7e0028c3e85bb00147f642d7800a150a16ac00524190b4e0028bd2859b001498242cb800a198a143c005050d0b2600284948587001423742b9800a12f215ac0050d310ace0028332837300140dc42b1800a1792151c00529750a6e00292f2852b00148a34293800a4d62145c00511ad0a260028fdc850300143174277800a4e42138c0051ec109b600290a284d700149014099800a0262134c005095d099e00282b084cb00141974257800a482a12ac0052249092e00291d0848f001490b4243800a473a119c0050585085e00291aa842300148f4420f800a1222102c0050641080e00291a483fb001445b41e3800a426a0f0c0050c91075e00286d283a700148fb41d1a26a290a0e4c63b0c821aaa0dfc68128c906f600287ac832f17ac97c82f083170bb41a9417d800a12544908ad882eb001484e4147800a32520a0c187031a37a209cccaf030e273c6f541318df22a1208fc11f0326333208fcccd030e06446b74119800a4c0207ec005229103e60028f3681bf226446183ac81931b2c0f040c5876e296a05fc57720a102c633b82dc815f3c2c10840ad828e1aca02fc13d00bd006e1e3801a815710e4297409582d2335a041c27703ad01e6026897c80ef08cc12b406181b602fa02fc18b0391007620d884c8037093c10b4019882a0f8200ac56112c5001e112888e800b40342b68005000e00540df805b00ae1b342da85b7297a2d0c10189f713d627bc4f985f719ed001e00c80050046001c93a801a803300142af80150b6a16dc47b88f511da23c400c86d721d21bec2fb853923f9006e00a800f250100661758015037e016c02b85b50b6e239447a88ed11e217dc63d4007800e005400286cd0da226048264007802a00140df8130800b2ec400c8061000a006c2788007003a02bc18584f1015e16d42dd9157041e53da00ec007000a02c46118061003613c400e92650d5201dc0aa926500be27ea00cc00500c21aa400c4077991602aa00cc01d00f10016919801b003a001c030800507ba16d42db85bb0b720064278807722da455c11b830b25a6047c43c80ef127610fc26084132716283406940778da205d200cc007003204c400d801d00c200549328155047a26043c48083020e01dca19893b13c1020e32286d1070e005436685b50b6e16ec1ab88a3056a0e549f58bc7145632e200cd233002a002c00d801d000e018400286cd0c8a1b442da85b70b764a048ab80f323e20554a19807913021e2403b801906ae)))) (q (q (q (ReplayFast.packedGroup 6 0x105c74d84ed1d1d012e74880ad009638a40fd808f02923a7422b821902fe02bc06885a71d3614144ee82bc81a305fc0b181c31a661f5c3ee904710a6034474781231d2e4cc49728d89034a3a7a068c0530082105c99540af81d2038406b8e971a6611dc2ac404b815a3a7422b8e91011e05fc6fb813f03f638a408080af1d3e167c28c819902c619a40098d3301d2012c74b8497040502be0bf808f06b2115c74e8df7027e07ec71480af1b1202040d4820b118a03a46998e97012e12e460e80d0815f37dc10c80db015e049c8b4905f0f8a125c4ca90410a0a09bc747894b1a6502be6fb810100a6086428a8e9b0a0a3a3c15f84f50f6e3734823813b07ea4582056c0ad1a66115c748808f0432052407080af1d2e11f42828e8e815f3a4402984190b8638a2056c4571d22023c24084851d2e3a3c0a480e904321412047c219010a0204044817f1d02218c11c82411cce394475081cf011e02b40578e9702f63a440b88457033e12147478ae307a60f8c41888290fde20d410392cd0542125c8768966833f176c74b80e91ca200fc73380511d3a07ec4ca932b0296050c74d8dcd09ea13dc57193a90baa17c45de41719d2e03a412080ad0472394401f8081011202144318e6700a208640b88e9d03f62654995814b02863a6c6e684f509ee3a3c57185d5138105c610c8e2902e2052c0a183851d3505c6074803f00a21e3482390a102e105ee74080af1d2e03a4120808f015a08e4728803f0102022404288631cce014410c817f02f63fe43ca87dd0fca08240cf8e29059a13ec56742cd9d423944747937b04c602e20cfc17f1d0202bc74b817b0472394401f82190482023c0568081011202144318e6700a203a47fc87dd04123a840cf8485294d082674e81fb1631067e7408241011e02b411c8e51007e0204044808510c6399c02880af1d2e03a410c817b0f2a1f940bf92b105fe02947fd417b810201cc044813d029637dc74d8369131102be7408241011e02b411c8e51007e0204044808510c6399c028821902463a3c571817b1b1a201c22b848328de3a74370868121da362406d819f236602bc1e8850b07c620643f08e9b0f2a148c09e8df6833f3a8474885db07a6180444283e282f73a04047812302fe125c11c824115c63a3c0568e51007e0204044808510c6399c0288ea10432350433f9221061a45047148d8922c21ec441388390f324b34302813d02963a4438c8df713123a6a091c94b0cfe05ea056cea1084e108c20e8e971d1e3a444a583d70159023e74082391ca200fc0408089010a218c733805104823a84699808f024638740cf8e9f034e06a46fb8e291b12082421384290846107474b8e9b1d1e3a4428e82cc8413038410c808101121e3414f85c3208e3a5c22b8991092e13aa0cfce811a66038411c8e51007e0204044808510c6399c02882411d4208640bf83931d36067c2118e8f09ea373471480ff09da3a742cf92a6833f05fc10c8e810102022404288631cce014411c8e51007e34cc070808f1ff6048e09e83371bed023e69980e10472394401f8081011202144318e67039e01441208ea1043205fc745808f1b12048c6fb81a51d3e38a470e809107263a6c1cd82090286373427a8e8f07121e843e784f11d3a46dc0cf439b884e108c20e8e971d1e3a4425a83d70a464bfa104c08f1b12038473380510f1a170c995879f08ae16941048e9706c2176a1c9c14b0852168c995412382fe090411c8e511a660384750813d02463a6c7ed8392824704f40918d3301c209047508081011202144318e67047208641cd89d117c50e6e728803f00a213d474784231ff20e4e3e4838fa2ca38a21c4cd330122038497184f11d39023e0708e67011e484c3d887f323ad0e162788dcc833f38a40cf815e8703036c5b184d686b71f6c1ad885e861b038406d8d3322823622183c3070f610c2e27d8e8e860f412c2a042d7863a1992162c497259d018e0318ea0857f13d48cf8dcc840706bc0d690ed057e0b141014171a5f23622054c0e302e20244231917f01510b3625890d2857b3a3c27a8dcc85730bb40eb425180fe28a211fc0e901b63a5c4718d88846b0e4452d41fb9d3a05b4714407f80fe24c20fbc84f09bd06ee2128419083e3a6c7488e8f09821474869407f84a205fc03f80fb85922b2a03fc07f1c51035e07480e101b63a5c699922f1b1101fe11f8e9b00fe14a4748841b00a6142c0bf81ed030606146c48e8b066e03ec0dd8dcd023213f427f8e9d1d1e169c020879b01c2035c04b8d3283773a6c20d805303ee06ec4e441f79d36106c0e6c0ff257903ee1a2807a80ff03ec0bf8137010e01fc74b81f7019f12e415a40cd87ae464203fc17f01f604dc11f81cd005e07dc74d84250b5603a40a88e81272e373401e807f010a021c0f680cd019e125c2608e911e1a014c0fd82bd06960ae411a822d12ca3a8423985cb059a188211ac0e91b9a00f49d3905508ae4be44e841fb9d2201ec78241cd839a08d474541cd847e3a6c21280e902fe03ec09b81511d024e5c6e6803d00fe021402b81ed068a399c03d80510f2e1e647fc87ef0f4a1ef40e681f79b12060c71441cd9b9a07b40e6802d012e34cc4e88e2924f600e49e582631ca20bfc0fb41cd819a00dc15081cc81f708fc74d817f03da00ac0838acb1c52060c0c28d891d16) (ReplayFast.packedGroup 6 0x177436c86c4800703ec000ce29001a36240088e97000634cc070804b2082000474d80191bee04f40bf810102d209bc22b83611d2200ee964801f8f86413a008c0011d3600640088df68007000474d80031d2e16ac00f4003801a362401d850b00023a6c00c8df70a263a7c28a8e9125463a3c02587e106c24cbc22b8002803f007c01dc00d1b124be401d87cd10ae000474d80191bee04f40bf8e2907f23a5c09184811d1e3a7421085a70a81012e3e2803b803237dc09e817f071d000600c8df7027a05fc714810100021f140924001807600044ca8e9d09e21ee40428e28800300646fb800d1b1200040bf804a807700646fb800d1b1200040bf803b1d2e012e47181571b9a4a2c6e687c50f7246fc714403b803237dc01d80e91c522b2c95f403b81d200646fb800d1b12012c74f81a91c523a2c080805f1d0200ec00f905e809738a40ab80191bee04f40bf804b1a66058c23084f51d1d012e00c8df7001a362400080ed1352236c21a8e911d1e146497b91bb024d00660068d890002069474f804b1b9a053c026823f11c63a5c2d284f11d3a019c07689a911b6105421a8e911d1e126c1e9845f09b22144416801880cf00346c481a51d3e38a40d1804b1b9a01340a7800111c63a5c2d284f11d3a08fc745817f1a66387403c84630152019c13780170f4a1e843d5904109ea20b43e7883d104a1f64747816109b215a40e283e306e6127c24c8626809b3a6c0068d89034a3a7c2d18038809700346c4810f009603a40708e971a66025c255800102a608fa025c04b1c52059c0bf89928097276c714400d801a38a201cc1350089007e2858044802304f40bf85ab084a0114285812a801b02ec0bf8089002237dc0d68101001a0bfc01c816b003e00ec7448e511d02003c1128719268100e60bf80111bee04f406d81c1002237dc0bf804c801b00446fb80a502fe00343e287d10329004600881a70112155c27e81188023022401c80bb1d1606ac1558e6706960cec7408149009607ec052801f09fa004418a81d6809705fc06d80bb035600e474582ab1cce023c3eb87cf1d02058406d8089017606ac01c8e8b0556399c04787db102a1f6482083711d12012c4b28cb706b9023e0bf833b1d0205240e0408981b605fc6e68acb010a1ee43ec8992810b46fc6e6404d8fae1f0c006403982fe1efc3d887c7007200346fb404b863e08bc131828f24a234ca01dc0a502d60c6c744403980720d1401d80390f7e411c3eb80db017605fc0d8834b06763a040a491d503823a240fd800f09e213f439e403b8f7e411c3eb80db02fe37345658992807302ec01c83c7058d00e673387bf0f621fcc3ef8e511486007e0528acb02d60c7c744400d827a4592001c3d103410006714803900060004044800d0902120c74e801f0b4e167c74d8e9f096214743708410803f00e4001800d08fe3a3c020848103f6012c6c480db0686023c0a48001043205fc022932b0a16108482f8e9b0a4637da006c04b1b12036c1a1808f029200e4001800104323a5c00f8e9708ae08644ca85ab1d3a3a6c2428e8f083e13c40068dcc803f0114285801f03f62b2c242803b09e2218474d8e8d0a81007e28580db0126007c82f8e9f0a5237da025c08f029200e40018001043202040bf84bb0cd6012c74b8085009a43b426084c31d3e0b4c2d292791d110216074847b08f23a740fd8e8f0b52010420f88e7265501360658001011e0d64044821704661a1c62384108097025c23b8277036900ee24084851d2e151c74740398006115c047817f1a6638740a4826f20821f647bc40038002023c040808902fe00e41a18d890292000c2758063092e12c46998e1d26163a7c1c087af0b3e168c74e8e9b09e2012a001c0db0292086404080891d2e00ec0268003092e45843d890470f321f5c01e804104120c2c6e6404d9a66387402640039d2e052404980b9016600bc205850b000637dc29485231d3e3a6c49583070941000e06d8149020248fc00187c923aa0d54744828f1ca1018e6c684b3054500ee213841f084a3a847478e9b0c1614749b1403980020d8474b92f91a66023c10c8085010201cc0bf803b0b4a3a7c0d2803880774be470e814906c234cc071803b1d2e058c0e188e708c21f6c4098e8f1d421854192404b9b9a03fc8e240399bee06ec14f40019d22014c047821902fe05240008d331c3a00ec07080391d2e10647fd403982fe02240408219011e3a440258e29000234cc70e8063012a3624070803b00a64d6c74f80ad1d4208ec72880af01c200ec0a4932b1ff2168c3de8e9b00720e12056c08f0292014c10c817f083a3fea04ac0e10076052405680951d2d02b620c804c812b014c275849722c21ec43cc87f90159018e0008d3301c200ec04781491c52012c7488219010202240bf8e9d00c6362406b8e9709d6125c04a91610f624bac0f48ea080c7000469980e11c523874031820b1bed018e0008d3301c200ec70e808f029238a47488053043205fc0d28e9f0b3e3fec0b1841d00c50006068800081af0824824933081a3023c0a48e2900963a440298219010202240bf800525f21db474b8d89134a011420c93310b561ec474d879909e213b444f400183f63a7404781491c52012c7488053043202240bf82bb1b1a3a5c4ca841901d2082499587d70f9e0002057c41b015b)) (q (ReplayFast.packedGroup 6 0x142c066817f128e2c8484a8e8900b63fec1168ed8819b0f6c677921f2236011a060cd95019a05241ac852902a610bc71c809319de0a9c0608eb5092e52fc3c040cd8a520d0c7678161029a01044838ebd019a4254022414d845205240738b211f02053438c82ff00150586212816123223b22060cea3029203020bdc4210852106c0b085a31d7a3b647608ed708fa0c941b186a7283905c68a0827b051a09a416c90ec82d7365497c84bb0cd611dc13d826904ce43b20b3cea3043e08a41168e731d12059c76c4169867639ca0b3d2f5050e0bcc08e8f6682c3106c2108ec107ae3af20afced9067a11cc102824b267d05762a0850b01a102be11e8043886603dc021408f81d225aa025c231015d0066387815f0b1650240878a67009617ac047801902b9012e0478019009605760ae858b0e1e52b2025c58b0e1e50141e0815f011e162c04d80f3215e4be453380190e1e5014a04810f02c22ae41588a2d275e0d1402582f1033a333a087c2c906d9023e087815f011d058e1cc8b9282c3503c587415f804e299a05cc57b0ac202e435b9024827f0acc29a413b8a4a1c2c97641259ffa29e2086c10d006d048e16c824f28350486a508883061d044e36b853d0aea409204bd3930aaa115404b410fa61a1654084c6e7023224b2082c2e10089040e03881d681f7089c4e440ed84ea41b4561407f8c8218ec07881fc8047008c03f40df8046037a075c02312850236011808c81c7008c1e140d9804650ca06bc02301d5032e01182da8193008c60c40b380462582057c023105501b6011806c8153008c34540a180461b0a04bc0230515022e01186b880eb008c2e8407380462332038c023119501be01188b080b7008c450405980460da201bc023006d015e011808a80ab1c3c12a402784220292012c1b91ecd008e46f805500ae008c05281ad00b20282011c8df00aa015c011806f1219008e0ba80270e96008c02d80c90049016e011805b004e1d2c02a805712de0f3c05983ae8047237c02a805700460094037c0a11249009604b805b004e01c4037807300ea4bc448f890512462ae446f83970cde1bfc038806f00e601d42b2913b114e3c448088f9703660edc47f4023812e016c01388df00e201bc012805500ae01cc03a8059024217ac63685fb0166008c49280cb15724bc448f890512060e745e888fe8047237c03880250242008c55685eb24ea0f6403a806f00e617ec0598c6d00b6009c02a8573130a0e5c17880a925e2247c4818bc911fd02a646f80a9036e40ba02dc8df00aa015c02d80af01421e1456c40af80b6237c02b80a10f0a420c486405ba9820d4c3bd868300b6015402b81ad124a02bc55c891f124614f42488689122903460228ab8804f009c4db40c980b20eb2013c0270ada00a422c88df00e2015c03a80a1003215440648a2e804f15b446f80a50562237c05286f508b2196c3b3800f273e008c377876101ae01c401380750aa2011451780d105be0f1c13040d783f201c4012812105ea237c14e807100de01cc03a85fb118e0e941c340d180de01d4227844909d502be02a8057015d032e02a8057035a249448a40c980de01d42b78f3109d502ee01492b281733d2c3b540b78df24e12059c24f05b21a0480b40af835a249448b405980b2015c3858367031502b637a80f88153016c02a80570311025e02d80590cf6457a04ac32317e1023e2c590af0a961b9c1a8892c81134fcc76b408594da2e841cb8b5a80ff1bd445881d680cf0e34537838d046a019a03cc6530cea1d142b0857b215a22bc453884110963c447a48e751fa243bc3b580d905521af43c94067871a2922014c56d0ab6114c22a86ed1e5e3ff4a25858b05160cd4014405f8ada25043c3801880a30604700404da7722c3a025c32f1c6e0b240c881968033512c533800f2409005e3e0811280230c74117400380a242fa000ce290002000c07080db002d000e000807f009607ec51480031d36012c74e89950872000c74d8011009613d474781fb1d3a00646c480930002265402693971bee1ecc0ca84970faa1e9c79e92e31b1a34ca026c04b1d3a167c74f80031d3607ec00c8d89012607b403f850b0a4246046fb404b80063a6c2788010803300440018e9b09e2006474b80031d3600040f6807f1d3a07ec4ca80791a6613d48bd8e8f092e107c22f906e8033000c74d800108723d3c06791a080232b2c6e680ff237e1edc3e7800100220244049801783d634ca008c07f02bd003693a800500561892001c001000601fc51140039c3a07ec0018539000207b403f82431b12036c7148acb02d60b247448df7001e003474b85ab07f2246428585151d2214e40068e97084a1c6400082430686005c019803102120044750874103b6267472840118862004200bc55325ae1d04064801700320c447fe80b68033178c25f91ae802f10c40178011a5ba078a006d275000a00ac21d92d70e81000e0008e9f0006142c2898df7272e2b2c0008e9f0b460942001ce9f0b4614e400081ed00fe2b540068e910a62106c00189470a8203a407080db10b63a5c6998d89106a048c8bd8e8f092e029a006ce9f0b4601fc00083f3145201fc74f85a300022b5429c81ed1936325c0fd80031bee2b2c4968b9109f614cc74786f70e1e1c4c2108ae115ba1504a2a885d002e040c08287e107ca) (ReplayFast.packedGroup 6 0x38e40018e0303021b04070813d0a16007c09340138d82299a004ced502f2002476a8007000613d475e80390b523b2421c801302fe033ca5a40139daa34fc23381790006380c71c8101012245fc137400d883e0f843f081f680133b3c2d38a66800f3b5c0068a210006046c7678e031dae063409e800709f63af4210812a800f299c76a816d1c71000e0038003001201149cb400987b6299c001c00700063b5c2d2859f0b463b2476a8ecf0872054c4c386e709e20f6c09d82b3007a3a8a003c0331d9e052c28580031dae168c0048ebd0842150443088530056001c01f8ec8800f005c0098ec1085a03d403180170066002424080070a05005e0018ed700663b3c2d1814b0a16002475e84210a82216c82380131d8200ac69f80e10bae3b2400b84b50d8229ea00bc02b00063654044930a8013000c76b80331d9e168c285802b0012115c00b8ec908fe11f401cc17914cd005e0a580e9206500260198ecf0296000c76b85a30a1600ac0218ec901d21094819854110ba412c01c87b90fb64be421280e90296000c76b85a31a7e118c76a84fb1bb2071c8e0808f0012064c0a680168087004c76083610073000c76b80331d9e168c01c401380663b3c0a580031dae168c285802b07e6106c2a0885b10ba20d482080a707f63af4009804b1d92014c021837b1721014e22b847f08fa34fc0bc8bb28087012c764850b00663b3c20d802b0296000c76b85a30a82216c41a83fb07a2029c75e840110c2010c95680e701c2036c7448d3f02e23652021c2190bfa01a40218ed900024a441118e588097142c01580331d9e106c0a580031dae168c2a0886110a600fe07484dc8067000c76b80331d9216946778a668073022409a8ab8806700cc01c80e701c2036c744816b1a7d00e601f85231d82014c292850b0056000c76b80390b3e3b5427884ed09de37641ed8ebd113e075c0538837106a1ee43f0878d022e177c10c81e505fe16f40ec8e58807304d400180391dad00fe2918ec100063b5c20b8ebd09ea13b41ed8ed50b3e299a01ec71902a6000c76b806d0232000475a8193115500ce0a4814302c23a8a015c033007a011401e80330056000c76b85750af60f6c3bf8a86807b00cc015849700063b5c01e857d07b6288a01ec0031dae2ae41748afb27e500ce0018ed7026a00cc76785a300732ae40c38e38806704d424b80031dae148c760849b09463b246ca8439056900ae164802b007100c607380e101b63a2469f8d9525f243b423b848304cd00ae0018ed7001b167c2d18ed509e23b3a003d21f0dea1402001c0cd0252041c0038ecf212a169c76a817b001a0cdc71c8eb500fa02d40a8814b1b2a024c1538e89015e016c75e8ed9008203ec18287b1000605a2006c0071d9e052c083909502520334751800d1c7200ac0d381a51d6a0d0c6ca809303820a9c3ed8e890d4e3b64a06874113564d32015c00d019a288a006c00d02fe4e5c0838007212a3b3c2d38ed502f6033471c81831b2a48bc1818d3f11ba053a003c00d0252033471c803d1f4a06940198dd925863b04018802b00a600fc7518a23030a001c75a8e59068a046408a86eb00f63b6420e89c8807f00f40d2803e807b38e409480cd1b2a060c04980c11d8201846ec803d028603fc02583371d6a0a9c744808d1d92106499887b10f76044417f8c0706763b640018e72809703047608e391b2a060c0a980cd00963ad40d38a22818338e46ca818313121b9c1598ea301823a2438586e71c72054c083812900da3b242d48ed513ba33ca0b0c29b1bb103ee1558168816b06945114033885e069495a80332585018671c8153001a03349cb805d1f4a05fc75a8d9500960cfc106404b81263a8c0a489d500c20a9c24e82ab1d123b240258e7280fb06140a640699d4608940b04017807a052c82a8ea30296072c1ad807c801b04a4066850b0a4214a47678ec10296014c20d800d1bb200f400b80b51a7e03ec034879a82c3059c72c40fb9d9e106c029814b212a03ec0a7cecf1d4637640a58001045220843de91931c7103ee7518dd9007a3b3c3538ed9281a08b489840b5802e3a8c0068dd9007a148476785291d82106c029814b0a1604a406680b5212a48bc6ca8e3901fe060c5908e890d4e503482e40b59d9e106c0a5850b20b5005e71c8017001a37642908ecf0a523b0420d850b019a073200bc2b30dea005c00685211d9e14a4760841b00a6052c09480cd212a169c9178ed51b2a120471c8093016a0004153814c816b054407a80a91db2376405a80fb1cb1005e0a8800d1bb2148476785291d82106c029814b0a1604a4066803f02fe069c0d28e391d6a3654402894701fe0a9c84a8e89015e016c75e8ed9002e27242ff905c807f033401f814d866e3ad2083c0cd14cd00fe71c8185144500362908ecf0a523b04295850b025200fc083800d1a7e0acc27f84fd1d7a3b541e98467103100362958129019a142c2908ecf0a523b0420d82c902fe251c84a85a71daa13f415c800c807f00fc72c82e5243d04a607480e101b63b2469f922f1b29041e751814f0a423b3c2948ec10836014c0a5850b019a0534083879b212a169c76a812909fa046475a412982963a8c0948ffb1db2063c21d80cf1b29041e0a78107043e08b41128e731db239642398246829b3a8c2908ecf0a523b0420d80530296))) (q (q (ReplayFast.packedGroup 6 0x1bd412c81c90106066c360887d0b9e01cc0eb811d0072149c8d7805d22de0022018c2ef006603bc8a785091ee9007e177832b1ece0e0c8998387006209640cd85eb066e2b6400f402b9f8a004c01f82ef0dea0e0c08c802a801b3d3c0788289001900fe34e8211015a3f9c3c4403d82b20ac42a8403b85622b4201cc64704be09740594033847a133a018c237229d00ae1c38ad904b201fa014c3af0005005e1d68016802700a4009802b0b1600c4373808a8063004c015858b156e2ae47378ac1005242ac55a8abf022600ca015c0131cde2b0401490ab156a1dec8578abf156600ac55b8113157100ae8578ab3002600a42aa8e6f158219f438791fb01422ae41d98561277200c2014c0130052163c78b4029802619f42b68ac10ad62acc3298ab91446157c55a8029157e011c36b90f5022622bc55b88410e1e47ec8038f4907662a740519207155e00ac10a8aa2805709dc9c580a1075900a6009867d0ada2b042b58ab31446157c38288c100ea1e1455b8abb005222bca1d8849155609ac10d4029956a2acc55c88411096401c44a8a9d157a197c306821326b900862b680bb0aad004e0098021158215b432d8f0f0052113c0158f0680530084560802900722acc55c8ac3156a004c55f80c308d6288a01cc0211582196c2b68f0f002600ac857402180261d2c0108ab300722afc56190af0ae62ad4a3488b90f1e1b5c37c856b1176219ca2b8abb21d22ae42b28a22807315ac9db8789013100860098ac300722ae42b080211e5e2ada01cc013157e2b0c55a864f1571004e56188f91582004c55a8675007a15ac55c8ab307fe00fc0208ab70e1200e401d88af07ba212c95784a505924432020c2fd1f322af445c87070f1e00e201ec8f91582004c55a8ac31ffa2acc01f803d052900fe33a85391572134c05c403d8d9e253c1ee8ab90077110c32984d30ac211a401c4013802600ce7fe8ab280271b9c22b8033156e152c38485891e661d0c087801280672b0c55c85770e0200cc55e87070072229c788876b0cee21dc55140398ca61d2c85688970daa1b7c55d8aab121209ac232403395862ae480888b90f1e42b436f81bd155500c69038bda8057003c51140218a16030c55c8abf0dae1d2c37e890b120e1da42bb878910d616b4268802110ce3e8c39087f50bea109c1168ce121f2011c2ae4021915a22ec86e401f877e288a00ec0a5149100560de8a48802724cc30981468023004c52b856d0ab63ff45258a4d0022296453387d3117a212c00a8a4f112a294c0098a570dda114c22a87150205005600a858d12d100560098a570ada1bb404b40139ffa004c5278a4d002229643a38a4b0886194c00f8b39003a299c52885b10dba1b5403c88af114e00547be884b1e22291c52190ef01c6288a00fca4b00222964526864f14cd0076329801114b219d438486e720f2184c533854b0e7e0f742bd8561027e4d541f9883f108e1292009ca4d002229645338f99117a22e4420878f1ffa292c08986530ac21b549aa8b39181a2942008c01300221e1459c40118026299c3c18a570022293c00e8a4d0aea1b5c29e90251ffa292a00ec97b12d1005e1be80028027420c4b44011a91a25a2006c0d30cfe07f2004cad91445001e31c8bd4800b003c62040038006380c0028dd91c720f6c4c64005800e005c0088009000a3af427a90950b1a2ae2002c0091d920044003801d000a3b3c278851d1daa3b042d4845f07a60032004c0110a16001c00e80090006380c09e804f01ea007c75e8041000a004c76781570a92015c10c878d0f861b1a00fc011002e002400384f509f6252c7678ed50b2e169c55c40138842105c767851d1d81004600380111d9e055c27a84f11d7a3b5400985a91d92007c21184171db21734760401f80223b3c0ab800909e23b5400985a91d9203d421c8057043213d475e8041000e00740018e03027a013c3cc806b0f6220cc00f845725d20f8476083d125bd007e0088ecf09e23b5400985a91d9210e4003801d0012000c70192f91b1a36541628e388027005c0684011802e001c00e80090a72001475e84fb1daa035c2d380111572004c2cd842512963b2200bc0031c06060471c40138006380c55c868d0b3614548698ec08023001475e800900d200440098ed8802308ac11382211d12396473982850021004e0028ebd00d213ec76a85a70012000c21b8619296a0342002c539000e007400480031c060f7421080131d1203cc00280171d46055400f817701523b0484a85151ed638e200fced9044e088472c82d71ce5007607480db1d92365425c8030802f0024079822d044a087c76c8e591ce60a140ea82b705963da2009c0e7000a08a40098ea2800b14e400480070006380c09e804f25421f2400b85a7212a3b5471c80050202060421692c91d81005e0018e03027a013c95088610842010400e815d1d8205fc1d594b4802708ac111821d1cb239cc18e815f2179002600380031c0604f469f80e1001213c427d8ecf1d7a108400990951c721b040808181002e007c010803b1d810086000937d004208ac10e8ed90bd239ca010c0030042380a00fc017001213c400990951d9e13ec75e84211a7e038400380031c0604f402780f7003e145476084b1085a1a9c20580d909d63b641e88ea308ae08b44c1401f802e1b0453240179a7e) (ReplayFast.packedGroup 6 0x4c596881d1699006602f80050092004c021801900662cb45a6815b009a161c1dc8b4102662d2437f866f1f62446488140338086006402f80050092004c026803316a901362b9855f0ace3ccc4548ba70b0e2eba019c01302b6006487d88a71e9a00cc5ca40438ae6017c002804900260184026804321f6229c7a6806900a22d82034c5851729013600e80610092004c5aa8573183e0132030c0050092004c2af85670ae642bc2aa8b69089e160c5d3405182b600cc1808bbb27722c7a002c015002e00d4028858b1086299c00283b300d2503c03040698abe15849a78a6080a3296c5248049006a0e4436f801505ce004c5388a6d077202da024c03100d20f2c028804900f101a6052858d002d00a6034802880cf1b5c36f8b3880bb0f0417a805c80a3019c028401d803a25a203dc3b9010901d60698ad880430dfc0108bde808b01144934065809e09ac01f4049814a0052014c03f0005006e0de807c802f299400b8a5b006a29c400d8a430052256c51a4029802e29c4014857714cd00a600d8a4314b600d400b8a710e02184445c8f27091a29243c788bb10ce00a48748a6912ea17d453380491f462424536404983ea00d452d86bb0dae02c4536838b222d00a62af803514ce158479e8a608037005c533801b00ca0054536401b8096013c00d401794ce012403a801714da01940144075809200d43c28a6d0e220f249658a63022600aa032c0350502093c53082dd0226298a024c87314ce288c0158a5b148600d41da85610422018200dc079002b296c00b878514ce01d4025801b148600541b2887f203622cc01a86df0105006e00b80750096299c3c2871914b621dc01a81bd1492006c0248a490dbe299c51a8a7114d6092432a834d0cde1bfc2f78a230d6a0ecc1a78c0280371b7c52d82e7009617cc38f88af115a21ec266880d0036237451a8a6914d609243da835703ce01942fc81208037158400d88dd02de29a203ac035002e1e1452d808900f601d2044c0170f0a022403d80308113022400b878514b6023c351868f0e621a9403d865f14ce29240458a43049e4e2c14b832d0c06083c1dd408f8112197c00b878514b601ec524808b14861a04047408b86ca0b9c9b9864d28b22a541e680b08113098c00b87850e32296c024890903be292417386df01121ffc43b8201148609341b29467286a4dcc1ba881f0c46200c40682ad055e0c3c06e8145064d022600b89090062292430990790cbe1e1452d80890cfe022c047c24f037e0c5c9c5408b9492005c3c28a5b14860d949b983750ca622e40928fb123ce29da044ca6714e202241d983b7148606fc9c5847f0259022636f82e7270a021437f857b14f9005e52d81bd002d02161ba88b907221afc8098f18810742b4792801a80ff1a0432f824f090e0c5c091407d80a6002203dc1bd00a501e6029800280a301d452d40418282014471b402f86ce00ba002c0050081005e002801680ef00140b14075800a0df2038c005204d01b6002808480d7001406f4069800a09fa033c0050719018e0028bf680c300143fe405f800a28b202ec00527b5016e002874c80b300146bb4053800a1e22027c005075d00d60028a6e805f1cb407c8005075a00ba018c005075900be39687350f0a00c41b580530d2a1a7c027941100b20acc13280f908a6078401a802f00ba035c0d582eb24c2100ca514059809e014c396805900e20b5202cc69f0d2a11540f0809d056609940d5404f800a0164029869f0d2a0dac01887850e4e1cb439a8265157203e403386030b02154c0f0829305aa0bdc02d807104b603b4027405b805e017402d859d0806517202ec0c90196098202cc0050e5a099407c806700b1016e202813e80a7001439680f900ce014c132872d00b30acc148405380260014052872d006203e403387350f0a1cb43998cc501f20acc16a826506623fa452180c51d5a3abc6fe83331c5d013e75685ab1d5d00c6002804f00b203c407a836b0d261aa4393872d01f2099403b806700620b1c18485eb1485013e39a872d0e4e021c21983090a0d012e0028394807f00141d84029800a00a201cc00516a60e5c5c440218b4605ca00dcffd146d001647c8039007e196c7f3801b00420014015cffd14c100860108a62800b196c7f3801b0056017c002803909a6110c00e8a6512be0ce200dc00f28950016002805e802304145334005800a39bc09280051cde008453f856d0072110c32d88f91fce2a6c00d8011128a0e9c52f8a410e92092432b803f12be2a1c54c88950b6619c431940059ffa39bc01c80a500422dfc5b984d30ac615b48b98321281635244d888f9000a00fca2d40458af20ba2021cb4d0b0a2d12010c95d2162164401040418f121c3ca02403385ce0ee41bb402b803600ac5c882ff14da02940db801280571e1c37182ff01f2031a00dc039292a00e401f82ff00720294538802b14ca15dc0208a5b05ce029452d8a6514e21bb4a4b856d0066298c9fe80b128d23ff41d48a43117a298412783c70d02006c221837914d501060978038807f1634a25402b85fe00ac01cce6f004100ce1c58fd705a100a61ca802880630914152402b814a299a012c7250e6a009200fd4170aba115401b400985de00ac004886f070d002617786f5001209941c14009a2660bbc1c3802b05de47c487f8031003e)) (q (ReplayFast.packedGroup 5 0x2401d806d00b6003402982ed017e00e438b8254801b003401180d0801b05fc005c0470015002649584f11781000e00480030032014c00684f118120002006c011000615ac00c800c80270ac4167400d80a6157497c800d013606b40508525059d00460048013036e0002004c0030022002a001c047000300d4533802d0002005400b87690052000400a8017005a004c2bf802b003e22e43c7838b0ed20fc4177800900a600bc0128f6701ae13ec2af9079000500ae0008013002a005c0168a670afe00ac4538f11003d00ae5338f35005500a632f82530626002a000c015002e00a40008a350052195401886d714d900c6533802d006215dc00a801700521da4029800d05de04c49ce8a430cee1ad41c58008806300545324029802a09cc00b4015805229b40e98014805300b43b4871900a600a2016c01914e100a6158800c803f004c88e81d0801b0034002401984220174002400d800200a2005c55d0016007c006844f0c7e18e4a0b8013003224941218bab013e0b04016806b006238ac02982e309c100c622a86470c720014027829903de0c7c086402d808201cc88a804a80470ac4002401f8026002c5f8400d889e3d3c006400b8016042c14a801f000a01cc000803e803f113c22a863f0c8e505c00986f5004604641a5900f01aa047a005c2c908aa505c01b800b000a0ac409b93a3010e054400f400ba82e115401b82f724120d240508073001600fa00fc4550dea01bc19481f10a0d003622486470026328408f89250592003401680ab09d60204018801f1ee60d1407580a102120bdc378800503ba00040ff40318c8e004c08f8925001a00b416482f8801b0b2431c86470c7e0c5c627800d008a3efc1088004801b042431c86470c7e0c5c16488930bd600c495d806b0e1e0154006806480630254009402d8682005c14a8349070e0004032400d80020012005c2950001000e8748a68800300c40299099077a000c5218271270e004c00080bd14c500060188003226629241389099077a4e1c009817d0002495419b807480030bd412983870cbe0ef4009836f0002090c5d580d5001a506c01686b30dd603f443a859d17e100066ba8263242a357c6be80ff051e0a0c68188050002371c8be8164800709c484c83bd00624e1c009913300a6002c0198043000500ce0db8032808705f404a8bf1126a0a3c1a2804505f60be400f403380ee299a018d13300b9007632f85ec803304e40d78012800b00140248013036e016400e801900be00c43c28002803b2d5400c80050092004c0058067003a19f41f782e70ca64f2486840198092001400c803300262d5403d8b948067) (q (ReplayFast.packedGroup 3 0x4437a80f9001d000e05281bd0022000c01380a5001a014c007800900761764027831f09f6257c08e807f000e197c13c869705860b7412b94b104da115401b81ad03620d140f74003804e014c008804f014a0bb400a80031852005c03189e701ca09f40f981f5003a004c02b856b05ba328200bc053185200f40524003802a009c0298011009e0294176828300e20ca4072808d00062f7200ac02700a6004400a807112d90056008800f001a009c02985d9009e0294176801500c6008200ac02700a600440528319000f001c1af4011814a004485a802700a60f6a008c0a5004e006c01380a5068e011c029800d00f2) (ReplayFast.packedGroup 0 0x40028003001500160de81750009000e0018fcf014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30062 : (runProg 6 (evenMask 217) (s30062,get4 s30062 0) p30062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h77 h78 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s30062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z4652 u112 112),Z917,Z917⟩,⟨Z1790,Z6086,Z1790,Z1790⟩,⟨(R Z2689 u56 56),Z7254,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z169 68),Z3787,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R (R Z4869 u78 78) u112 112),Z1110,Z1110⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7642 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1291,(R Z5176 u112 112),Z1291,Z1291⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6725,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z3011 57),(R Z7847 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4369 u32 32) u96 96),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1495 u125 125),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2418,Z6965,Z2418,Z2418⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4737 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z6154,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z7333 u77 77),Z2716,Z2716⟩⟩,⟨⟨(R Z225 u77 77),Z3861,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1129,Z4918,Z1129,Z1129⟩,⟨Z1986,Z6506,Z1986,Z1986⟩,⟨(R u120 Z2901 120),(R Z7687 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z487 u78 78),Z4110,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1334,Z5280,Z1334,Z1334⟩,⟨Z2222,(R (R Z6778 u64 64) u77 77),Z2222,Z2222⟩,(R Z3075 u64 64)⟩,⟨⟨Z723,(R (R (R Z4444 u32 32) u96 96) u112 112),Z723,Z723⟩,⟨Z1531,(R (R Z5650 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2459,Z7018,Z2459,Z2459⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4767 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z7387 u64 64) u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z303,Z3886,Z303,Z303⟩,⟨Z1172,(R (R Z4989 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2021,Z6570,Z2021,Z2021⟩,⟨(R u57 Z2926 57),(R Z7753 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1379 91),(R Z5366 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2264 u42 42),Z6848,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3103⟩,⟨⟨(R (R u16 Z779 16) u32 32),Z4470,(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u91 Z1592 91),(R Z5845 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,(R (R Z7067 u64 64) u77 77),Z2580,Z2580⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1070,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z7567,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4004 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u120 Z1224 120),(R Z5041 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2059 120),Z6658,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2955 57),(R Z7802 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z622 u45 45),(R (R Z4261 u32 32) u96 96),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R Z1418 u27 27),(R Z5552 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2362,(R Z6901 u77 77),Z2362,Z2362⟩,(R Z3205 u125 125)⟩,⟨⟨Z873,Z4542,Z873,Z873⟩,⟨(R Z1734 u42 42),Z6010,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,(R Z7162 u64 64),Z2639,Z2639⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),(R Z4670 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z6102,Z1808,Z1808⟩,⟨Z2694,(R Z7264 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z173 68),Z3799,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R Z4883 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1970,Z6454,Z1970,Z1970⟩,⟨(R u117 Z2846 117),(R Z7651 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4070 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z5235 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6744,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u16 Z710 16),Z4386,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5623 u32 32) u96 96),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u109 Z2438 109),(R Z6981 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4744 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R Z6170 u77 77),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R (R Z7342 u64 64) u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3874,Z250,Z250⟩,⟨Z1143,Z4938,Z1143,Z1143⟩,⟨Z2003,Z6526,Z2003,Z2003⟩,⟨(R u120 Z2905 120),Z7723,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z517 u27 27),Z4118,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1338,(R Z5297 u112 112),Z1338,Z1338⟩,⟨Z2233,(R Z6805 u64 64),Z2233,Z2233⟩,Z3086⟩,⟨⟨Z751,(R (R Z4450 u32 32) u96 96),Z751,Z751⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5673 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2469 16),Z7024,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6246 u77 77),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7397 u64 64) u77 77),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z322,(R Z3974 u78 78),Z322,Z322⟩,⟨Z1177,Z5000,Z1177,Z1177⟩,⟨Z2026,Z6610,Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R Z7758 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4186,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1386 91),(R Z5398 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2270 106),Z6870,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u16 Z783 16) u32 32),Z4494,(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u91 Z1597 91),Z5958,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2598,Z7096,Z2598,Z2598⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1945,Z6374,Z1945,Z1945⟩,⟨(R u117 Z2788 117),Z7586,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4024 u78 78) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1244 57),Z5055,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2072 120),Z6678,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2976 121),(R Z7811 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z654 16),Z4268,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u91 Z1429 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2372 u45 45),Z6914,(R Z2372 u45 45),(R Z2372 u45 45)⟩,Z3211⟩,⟨⟨Z885,(R Z4594 u112 112),Z885,Z885⟩,⟨(R u106 Z1743 106),(R Z6026 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,(R Z7178 u77 77),Z2649,Z2649⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),Z4683,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1816,Z6122,Z1816,Z1816⟩,⟨Z2700,Z7283,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R Z4889 u78 78),Z1121,Z1121⟩,⟨Z1974,Z6474,Z1974,Z1974⟩,⟨(R u120 Z2892 120),(R Z7672 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z461,Z4076,Z461,Z461⟩,⟨Z1314,(R (R Z5244 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2194,Z6760,Z2194,Z2194⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u16 Z714 16),(R (R Z4422 u32 32) u96 96),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1507,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨(R u109 Z2442 109),Z6997,(R u109 Z2442 109),(R u109 Z2442 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4749 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6194,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z7356 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3878,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,(R Z4972 u112 112),Z1158,Z1158⟩,⟨Z2008,Z6542,Z2008,Z2008⟩,⟨(R u120 Z2909 120),Z7737,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,⟨(R u91 Z1369 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2237 u105 105),Z6825,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3095⟩,⟨⟨(R (R Z755 u77 77) u80 80),(R (R Z4460 u32 32) u96 96),(R (R Z755 u77 77) u80 80),(R (R Z755 u77 77) u80 80)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5718 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7033 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4793 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z6266 u77 77),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z7511 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,(R Z3986 u78 78),Z330,Z330⟩,⟨Z1181,Z5009,Z1181,Z1181⟩,⟨Z2030,(R Z6626 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z7763,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4208,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1390 91),(R (R Z5510 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2293 u112 112),Z6878,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨Z2607,Z7128,Z2607,Z2607⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1949,Z6394,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7594,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4032 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5108 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2175 106),Z6694,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7834,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z661,(R Z4286 u112 112),Z661,Z661⟩,⟨Z1450,(R (R Z5596 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u106 Z2391 106),(R Z6925 u77 77),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z899,Z4602,Z899,Z899⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨Z2662,(R Z7185 u77 77),Z2662,Z2662⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4722,Z970,Z970⟩,⟨(R u4 Z1825 4),Z6138,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,(R Z7316 u77 77),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z207 65),Z3839,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R Z4897 u78 78),Z1125,Z1125⟩,⟨Z1979,(R Z6490 u64 64),Z1979,Z1979⟩,⟨(R u120 Z2896 120),Z7678,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z469,(R Z4093 u112 112),Z469,Z469⟩,⟨Z1325,Z5259,Z1325,Z1325⟩,⟨Z2207,(R Z6769 u77 77),Z2207,Z2207⟩,Z3052⟩,⟨⟨Z718,(R (R Z4433 u32 32) u96 96),Z718,Z718⟩,⟨Z1517,(R (R Z5642 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2446,(R Z7008 u64 64),Z2446,Z2446⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u68 Z1010 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6210,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R (R Z7361 u64 64) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3882,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1163,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨Z2012,Z6562,Z2012,Z2012⟩,⟨(R u57 Z2916 57),Z7743,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,⟨(R u91 Z1374 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,Z3099⟩,⟨⟨(R u16 Z765 16),(R (R Z4465 u32 32) u96 96),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1569,(R Z5797 u112 112),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7058 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4798 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1929,(R Z6286 u77 77),Z1929,Z1929⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7530 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1212 120),Z5028,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2052,Z6642,Z2052,Z2052⟩,⟨(R u57 Z2948 57),(R Z7768 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4230,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R (R Z5516 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R u109 (R Z2345 u77 77) 109) u125 125),Z6891,(R (R u109 (R Z2345 u77 77) 109) u125 125),(R (R u109 (R Z2345 u77 77) 109) u125 125)⟩,Z3199⟩,⟨⟨(R u65 Z845 65),(R Z4528 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7136 u64 64),Z2613,Z2613⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1104,(R Z4848 u78 78),Z1104,Z1104⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z7618,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4046 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5125 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2179 106),(R Z6706 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3000 57),(R Z7839 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z666 16),Z4302,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1471,(R (R Z5603 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2408,Z6952,Z2408,Z2408⟩,Z3247⟩,⟨⟨Z913,Z4618,Z913,Z913⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨Z2669,Z7244,Z2669,Z2669⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R Z4654 u112 112),Z930,Z930⟩,⟨Z1792,Z6090,Z1792,Z1792⟩,⟨(R Z2691 u56 56),(R Z7256 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z170 68),Z3789,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R Z4871 u78 78),Z1113,Z1113⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7643,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4060,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1299,(R Z5177 u112 112),Z1299,Z1299⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z6730 u64 64),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z3013 57),(R Z7850 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4370 u32 32) u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z5619 u32 32) u96 96),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2419,(R Z6970 u64 64),Z2419,Z2419⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6158,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z7337 u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3866,Z228,Z228⟩,⟨Z1134,(R (R Z4924 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1995,Z6510,Z1995,Z1995⟩,⟨(R u120 Z2902 120),(R Z7696 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z493,Z4112,Z493,Z493⟩,⟨Z1335,(R Z5292 u112 112),Z1335,Z1335⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,Z3083⟩,⟨⟨Z748,(R (R Z4445 u32 32) u96 96),Z748,Z748⟩,⟨Z1533,(R (R Z5651 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u16 Z2461 16),(R Z7021 u64 64),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1018,Z1018⟩,⟨(R u53 Z1874 53),(R Z6230 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R (R Z7391 u64 64) u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z310,Z3907,Z310,Z310⟩,⟨Z1174,(R (R Z4990 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2022,Z6578,Z2022,Z2022⟩,⟨(R u57 Z2927 57),Z7754,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4170,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1381 91),Z5368,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),Z6852,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3104⟩,⟨⟨(R u16 Z780 16),Z4472,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1593,(R Z5846 u112 112),Z1593,Z1593⟩,⟨Z2581,Z7085,Z2581,Z2581⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3730,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1939,Z6362,Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z7568,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4008 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),Z5042,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2062 120),Z6662,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2973 121),Z7803,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4262 u32 32) u96 96),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5570 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2363,Z6907,Z2363,Z2363⟩,(R Z3206 u125 125)⟩,⟨⟨Z877,Z4546,Z877,Z877⟩,⟨Z1735,Z6014,Z1735,Z1735⟩,⟨Z2645,(R Z7166 u64 64),Z2645,Z2645⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u27 27),(R Z4672 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,(R Z6106 u77 77),Z1813,Z1813⟩,⟨Z2696,Z7266,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z174 68),Z3801,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,(R (R Z4884 u78 78) u112 112),Z1117,Z1117⟩,⟨Z1971,Z6462,Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R Z7659 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4071 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R (R Z5236 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2189,Z6745,Z2189,Z2189⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u16 Z711 16),(R Z4396 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1500,(R (R Z5624 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2439 109),Z6985,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4745 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z7349 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3875,Z254,Z254⟩,⟨Z1146,(R (R Z4939 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2004,(R Z6530 u64 64),Z2004,Z2004⟩,⟨(R u120 Z2906 120),(R Z7726 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z518 u27 27),Z4120,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1339,(R (R Z5327 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2234,(R Z6817 u64 64),Z2234,Z2234⟩,Z3089⟩,⟨⟨(R (R Z752 u77 77) u80 80),(R (R Z4457 u32 32) u96 96),(R (R Z752 u77 77) u80 80),(R (R Z752 u77 77) u80 80)⟩,⟨(R Z1548 u96 96),(R Z5687 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u16 Z2472 16),Z7027,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3380⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R u53 Z1036 53),(R Z4787 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),(R Z6250 u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z7500 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z327,(R Z3976 u78 78),Z327,Z327⟩,⟨Z1178,Z5003,Z1178,Z1178⟩,⟨Z2027,Z6614,Z2027,Z2027⟩,⟨(R u121 Z2934 121),Z7759,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4190,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1387 91),(R Z5401 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2271 106),(R Z6873 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3158⟩,⟨⟨(R (R u16 Z784 16) u32 32),Z4496,(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u91 Z1598 91),Z5962,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2599,Z7108,Z2599,Z2599⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1946,Z6378,Z1946,Z1946⟩,⟨(R u117 Z2789 117),(R Z7587 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4027 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),(R Z5066 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2078 u112 112),Z6682,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2977 121),Z7824,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z655 16),Z4270,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u91 Z1430 91),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6916 u64 64),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z887,(R Z4596 u112 112),Z887,Z887⟩,⟨(R u106 Z1749 106),Z6030,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,(R Z7179 u77 77),Z2659,Z2659⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),Z4690,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1817,Z6126,Z1817,Z1817⟩,⟨(R u120 Z2703 120),(R Z7286 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R Z4891 u78 78),Z1122,Z1122⟩,⟨Z1975,Z6478,Z1975,Z1975⟩,⟨(R u120 Z2893 120),Z7673,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z462 u42 42),Z4078,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1315,(R (R Z5245 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2196,(R Z6763 u64 64),Z2196,Z2196⟩,(R u121 Z3039 121)⟩,⟨⟨(R u16 Z715 16),(R (R Z4425 u32 32) u96 96),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1508,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1508,Z1508⟩,⟨(R u109 Z2443 109),Z6998,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4750 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z6198,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7357 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3879,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,(R (R Z4979 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2009,Z6546,Z2009,Z2009⟩,⟨(R u120 Z2910 120),Z7739,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4137 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2238 u105 105),(R Z6828 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3096⟩,⟨⟨(R Z756 u80 80),(R (R Z4461 u32 32) u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4794 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6270 u77 77),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2761 53),Z7512,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z332,(R Z3987 u78 78),Z332,Z332⟩,⟨Z1182,Z5011,Z1182,Z1182⟩,⟨Z2032,Z6630,Z2032,Z2032⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7764,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),Z4212,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1391 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2323 109),(R Z6880 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z833,Z4518,Z833,Z833⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z7131,Z2608,Z2608⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R (R Z4842 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1950,(R Z6398 u64 64),Z1950,Z1950⟩,⟨(R u53 Z2819 53),(R Z7596 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4038 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),(R Z6697 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2981 121),Z7835,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z663 16),Z4290,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1461,(R (R Z5597 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2401,(R Z6929 u77 77),Z2401,Z2401⟩,Z3237⟩,⟨⟨Z901,Z4604,Z901,Z901⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨Z2665,(R (R Z7187 u64 64) u77 77),Z2665,Z2665⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6142,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,(R (R Z7319 u64 64) u77 77),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z208 65),Z3854,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R Z4902 u78 78),Z1126,Z1126⟩,⟨Z1982,(R Z6491 u64 64),Z1982,Z1982⟩,⟨(R u120 Z2898 120),(R Z7681 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4094 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1326,(R Z5261 u112 112),Z1326,Z1326⟩,⟨Z2214,(R Z6774 u77 77),Z2214,Z2214⟩,Z3072⟩,⟨⟨Z719,(R (R Z4435 u32 32) u96 96),Z719,Z719⟩,⟨Z1518,(R (R Z5644 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2447,Z7010,Z2447,Z2447⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4763 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6214,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R Z7366 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1165,(R (R Z4985 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2013,(R Z6565 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z7744,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4154,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2247,Z6843,Z2247,Z2247⟩,Z3100⟩,⟨⟨(R u16 Z767 16),(R (R Z4466 u32 32) u96 96),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1573,(R Z5801 u112 112),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7062 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,(R (R Z6290 u64 64) u77 77),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7538 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u120 Z1215 120),(R Z5036 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2054 u56 56),Z6646,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2950 57),Z7778,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,Z4236,Z602,Z602⟩,⟨Z1409,(R (R Z5518 u32 32) u96 96),Z1409,Z1409⟩,⟨(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125),Z6894,(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2346 u77 77) u105 105) 109) u125 125)⟩,Z3200⟩,⟨⟨(R u65 Z854 65),Z4530,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u105 105),Z5998,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2623,(R Z7151 u64 64),Z2623,Z2623⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R (R Z4852 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7619,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z387,(R Z4048 u78 78),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),(R Z6710 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3001 57),(R Z7841 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z667 16),Z4303,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1472,(R (R Z5605 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2409,Z6957,Z2409,Z2409⟩,(R Z3258 u125 125)⟩,⟨⟨Z914,Z4620,Z914,Z914⟩,⟨Z1787,Z6077,Z1787,Z1787⟩,⟨Z2670,(R Z7247 u64 64),Z2670,Z2670⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u27 27),(R Z4666 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1793,Z6094,Z1793,Z1793⟩,⟨(R Z2692 u56 56),Z7261,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z171 68),Z3794,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R Z4873 u78 78),Z1114,Z1114⟩,⟨Z1968,(R Z6446 u64 64),Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z7648,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4068,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1300,(R Z5201 u112 112),Z1300,Z1300⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z6732 u77 77),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u16 Z708 16),(R (R Z4372 u32 32) u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z5620 u32 32) u96 96),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2420,Z6972,Z2420,Z2420⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4739 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6162,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),(R Z7338 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3868,Z248,Z248⟩,⟨Z1135,(R Z4930 u112 112),Z1135,Z1135⟩,⟨Z1998,Z6514,Z1998,Z1998⟩,⟨(R u120 Z2903 120),Z7719,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z514 u27 27),Z4114,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1336,(R Z5293 u112 112),Z1336,Z1336⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,Z3084⟩,⟨⟨Z749,(R (R Z4446 u32 32) u96 96),Z749,Z749⟩,⟨Z1535,(R (R Z5652 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u16 Z2463 16),Z7022,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3679,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z4777 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R Z6238 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R (R Z7394 u64 64) u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z311,(R (R Z3922 u32 32) u96 96),Z311,Z311⟩,⟨Z1175,(R Z4995 u112 112),Z1175,Z1175⟩,⟨Z2023,Z6602,Z2023,Z2023⟩,⟨(R u57 Z2929 57),Z7755,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4178,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1384 91),(R Z5383 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2267,Z6858,Z2267,Z2267⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R Z4486 u112 112),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨Z1594,(R Z5852 u112 112),Z1594,Z1594⟩,⟨Z2582,Z7087,Z2582,Z2582⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨Z1941,Z6366,Z1941,Z1941⟩,⟨(R u117 Z2786 117),Z7576,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4016 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5048,Z1235,Z1235⟩,⟨(R u120 Z2066 120),Z6666,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2974 121),Z7806,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z624 u45 45),(R (R Z4264 u32 32) u96 96),(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R Z1420 u32 32),(R Z5571 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2364,Z6908,Z2364,Z2364⟩,(R Z3207 u125 125)⟩,⟨⟨Z879,Z4550,Z879,Z879⟩,⟨(R Z1736 u42 42),Z6018,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2646,(R Z7169 u64 64),Z2646,Z2646⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z943 u27 27),Z4674,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨(R u120 Z2697 120),Z7279,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z175,Z3803,Z175,Z175⟩,⟨Z1118,(R (R Z4886 u78 78) u112 112),Z1118,Z1118⟩,⟨Z1972,Z6466,Z1972,Z1972⟩,⟨(R u117 Z2848 117),Z7662,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z436 u77 77) u105 105),(R (R Z4072 u32 32) u96 96),(R (R Z436 u77 77) u105 105),(R (R Z436 u77 77) u105 105)⟩,⟨Z1311,(R (R Z5238 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2190,(R Z6747 u64 64),Z2190,Z2190⟩,(R u121 Z3036 121)⟩,⟨⟨(R u16 Z712 16),Z4398,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1505,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨(R u109 Z2440 109),(R Z6991 u64 64),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4746 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R (R Z7352 u64 64) u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z257,Z3876,Z257,Z257⟩,⟨Z1151,Z4946,Z1151,Z1151⟩,⟨Z2005,Z6534,Z2005,Z2005⟩,⟨(R u120 Z2907 120),Z7735,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u91 Z525 91),Z4122,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1340,(R Z5333 u112 112),Z1340,Z1340⟩,⟨Z2235,Z6823,Z2235,Z2235⟩,Z3091⟩,⟨⟨(R (R Z753 u77 77) u80 80),(R (R Z4458 u32 32) u96 96),(R (R Z753 u77 77) u80 80),(R (R Z753 u77 77) u80 80)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5688 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2475 u64 64),(R Z7030 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4788 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R Z6254 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z7501,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z328,(R Z3978 u78 78),Z328,Z328⟩,⟨Z1179,(R Z5005 u112 112),Z1179,Z1179⟩,⟨Z2028,Z6618,Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z7760,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4198,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1388 91),(R Z5402 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2282 106),Z6874,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z811,Z4502,Z811,Z811⟩,⟨Z1599,(R Z5966 u77 77),Z1599,Z1599⟩,⟨Z2601,(R Z7117 u64 64),Z2601,Z2601⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3759,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1097,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1097,Z1097⟩,⟨Z1947,Z6382,Z1947,Z1947⟩,⟨Z2806,Z7588,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R Z4028 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5075 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2173 106),(R Z6686 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7827,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 Z656 16),Z4272,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1446 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6922 u77 77),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z888,Z4598,Z888,Z888⟩,⟨(R u106 Z1752 106),Z6034,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,(R Z7181 u77 77),Z2660,Z2660⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),Z4692,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u120 Z2704 120),(R Z7289 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3833,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1123,(R Z4893 u78 78),Z1123,Z1123⟩,⟨Z1976,Z6486,Z1976,Z1976⟩,⟨(R u120 Z2894 120),Z7674,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z464 u42 42),Z4080,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1320,(R (R Z5246 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2198,(R Z6767 u77 77),Z2198,Z2198⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z716,(R (R Z4426 u32 32) u96 96),Z716,Z716⟩,⟨Z1509,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2444,(R Z7000 u64 64),Z2444,Z2444⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z6202,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z7358 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3880,Z277,Z277⟩,⟨Z1161,(R (R Z4980 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2010,Z6550,Z2010,Z2010⟩,⟨(R u120 Z2911 120),(R Z7740 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4138 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1372 91),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2239 u105 105),Z6835,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3097⟩,⟨⟨(R Z757 u77 77),(R (R Z4462 u32 32) u96 96),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1567,(R Z5733 u112 112),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7044,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3694,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4796 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6274 u77 77),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2762 53),Z7520,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z333,(R Z3988 u78 78),Z333,Z333⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5022 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2035,Z6634,Z2035,Z2035⟩,⟨Z2946,(R Z7765 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),Z4218,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6882 u64 64),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3183⟩,⟨⟨(R u65 Z840 65),Z4520,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),Z5986,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2610,Z7132,Z2610,Z2610⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1102,(R Z4843 u78 78),Z1102,Z1102⟩,⟨Z1952,Z6402,Z1952,Z1952⟩,⟨(R u53 Z2820 53),(R Z7604 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4040 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2177 106),(R Z6698 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7836 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u16 Z664 16),Z4291,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1469,(R (R Z5599 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2406,(R (R Z6931 u64 64) u77 77),Z2406,Z2406⟩,Z3243⟩,⟨⟨Z908,Z4610,Z908,Z908⟩,⟨Z1770,Z6058,Z1770,Z1770⟩,⟨Z2666,Z7220,Z2666,Z2666⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6146,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2709 120),(R Z7321 u77 77),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R (R Z4908 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1984,Z6494,Z1984,Z1984⟩,⟨(R u120 Z2899 120),(R Z7684 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u106 Z476 106),Z4098,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z5263,Z1328,Z1328⟩,⟨Z2220,(R Z6775 u77 77),Z2220,Z2220⟩,(R Z3073 u64 64)⟩,⟨⟨Z720,(R (R (R Z4441 u32 32) u96 96) u112 112),Z720,Z720⟩,⟨Z1519,(R (R Z5645 u32 32) u96 96),Z1519,Z1519⟩,⟨(R Z2452 u112 112),(R Z7015 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4765 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z6218,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z7367 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z301,Z3884,Z301,Z301⟩,⟨Z1167,(R (R Z4986 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2018,(R Z6566 u64 64),Z2018,Z2018⟩,⟨(R u57 Z2920 57),(R Z7747 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4162 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1376 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2248,Z6844,Z2248,Z2248⟩,Z3101⟩,⟨⟨(R u16 Z771 16),(R (R Z4467 u32 32) u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u91 Z1590 91),(R Z5838 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R Z7064 u77 77),Z2560,Z2560⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3726,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1933,Z6350,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7556 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1218 120),(R Z5037 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2055 u56 56),(R Z6650 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2951 57),Z7787,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4242,Z605,Z605⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5519 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125),Z6898,(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2347 u77 77) u105 105) 109) u125 125)⟩,Z3203⟩,⟨⟨Z859,Z4534,Z859,Z859⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2634,Z7155,Z2634,Z2634⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1107,(R Z4854 u78 78),Z1107,Z1107⟩,⟨Z1961,Z6422,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7623,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4050,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5131 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2181 106),Z6717,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3002 57),Z7843,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 Z668 16),Z4306,(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1474,(R (R Z5606 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2410,(R Z6958 u64 64),Z2410,Z2410⟩,(R Z3259 u125 125)⟩,⟨⟨Z915,(R Z4649 u112 112),Z915,Z915⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨Z2675,Z7248,Z2675,Z2675⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R Z4668 u112 112),Z940,Z940⟩,⟨Z1803,(R Z6098 u64 64),Z1803,Z1803⟩,⟨(R u120 Z2693 120),Z7262,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3795,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R Z4875 u78 78),Z1115,Z1115⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨(R u117 Z2845 117),Z7649,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4069 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5222 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6738,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u16 Z709 16),Z4380,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5622 u32 32) u96 96),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2421,Z6976,Z2421,Z2421⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4740 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z6166 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R Z7339 u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3873,Z249,Z249⟩,⟨Z1137,Z4934,Z1137,Z1137⟩,⟨Z2001,Z6518,Z2001,Z2001⟩,⟨(R u120 Z2904 120),(R Z7722 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,⟨Z1337,(R Z5296 u112 112),Z1337,Z1337⟩,⟨Z2232,Z6801,Z2232,Z2232⟩,Z3085⟩,⟨⟨Z750,(R (R Z4449 u32 32) u96 96),Z750,Z750⟩,⟨Z1544,(R Z5656 u112 112),Z1544,Z1544⟩,⟨(R u16 Z2467 16),Z7023,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4785 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z6242 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R (R Z7396 u64 64) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z315,(R (R Z3923 u32 32) u96 96),Z315,Z315⟩,⟨Z1176,Z4999,Z1176,Z1176⟩,⟨Z2024,Z6606,Z2024,Z2024⟩,⟨(R u121 Z2930 121),Z7756,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4182,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1385 91),(R Z5397 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2268 u42 42),(R Z6868 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R u16 Z782 16) u32 32),(R Z4488 u112 112),(R (R u16 Z782 16) u32 32),(R (R u16 Z782 16) u32 32)⟩,⟨(R u91 Z1596 91),Z5954,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z7094 u64 64),Z2585,Z2585⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3749,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1088,Z1088⟩,⟨Z1942,Z6370,Z1942,Z1942⟩,⟨(R u117 Z2787 117),(R Z7577 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4023 u78 78) u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1242 57),Z5054,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2068 120),(R Z6670 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7810,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 Z653 16),Z4266,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u91 Z1424 91),(R (R Z5587 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z6910,Z2368,Z2368⟩,(R Z3209 u125 125)⟩,⟨⟨Z882,Z4552,Z882,Z882⟩,⟨(R Z1738 u42 42),Z6022,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,(R Z7171 u64 64),Z2647,Z2647⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z948 91),Z4682,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R u120 Z2699 120),Z7280,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3806,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R Z4887 u78 78) u112 112),Z1119,Z1119⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨(R u120 Z2890 120),(R Z7666 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,⟨Z1313,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2193,Z6758,Z2193,Z2193⟩,(R u121 Z3037 121)⟩,⟨⟨(R u16 Z713 16),(R (R Z4421 u32 32) u96 96),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1506,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1506,Z1506⟩,⟨(R u109 Z2441 109),Z6992,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4748 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z6190,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7353 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,Z3877,Z264,Z264⟩,⟨Z1155,(R (R Z4966 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2007,Z6538,Z2007,Z2007⟩,⟨(R u120 Z2908 120),Z7736,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u91 Z531 91),Z4126,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1368 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2236 u105 105),Z6824,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3092⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R Z4459 u32 32) u96 96),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5692 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,Z7031,Z2507,Z2507⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4790 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6262 u77 77),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2759 53),Z7510,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z329,(R Z3982 u78 78),Z329,Z329⟩,⟨Z1180,Z5006,Z1180,Z1180⟩,⟨Z2029,Z6622,Z2029,Z2029⟩,⟨(R u121 Z2938 121),(R Z7762 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4202 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1389 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2284 106),(R Z6877 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),Z5974,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,Z7123,Z2602,Z2602⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3760,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1948,Z6386,Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z7593,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4030 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z5102 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2174 106),Z6690,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2979 121),Z7833,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z657,Z4278,Z657,Z657⟩,⟨Z1447,(R (R Z5595 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u109 Z2382 109),(R Z6923 u77 77),(R u109 Z2382 109),(R u109 Z2382 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z895,Z4600,Z895,Z895⟩,⟨(R u106 Z1755 106),(R Z6038 u77 77),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,(R Z7184 u77 77),Z2661,Z2661⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,Z4702,Z966,Z966⟩,⟨(R u4 Z1822 4),Z6134,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2705 120),(R Z7291 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R Z4896 u78 78),Z1124,Z1124⟩,⟨Z1977,(R Z6489 u64 64),Z1977,Z1977⟩,⟨(R u120 Z2895 120),(R Z7677 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z466 u42 42),Z4088,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1322,(R Z5251 u112 112),Z1322,Z1322⟩,⟨Z2199,(R Z6768 u77 77),Z2199,Z2199⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z717,(R (R Z4428 u32 32) u96 96),Z717,Z717⟩,⟨Z1510,(R (R Z5638 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2445,Z7006,Z2445,Z2445⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4756 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6206,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7359 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3881,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1162,(R (R Z4982 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2011,Z6558,Z2011,Z2011⟩,⟨(R u57 Z2914 57),Z7742,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,⟨(R u91 Z1373 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2241 u105 105),(R Z6838 u64 64),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3098⟩,⟨⟨(R u16 Z762 16),(R (R Z4464 u32 32) u96 96),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1568,(R Z5737 u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7056 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4797 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z6278 u77 77),Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z7527,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R Z3994 u78 78),Z334,Z334⟩,⟨(R (R Z1208 u32 32) u56 56),Z5026,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2051 u56 56),Z6638,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7767 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4228 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125),(R Z6883 u64 64),(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125),(R (R u109 (R (R Z2344 u77 77) u105 105) 109) u125 125)⟩,Z3197⟩,⟨⟨(R u65 Z843 65),(R Z4526 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5990,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z7133,Z2611,Z2611⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,(R Z4844 u78 78),Z1103,Z1103⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R Z7611 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4044 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5121 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2178 106),Z6702,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,Z7837,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z665 16),Z4294,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1470,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1470,Z1470⟩,⟨Z2407,Z6946,Z2407,Z2407⟩,Z3245⟩,⟨⟨Z911,Z4612,Z911,Z911⟩,⟨Z1773,Z6070,Z1773,Z1773⟩,⟨Z2668,(R Z7237 u64 64),Z2668,Z2668⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4735 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6150,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2710 120),(R (R Z7331 u64 64) u77 77),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R Z4914 u112 112),Z1128,Z1128⟩,⟨Z1985,Z6502,Z1985,Z1985⟩,⟨(R u120 Z2900 120),(R Z7686 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u106 Z482 106),Z4104,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1331,(R Z5278 u112 112),Z1331,Z1331⟩,⟨Z2221,(R Z6776 u77 77),Z2221,Z2221⟩,(R Z3074 u64 64)⟩,⟨⟨Z721,(R (R (R Z4442 u32 32) u96 96) u112 112),Z721,Z721⟩,⟨Z1520,(R (R Z5646 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u16 Z2458 16),Z7016,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4766 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,Z6222,Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R (R Z7369 u64 64) u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z302,Z3885,Z302,Z302⟩,⟨Z1169,(R (R Z4988 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2020,(R Z6567 u64 64),Z2020,Z2020⟩,⟨(R u57 Z2922 57),Z7750,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4164 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1377 91),(R Z5356 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2259,(R Z6847 u64 64),Z2259,Z2259⟩,Z3102⟩,⟨⟨(R u16 Z773 16),(R (R Z4468 u32 32) u96 96),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u91 Z1591 91),(R Z5842 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2576,(R Z7065 u77 77),Z2576,Z2576⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z6354,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7566 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1221 120),(R Z5040 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2056 u56 56),Z6654,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2953 57),Z7798,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4258,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5520 u32 32) u96 96),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2348,(R Z6900 u64 64),Z2348,Z2348⟩,Z3204⟩,⟨⟨Z864,Z4536,Z864,Z864⟩,⟨Z1724,Z6006,Z1724,Z1724⟩,⟨Z2635,Z7160,Z2635,Z2635⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R Z4858 u78 78),Z1108,Z1108⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7641,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4056,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5158 u112 112),Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z6719,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3010 57),(R Z7845 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z705,Z4310,Z705,Z705⟩,⟨Z1475,(R (R Z5607 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2411,Z6961,Z2411,Z2411⟩,(R Z3260 u125 125)⟩,⟨⟨Z916,(R Z4650 u112 112),Z916,Z916⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨Z2681,Z7253,Z2681,Z2681⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30062 ok30062)
