import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29956 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473779) (lf 7969822186842263846938) (lf 548869)) (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 1144014369366589494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023635) (lf 1022420481854636088) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 16644104312) (lf 8191147093527231856678) (lf 10403045515)) (node (lf 33538661720085) (lf 136351656640566) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691760790363645214744) (lf 1144040757645852748) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1121531563521933528) (lf 8117243009348296425484) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974313) (lf 1116987273641312300) (lf 101717107974313) (lf 101717107974313)) (node (lf 843875) (lf 9372063008604333998182) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 6789149494732342476814) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 126452897726540) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866551) (lf 136347495546926) (lf 140200551866551) (lf 140200551866551)) (node (lf 614443) (lf 1022435872735952918) (lf 614443) (lf 614443)) (node (lf 3260743) (lf 8117261029244364079126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 3506557) (lf 6125057710773940551712) (lf 1335443)) (node (lf 103915728511117) (lf 1144052852877934716) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 9298194941127789690934) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 1130512370738184252) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597698182) (lf 963864887183458348) (lf 8117423173124600873008) (lf 9597698182)) (node (lf 6936804533563976614036) (lf 14630469708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 1035947767908483150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566557) (lf 8191210129628363997196) (lf 8389566557) (lf 8389566557))) (node (node (lf 12416458905) (lf 100064484294710) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 1044959917515800588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 8191201123528620867598) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 136348502523982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103366442483872) (lf 1144039658134208558) (lf 103366442483872) (lf 103366442483872)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 8191093041535610290198) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 1089582) (lf 8117450185926272122912) (lf 581639)) (node (lf 91277957943849737030778894) (lf 12214255662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974708232082422267924) (lf 1135009369000886330) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 1044959920871243838) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 102263507337262) (lf 8117450199120411656248) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 15301640276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716428) (lf 1035947767908483156) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 115457101795695841518534718) (lf 7305586271203111387150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214813719) (lf 1144014369970962486) (lf 2214813719) (lf 2214813719)) (node (lf 9224227823600260169882) (lf 9372062976718496792620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 972855591482097678) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 8117288049742616723476) (lf 3260721) (lf 3260721))) (node (node (lf 8486322021408760414342) (lf 136348368306260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125357547602052) (lf 981883680853704756) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523735119) (lf 1130507971080994852) (lf 8523735119) (lf 8523735119)) (node (lf 3539291) (lf 8117414151631694954518) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014184452) (lf 688133) (lf 7010591500505180471332) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 12080283700) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 138546787237964) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372063017957162926262) (lf 1022439175968505948) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 83572884127876) (lf 138546786975749) (lf 8117459212916736180292) (lf 83572884127876)) (node (lf 135801968320663) (lf 126459138850916) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 9298194958719975735382) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 6125039686479826386958) (lf 3383707) (lf 3383707))) (node (node (lf 4228046863) (lf 1135009369739460666) (lf 4228046863) (lf 4228046863)) (node (lf 139100905971885) (lf 102259682132014) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712016103) (lf 1022435872601735188) (lf 16712016103) (lf 16712016103)) (node (lf 3309881) (lf 8117414150532183326740) (lf 3309881) (lf 3309881))) (node (node (lf 12416524455) (lf 1144031962157006934) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 8412553067204515938358) (lf 5973286981) (lf 5973286981)) (node (lf 958547) (lf 1130512369261789222) (lf 958547) (lf 958547)) (node (lf 3178857) (lf 7010483408616565243930) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7969840201240773361690) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1117019160351539302) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435743043599) (lf 8043744286519220420662) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056371) (lf 1022424879901212728) (lf 2056371) (lf 2056371))) (node (node (lf 13624369291) (lf 17046683655) (lf 7231970444888118886438) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 12482887738) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 119852807913550) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 8191048000041778364428) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825410069) (lf 1116991672560844852) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 810742496564248620) (lf 12416639129) (lf 12416639129)) (node (lf 1892579) (lf 124807724097604) (lf 1892579) (lf 1892579)) (node (lf 3522847) (lf 8191102044336818536462) (lf 3522847) (lf 3522847))) (node (node (lf 55528894341157) (lf 139646433067013) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341473) (lf 125351037141038) (lf 12819341473) (lf 12819341473)) (node (lf 2056429) (lf 1130525562327777302) (lf 2056429) (lf 2056429)) (node (lf 3440973) (lf 6936696430122569564182) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8117360113933724549152) (lf 1089541)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 9372080996614564446262) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 990895278759051324) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288473615) (lf 1035922481221517356) (lf 8191246178216592326704) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 16912449612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 1035953265466703950) (lf 122610245066907) (lf 122610245066907)) (node (lf 68726792364093) (lf 6051198666989325418510) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 94563637772332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 1022405085873045518) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 8191210130727875624974) (lf 3309863) (lf 3309863))) (node (node (lf 56628003266595) (lf 139646433083397) (lf 56628003266595) (lf 56628003266595)) (node (lf 14161584323) (lf 1144052852273938478) (lf 14161584323) (lf 14161584323)) (node (lf 8389501005) (lf 1022425977802244128) (lf 8389501005) (lf 8389501005)) (node (lf 3490135) (lf 7231871356900223533078) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 12080021511) (lf 8191327234213792120864) (lf 1630343)) (node (lf 1369121227842846736) (lf 688174) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232775721031) (lf 8043744288718243676218) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 1022438074846249028) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 5637521413) (lf 8560262128882793775160) (lf 12013723795)) (node (lf 101717107957911) (lf 17046683732) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 1135032458745249876) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443547838) (lf 5903651735997144842254) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214780943) (lf 102260219002885) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860077) (lf 981883680853491758) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076843046387410583718) (lf 1130525561790906382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 8117306064141126238228) (lf 3424565) (lf 3424565))) (node (node (lf 2751782949) (lf 138547525812308) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1116991671688134708) (lf 56630687948871) (lf 56630687948871)) (node (lf 2089199) (lf 1022438072698765348) (lf 2089199) (lf 2089199)) (node (lf 3375461) (lf 8117423158830949711894) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 14630469637) (lf 7010609514903689986084) (lf 1253509)) (node (lf 12282388643) (lf 126455917625396) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 125351037141068) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147449) (lf 1130531064717836382) (lf 8121147449) (lf 8121147449))) (node (node (lf 1237015) (lf 139646903238702) (lf 8191345268403510935620) (lf 1237015)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9298185953719744233562) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 7010483402019495477262) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613844508686) (lf 9060335692) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228341815) (lf 981886979388424238) (lf 4228341815) (lf 4228341815)) (node (lf 16712016041) (lf 1022401787874983958) (lf 16712016041) (lf 16712016041)) (node (lf 3440955) (lf 8191237155624174780436) (lf 3440955) (lf 3440955))) (node (node (lf 15637749925) (lf 1117012563281772634) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 9371783759039157452854) (lf 6107537483) (lf 6107537483)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899)) (node (lf 3342697) (lf 8117288053041151606810) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 7969849208440028119066) (lf 1597573)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920488879339913230) (lf 9298122883533751631926) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056518695862450) (lf 1130525564609478712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797105876965343236) (lf 810742499986800684) (lf 7969849215037097885734) (lf 9887797105876965343236)) (node (lf 103915996995749) (lf 125356808634426) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 139646433132622) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 8191075021639542636556) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 1144013270325116980) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 819749695416352812) (lf 12416622761) (lf 12416622761)) (node (lf 59930430971941) (lf 1022405085738827788) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293473) (lf 6936804512115580141582) (lf 3293473) (lf 3293473))) (node (node (lf 88255274414894044227608580) (lf 5637783557) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685090993) (lf 981902372551442478) (lf 12685090993) (lf 12685090993)) (node (lf 2056431) (lf 1130507970409906202) (lf 2056431) (lf 2056431)) (node (lf 3457359) (lf 7969714098252183502870) (lf 3457359) (lf 3457359)))) (node (node (node (lf 565253) (lf 3539327) (lf 8191183119025716002848) (lf 565253)) (node (lf 34637904994343) (lf 117659287601196) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734814781461) (lf 981886979388571706) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 1044938474623098940) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1135001673158066220) (lf 7231970454783723536440) (lf 1204243)) (node (lf 34638441930791) (lf 14630469710) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 1144050653250650190) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 5682272792713718054926) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120409073868947) (lf 1035927978779656246) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 1035922479140995116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 65427989127207) (lf 1022413881966198798) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457325) (lf 8191327224318187470862) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 119855693643860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 9371765743541136310324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2072813) (lf 1022439171941974048) (lf 2072813) (lf 2072813)) (node (lf 3227993) (lf 7010555464011580047382) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335877) (lf 12483338298) (lf 7231871364596804927524) (lf 335877)) (node (lf 1450153) (lf 15435874350) (lf 1450153) (lf 1450153)) (node (lf 52232641372183) (lf 9371909862027747311674) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 1022435875957178438) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 117656804573230) (lf 8191210156016643063868) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 136353804124246) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087631) (lf 1144050653250650196) (lf 6376087631) (lf 6376087631)) (node (lf 25770836088) (lf 6936669404126758780942) (lf 25770836088) (lf 25770836088))) (node (node (lf 6375612431) (lf 981886982274367546) (lf 6375612431) (lf 6375612431)) (node (lf 12685107373) (lf 100060793061422) (lf 12685107373) (lf 12685107373)) (node (lf 57731273498697) (lf 1022408384810631188) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 8117315071340380995604) (lf 3408183) (lf 3408183))) (node (node (lf 3288670245) (lf 981902375571374166) (lf 3288670245) (lf 3288670245)) (node (lf 117661100425350) (lf 9371981916323250487348) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958065) (lf 1022418281623388198) (lf 1958065) (lf 1958065)) (node (lf 3506533) (lf 8117459187627968741398) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1006739467) (lf 15301640197) (lf 8191210142822503530532) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 102266795671606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 1117010363385823308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8120901689) (lf 6124958620587021942796) (lf 8120901689) (lf 8120901689))) (node (node (lf 118209782161559) (lf 837768495797583924) (lf 8560289168072744091736) (lf 118209782161559)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826977) (lf 9372063002007264231514) (lf 1826977) (lf 1826977)) (node (lf 3244301) (lf 8117288046444081840142) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 117656670355532) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341883) (lf 1144016568389681198) (lf 8523341883) (lf 8523341883)) (node (lf 893003) (lf 1130500273559961622) (lf 893003) (lf 893003)) (node (lf 3309885) (lf 5903651740395191353366) (lf 3309885) (lf 3309885))) (node (node (lf 1400875) (lf 1135026961925505114) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1135007169977614390) (lf 14698504331) (lf 14698504331)) (node (lf 111830139851395718072385586) (lf 1130507971886301232) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3457387) (lf 6789149501329412243482) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 8191327230915257237530) (lf 1597575)) (node (lf 97318390292645) (lf 1144050653720461432) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 9150566945342316298294) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 882808887701962812) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301985295) (lf 837764097751072812) (lf 8117396151526836600880) (lf 5301985295)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961290) (lf 1117010363385823310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089211) (lf 6936723446222775697420) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 100064484229174) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280857) (lf 9150404810258172526636) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076771388835266596) (lf 1022424876948422668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 8191183109130111352846) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 125353251864654) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466222612656) (lf 1035947767908483118) (lf 104466222612656) (lf 104466222612656)) (node (lf 1859755) (lf 1130525562596212762) (lf 1859755) (lf 1859755)) (node (lf 3391829) (lf 6493992586751244533782) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1613957) (lf 139647037456389) (lf 8560136014899087638560) (lf 1613957)) (node (lf 34637770711055) (lf 136350985551916) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 963872580610670650) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 1130512370872401982) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 98964972404782) (lf 8560136028093227171896) (lf 5570207763)) (node (lf 30239992635415) (lf 16912449614) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 1117010363385823316) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548160517701820) (lf 6789077437138304417806) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 119859250946194) (lf 1135007169977434117) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150620029098) (lf 9150548925446248644652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563297027211302) (lf 1130507969604599822) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 8117243013746342936596) (lf 3457327) (lf 3457327))) (node (node (lf 127005875314855) (lf 125353386082388) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042054213) (lf 9371783757939645825076) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980484269) (lf 1022418281489170468) (lf 16980484269) (lf 16980484269)) (node (lf 3391835) (lf 7010591492808599076886) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 1105996) (lf 7010555471708161441828) (lf 598033)) (node (lf 3557187619) (lf 100067638165556) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215052822) (lf 9371972912422530613306) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783927) (lf 1044959921408114758) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981044251920580612) (lf 126452763508782) (lf 8560262131081817030716) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 9371927891819419615318) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 7969687072256372719630) (lf 3416479) (lf 3416479))) (node (node (lf 6375563287) (lf 1035930177802911802) (lf 6375563287) (lf 6375563287)) (node (lf 139100906021037) (lf 1026920777309929518) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282196222757367775272) (lf 1130506870495608852) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178809) (lf 6936804515414115024916) (lf 3178809) (lf 3178809))) (node (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575395639430) (lf 837769591484006454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908913) (lf 1022421580158320678) (lf 1908913) (lf 1908913)) (node (lf 3424615) (lf 8191345243114743496726) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9597722763) (lf 15436128358) (lf 8191345250811324891172) (lf 9597722763)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 1135026961187029068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 8190993956846249820172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870386017198214) (lf 98961684070405) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94300641405253634983526424) (lf 94563234857004) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777825) (lf 9371981942711529554020) (lf 1777825) (lf 1777825)) (node (lf 3195157) (lf 6936714440123032567822) (lf 3195157) (lf 3195157))) (node (node (lf 87650737709102135901454371) (lf 125351037075461) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341871) (lf 138546787221550) (lf 8523341871) (lf 8523341871)) (node (lf 909387) (lf 1022421579084578838) (lf 909387) (lf 909387)) (node (lf 3293509) (lf 7010456384819777716246) (lf 3293509) (lf 3293509))) (node (node (lf 3959808043) (lf 1117018060839911524) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 981884780365332534) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007251) (lf 1022438073504071728) (lf 2007251) (lf 2007251)) (node (lf 3482023) (lf 8117360110635189665818) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 8117396139432208695322) (lf 155655)) (node (lf 12550758539) (lf 1144039658134208517) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1026920777310175286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 855785090914435128) (lf 2023603) (lf 2023603))) (node (node (lf 11476787339) (lf 16912523388) (lf 7010591501604692099110) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 138550679928886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 1144050653250650188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531563521933496) (lf 8191029985643268849676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410071) (lf 1026919680147488820) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 1144008871808188460) (lf 101717107974297) (lf 101717107974297)) (node (lf 811075) (lf 9372081023002843512934) (lf 811075) (lf 811075)) (node (lf 3408159) (lf 7010510423617259749390) (lf 3408159) (lf 3408159))) (node (node (lf 8338730055520019054755) (lf 136348368306252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044470) (lf 138546787237934) (lf 139650796044470) (lf 139650796044470)) (node (lf 109412288176133264657432618) (lf 1022438071759241238) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293511) (lf 8191048005539336503318) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 3539325) (lf 6936714450018637217824) (lf 1597587)) (node (lf 103915460010125) (lf 11543101484) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 9371981917422762115126) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 972880880249536572) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171590) (lf 981879285692973100) (lf 8191210149419573297200) (lf 1171590)) (node (lf 9002857885867424759972) (lf 15301640268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350227) (lf 1117012562409111630) (lf 122610379350227) (lf 122610379350227)) (node (lf 8389566525) (lf 8191327223218675843084) (lf 8389566525) (lf 8389566525))) (node (node (lf 14563942553) (lf 963870381587218437) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 94563637755948) (lf 34638710399003) (lf 34638710399003)) (node (lf 134705543946405) (lf 1022399588314824718) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211559) (lf 8560136005003482988558) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113757855876) (lf 138546787237893) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 1135033558256893998) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 846764697520144416) (lf 8389501029) (lf 8389501029)) (node (lf 3408215) (lf 6494001593950499291158) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 1105966) (lf 8191237162221244547104) (lf 1171591)) (node (lf 1450033) (lf 12482723886) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 963872580610719802) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 1130531062570352702) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 102263641554990) (lf 8117459206319666413624) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 15435874388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 1135026961187029076) (lf 16980353243) (lf 16980353243)) (node (lf 140204310257855) (lf 7969669057857863204878) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214813711) (lf 102259682131973) (lf 2214813711) (lf 2214813711)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 1022435872199081998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 8191075026037589147668) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981128999046) (lf 136348502523988) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125357547602052) (lf 1135006070466002996) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087)) (node (lf 3195229) (lf 8191201127926667378710) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1106053) (lf 1089620) (lf 7231952429390097743908) (lf 1106053)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 139646433083468) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1130525567025397852) (lf 2039929) (lf 2039929))) (node (node (lf 810731505810817156) (lf 138547391594542) (lf 8117540277710028996676) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 136354743648356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612375) (lf 9371981935014948159574) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 6493974567954688507918) (lf 3178761) (lf 3178761))) (node (node (lf 6375530511) (lf 1144016568860000314) (lf 6375530511) (lf 6375530511)) (node (lf 1135011022429913260) (lf 102259816349742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15638257833) (lf 1022438071625023508) (lf 15638257833) (lf 15638257833)) (node (lf 3326265) (lf 8117423157731438084116) (lf 3326265) (lf 3326265))) (node (node (lf 15637749927) (lf 1026940568519524357) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 8486340043499488362550) (lf 7047028805) (lf 7047028805)) (node (lf 958515) (lf 1022435873809694758) (lf 958515) (lf 958515)) (node (lf 3211625) (lf 7231844337501482516506) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 8117414153830718210074) (lf 1138821)) (node (lf 24741897609229) (lf 1117019160485757030) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104501263) (lf 8412679167994082541622) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 1130512370469748792) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 17046757502) (lf 8117414160427787976742) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 12482936890) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136903762043033) (lf 125351037141070) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121530463204868280) (lf 6051252709085342334988) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5972893717) (lf 1135006070465789957) (lf 5972893717) (lf 5972893717)) (node (lf 16711622839) (lf 8043591158634331406380) (lf 16711622839) (lf 16711622839)) (node (lf 1859779) (lf 1022395190134030348) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 7969786151448175050766) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 139646903238732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308721) (lf 126450682986542) (lf 12819308721) (lf 12819308721)) (node (lf 1941707) (lf 1044959918186889238) (lf 1941707) (lf 1941707)) (node (lf 3457357) (lf 7010483406417541988374) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106501) (lf 3441023) (lf 6936804522011184791584) (lf 106501)) (node (lf 8707709976289488486540) (lf 11543347244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981902380672499858) (lf 102259816497210) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 1130524465366270012) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214731789) (lf 1035922481355735084) (lf 8117540266714912718896) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 17046683724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 1117019159478976590) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852565098911132447113276) (lf 6493920524759159963662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107389979) (lf 1026920777309929477) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 963864884029276204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003056068993060733092) (lf 1022407284896333838) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 8560145012202737745934) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 117653516222469) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 6863008549512073887796) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 1022435873407041568) (lf 8389500973) (lf 8389500973)) (node (lf 3539287) (lf 7305658333195195957270) (lf 3539287) (lf 3539287)))) (node (node (node (lf 204807) (lf 12080701492) (lf 8191345248612301635616) (lf 204807)) (node (lf 1369121227708629008) (lf 14362001454) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232775720983) (lf 8412679170193105797178) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 1022439174357893188) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 8926167086) (lf 8191345261806441168952) (lf 14161207443)) (node (lf 105015777091751) (lf 119861129461846) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 1144039658134208596) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555359906676926) (lf 6125012664882062114830) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228128791) (lf 102263507550266) (lf 4228128791) (lf 4228128791)) (node (lf 68723570810925) (lf 1035926877187244078) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870067985174806694) (lf 1044959917650018318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 6936723450620822208532) (lf 3473717) (lf 3473717))) (node (node (lf 3288670247) (lf 139646433132549) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1144013269855010868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718439) (lf 1044959919126413348) (lf 17114718439) (lf 17114718439)) (node (lf 3391845) (lf 8191210135125922136086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 14630821978) (lf 7231970443788607258660) (lf 1384581)) (node (lf 12282388627) (lf 136351522422836) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 138546787287116) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295481) (lf 5534662810227242549260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 139647037456430) (lf 8117540278809540624454) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 138553901154406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967087265) (lf 9371972930014716657754) (lf 14967087265) (lf 14967087265)) (node (lf 3293449) (lf 7231844330904412749838) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613844475918) (lf 5637767173) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 69823216705591) (lf 1026922976333217838) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117020816129425576) (lf 1022405086409916438) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473723) (lf 8560172037099036901396) (lf 3473723) (lf 3473723))) (node (node (lf 12416589993) (lf 1117012563415990362) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 100060793241654) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 1044959919260631078) (lf 811091) (lf 811091)) (node (lf 3359083) (lf 8191075029336124031002) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8117423161029972967450) (lf 1138823)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 9371909859828724056118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1044959920468590648) (lf 2007157) (lf 2007157))) (node (node (lf 94567463469188) (lf 819749699107340332) (lf 8117423167627042734118) (lf 94567463469188)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (node (lf 52233044189211) (lf 981902372551442510) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007707) (lf 6125057699778824273932) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 1144013270459334708) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 819749695819005996) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 1022408384273760268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 7010591488410552565774) (lf 3326241) (lf 3326241))) (node (node (lf 99517413499043) (lf 117656804573262) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685090977) (lf 1135024762163740718) (lf 12685090977) (lf 12685090977)) (node (lf 1958091) (lf 1022424877887946778) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 8117288050842128351254) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1155205) (lf 3342721) (lf 7010609512704666730528) (lf 1155205)) (node (lf 26941189316623) (lf 119858310889516) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076869) (lf 1135009369000869946) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 1044959920737026108) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 1144008871808172037) (lf 7969840217733447778360) (lf 1543675923)) (node (lf 65425170178103) (lf 15301640270) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224362949183415074970) (lf 1144052852273938510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 5903633721598635327502) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120409073868939) (lf 1035927978913873974) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 1116987273641623596) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273252903) (lf 1022418280012775438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 8191345238716696985614) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952419553286) (lf 119855827861588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 837768491972378676) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 1130525562998865952) (lf 1941677) (lf 1941677)) (node (lf 3277145) (lf 8117360108436166410262) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598021) (lf 12483354682) (lf 7305658340891777351716) (lf 598021)) (node (lf 1466419) (lf 16643981358) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 8412697184591615311930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 1022438074980466758) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 119855827861550) (lf 8117450201319434911804) (lf 1220629)) (node (lf 135802102669479) (lf 138552827412566) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604059) (lf 1144052852273938516) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 7010456380421731205134) (lf 3162371) (lf 3162371))) (node (node (lf 6375858209) (lf 1026922976333217797) (lf 6375858209) (lf 6375858209)) (node (lf 16980091067) (lf 100061195714606) (lf 16980091067) (lf 16980091067)) (node (lf 66527500738633) (lf 1022418280415428628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 6789194534027151147028) (lf 3424567) (lf 3424567))) (node (node (lf 3825541157) (lf 1026938369496236037) (lf 3825541157) (lf 3825541157)) (node (lf 126457193447558) (lf 9372062981116543303732) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941737) (lf 846767996055027750) (lf 1941737) (lf 1941737)) (node (lf 3539301) (lf 8191246163922941165590) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1812045835) (lf 15301910628) (lf 7969876235535350530084) (lf 1812045835)) (node (lf 1482805) (lf 12214435894) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1135024762163740748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 6493893502061884063756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 819738705199775878) (lf 98961147199493) (lf 8560289170271767347292) (lf 819738705199775878)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810649) (lf 9372081016405773746266) (lf 1810649) (lf 1810649)) (node (lf 3260685) (lf 8191075022739054264334) (lf 3260685) (lf 3260685))) (node (node (lf 1319065) (lf 119852807847941) (lf 1319065) (lf 1319065)) (node (lf 4228309039) (lf 5637767214) (lf 4228309039) (lf 4228309039)) (node (lf 892971) (lf 846759199962005526) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))) (node (node (lf 3154485291) (lf 1144034161180262490) (lf 3154485291) (lf 3154485291)) (node (lf 119860392116362) (lf 1144014369366573110) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023669) (lf 1022424879364341808) (lf 2023669) (lf 2023669)) (node (lf 3506539) (lf 7010510430214329516058) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 8560262112390119358490) (lf 1204363)) (node (lf 103915728511141) (lf 1144050653854679160) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 9298140897932261146678) (lf 5704933443) (lf 5704933443)) (node (lf 8121131061) (lf 1022424880169648188) (lf 8121131061) (lf 8121131061))) (node (node (lf 81605370723237347941498886) (lf 94566926090284) (lf 8191183127821809025072) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 639052) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357961242) (lf 1135024762163740750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056411) (lf 7010510422517748121612) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 100064484245558) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 9371765739143089799212) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 1130511268005314572) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 7010609502809062080526) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 126452763508814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104466222612640) (lf 1117012562409111598) (lf 104466222612640) (lf 104466222612640)) (node (lf 2056363) (lf 1022407286104293408) (lf 2056363) (lf 2056363)) (node (lf 3424597) (lf 6936714444521079078934) (lf 3424597) (lf 3424597)))) (node (node (node (lf 122887) (lf 11543085061) (lf 7969849211738563002400) (lf 122887)) (node (lf 91277957943850287122169894) (lf 138550008840236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995510293) (lf 981886979388588090) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 1022435875420307518) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 100059182383109) (lf 8117423177522647384120) (lf 1812127763)) (node (lf 34638307581975) (lf 17046683726) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605909) (lf 1135024762163740756) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089087) (lf 6936651389728249266190) (lf 2089087) (lf 2089087))) (node (node (lf 119859250946186) (lf 1135007170581987382) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227824150620029082) (lf 9371972904725949218860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777095) (lf 1022424877082640398) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 8191029990041315360788) (lf 3522863) (lf 3522863))) (node (node (lf 127005875298467) (lf 126452763508820) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 98961281613876) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735143) (lf 846766896543399972) (lf 8523735143) (lf 8523735143)) (node (lf 3440987) (lf 8117396137233185439766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 638981) (lf 7231916400593078714404) (lf 335897)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 9372062984415078187066) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1022438076188426328) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645284720644) (lf 126452897726510) (lf 8191345264005464424508) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604047) (lf 8486529212276024311894) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 8117261024846317568014) (lf 3482023) (lf 3482023))) (node (node (lf 4228079631) (lf 1035930177937129530) (lf 4228079631) (lf 4228079631)) (node (lf 12685058221) (lf 1116992771199516718) (lf 12685058221) (lf 12685058221)) (node (lf 13282196222757233557544) (lf 1022421578950361108) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211577) (lf 7231952420594004721684) (lf 3211577) (lf 3211577))) (node (node (lf 7046897705) (lf 1117010364392734806) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 837769591886659638) (lf 4899528773) (lf 4899528773)) (node (lf 130857723297968) (lf 1130507971215212582) (lf 130857723297968) (lf 130857723297968)) (node (lf 3457383) (lf 8560289131788860375062) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10403029131) (lf 15436144742) (lf 8560280132286187012132) (lf 10403029131)) (node (lf 33538930286629) (lf 119858981978166) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1135032458745249868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 8191020978444014092300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870385950048390) (lf 98964972666932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511308765289750265880) (lf 94563637510188) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122060556402848) (lf 9372063007504822370404) (lf 122060556402848) (lf 122060556402848)) (node (lf 3277077) (lf 7010501416418004992014) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 125353251864652) (lf 11208532131) (lf 11208532131)) (node (lf 12819325111) (lf 5637783598) (lf 12819325111) (lf 12819325111)) (node (lf 909355) (lf 1022424877619511318) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 7231817313704694988822) (lf 3342661) (lf 3342661))) (node (node (lf 11611234467) (lf 1117018060974129252) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1026920777310126134) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007219) (lf 1130525564072607792) (lf 2007219) (lf 2007219)) (node (lf 3359091) (lf 8191147086930162090010) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3539315) (lf 8191183115727181119514) (lf 155659)) (node (lf 837764100167843978) (lf 1144039658604183652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124504285601103884) (lf 1135007169977679926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2056419) (lf 1022421581366280248) (lf 2056419) (lf 2056419))) (node (node (lf 13624270987) (lf 16912539772) (lf 8117396146029278461990) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 139650191573046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601361141784) (lf 1144052852273938508) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1121531563521802424) (lf 7010456379322219577356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893719) (lf 1035926879268028468) (lf 5972893719) (lf 5972893719)) (node (lf 136901614297269) (lf 6715425585324827770924) (lf 136901614297269) (lf 136901614297269)) (node (lf 811043) (lf 9372081032898448162936) (lf 811043) (lf 811043)) (node (lf 3473695) (lf 7305658328797149446158) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 138547391594572) (lf 1351717) (lf 1351717)) (node (lf 12819341497) (lf 139646433083438) (lf 12819341497) (lf 12819341497)) (node (lf 1958125) (lf 1130524462816133142) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 6493974572352735019030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 3359103) (lf 6789149504627947126816) (lf 1597603)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 9298276005921082507318) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1022435875286089788) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 1026915281966759980) (lf 8117450194722365145136) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 15435874380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 1135026961187029070) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389500989) (lf 5534689832924518449166) (lf 8389500989) (lf 8389500989))) (node (node (lf 14564139161) (lf 963870384875814966) (lf 14564139161) (lf 14564139161)) (node (lf 33539064422427) (lf 1135001672419475500) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229124) (lf 1130485979371716622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 7969849201842958352398) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 138547391594574) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1135043453861691438) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 1022420480244023328) (lf 7315693645) (lf 7315693645)) (node (lf 3424599) (lf 6789149499130388987926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 12080021509) (lf 8117459193125526880288) (lf 1237127)) (node (lf 26941189365777) (lf 622638) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 1026922976333430842) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 1022425980218163268) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 8926101550) (lf 8117540271112959230008) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 16643981396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16913244378) (lf 1144034160575987796) (lf 16913244378) (lf 16913244378)) (node (lf 1148555360443678942) (lf 8117243010447808053262) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228128795) (lf 102263507484730) (lf 4228128795) (lf 4228128795)) (node (lf 33539064504365) (lf 837768490630152238) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 1022438071222370318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309875) (lf 6493992585651732906004) (lf 3309875) (lf 3309875))) (node (node (lf 1035927981061849222) (lf 138546787287045) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15302434948) (lf 981883680853753908) (lf 15302434948) (lf 15302434948)) (node (lf 7449731119) (lf 882795695173042212) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 8560136009401529499670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 1106004) (lf 7969822192339821985828) (lf 1253511)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 117653516222540) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147497) (lf 1044959922884509788) (lf 8121147497) (lf 8121147497))) (node (node (lf 98966046916740) (lf 138547525812270) (lf 8191327254005001420868) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 138553766936676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790294) (lf 9372062999808240975958) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 6789122473134578204686) (lf 3211529) (lf 3211529))) (node (node (lf 6375858199) (lf 1144016568994218042) (lf 6375858199) (lf 6375858199)) (node (lf 1564735) (lf 102260219002926) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 1022439171136667668) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 8191210134026410508308) (lf 3359035) (lf 3359035))) (node (node (lf 11879653541) (lf 1026940570734198874) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9150422830154240180278) (lf 7047159881) (lf 7047159881)) (node (lf 974947) (lf 1022438072832983078) (lf 974947) (lf 974947)) (node (lf 3260777) (lf 7305631313796454940698) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 8191201130125690634266) (lf 1204357)) (node (lf 33538393350181) (lf 1135033558861054054) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920488879339946054) (lf 8486466144289054965814) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1859763) (lf 1022435875017654328) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 94566925844524) (lf 8560136018197622521894) (lf 1155085)) (node (lf 101716973740197) (lf 117660227125306) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711884953) (lf 126450682986574) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6493974566855176880140) (lf 2056315) (lf 2056315))) (node (node (lf 3825475609) (lf 1135006071070359604) (lf 3825475609) (lf 3825475609)) (node (lf 136901614297257) (lf 9150395803058917769260) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859747) (lf 1022399588180606988) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8117360104038119899150) (lf 3244321) (lf 3244321))) (node (node (lf 88255274378863047984037892) (lf 139646433067015) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819308705) (lf 138546787287086) (lf 12819308705) (lf 12819308705)) (node (lf 1941675) (lf 1022405086678351898) (lf 1941675) (lf 1941675)) (node (lf 3490125) (lf 7231844335302459260950) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 3473791) (lf 7010591498306157215776) (lf 172037)) (node (lf 8707709974640019669132) (lf 11543363628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 102260219150394) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 999902478013808700) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288473613) (lf 1116987274514333740) (lf 8191327243009885143088) (lf 3288473613)) (node (lf 1499191) (lf 688206) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1135033558256894030) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 8117234003248553295886) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738707987) (lf 1026920779524898870) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 1144008871808450604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074083391570215076) (lf 1022408384407977998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 8117450176030667472910) (lf 3375405) (lf 3375405))) (node (node (lf 88858040197222780681601030) (lf 117656804573268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 8043600170231632674868) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 1022438072430329888) (lf 7315497005) (lf 7315497005)) (node (lf 3178841) (lf 8117315072439892623382) (lf 3178841) (lf 3178841)))) (node (node (node (lf 139269) (lf 12214902838) (lf 6936723459416915230756) (lf 139269)) (node (lf 11879686313) (lf 14630469678) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 9150548933142830039098) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 1044959921273897028) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 9060384814) (lf 8560280143281303289912) (lf 12013756563)) (node (lf 105015777091735) (lf 125358687682646) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 1135033558256894036) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 6493947546356924235790) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612439) (lf 963872583764852794) (lf 6375612439) (lf 6375612439)) (node (lf 1423171021246464044) (lf 1144013269854748718) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1908841) (lf 1022405086275698708) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 7010510426915794632724) (lf 3506485) (lf 3506485))) (node (node (lf 3825541159) (lf 139646903238740) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8412697181293080428596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958121) (lf 1022413883576811558) (lf 1958121) (lf 1958121)) (node (lf 3424613) (lf 8117450180428713984022) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384601) (lf 14630469639) (lf 8117414159328276348964) (lf 1384601)) (node (lf 12550824099) (lf 138550545711156) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 139646433132620) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032793) (lf 5903597691702104670220) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517546404981246148614) (lf 819754097153851444) (lf 8191345269503022563398) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 139653412798566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 9298194960918998990938) (lf 1827033) (lf 1827033)) (node (lf 3326217) (lf 7305631307199385174030) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613441822734) (lf 8926167116) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 4228341807) (lf 1116994970222805038) (lf 4228341807) (lf 4228341807)) (node (lf 893027) (lf 1022408384944848918) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 8191327227616722354196) (lf 3506491) (lf 3506491))) (node (node (lf 15637815465) (lf 1135026961187028997) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 100061195894838) (lf 6107521035) (lf 6107521035)) (node (lf 811059) (lf 846773493613166640) (lf 811059) (lf 811059)) (node (lf 3391851) (lf 8191093043734633545754) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8191210137324945391642) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1135043453861691397) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 8412697182392592056374) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 855787289937690684) (lf 8389599349) (lf 8389599349))) (node (node (lf 9463480452) (lf 819749699241558060) (lf 8191210143922015158310) (lf 9463480452)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133398278219) (lf 1026938369496236110) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007675) (lf 6936714439023520940044) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 837769595174993974) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 7896026213243641315372) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280644) (lf 1022413881831981068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359011) (lf 7305739393590442262542) (lf 3359011) (lf 3359011))) (node (node (lf 99517413531813) (lf 119852807864325) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685025441) (lf 1144031961552699438) (lf 12685025441) (lf 12685025441)) (node (lf 1958059) (lf 1022438072027676698) (lf 1958059) (lf 1958059)) (node (lf 3539279) (lf 8191075027137100775446) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1220741) (lf 100064484048903) (lf 8117414157129253093408) (lf 1220741)) (node (lf 34637904994319) (lf 125355869110316) (lf 34637904994319) (lf 34637904994319)) (node (lf 64327672078421) (lf 1144016568389828666) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982748852) (lf 1130531062436134972) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1812111379) (lf 1144008872278605868) (lf 8117414170323392626744) (lf 1812111379)) (node (lf 31339772698647) (lf 15435874382) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 981902372551442516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 6051207674188580175886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 102264984453258) (lf 1116992772072472630) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 1144008871808499756) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798918) (lf 846754801915494414) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 5903633724897170210836) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120685952352403462) (lf 125351037140997) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021443) (lf 7896044232040197341236) (lf 55531042021443) (lf 55531042021443)) (node (lf 16980484325) (lf 1044959918857977888) (lf 16980484325) (lf 16980484325)) (node (lf 3293529) (lf 8191147084731138834454) (lf 3293529) (lf 3293529)))) (node (node (node (lf 204817) (lf 622597) (lf 6789194542823244169252) (lf 204817)) (node (lf 3691421747) (lf 16912449582) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 9150566947541339553850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 1130524466037358662) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 125353251864622) (lf 8560172059089269456956) (lf 46732801155093)) (node (lf 135802102669463) (lf 139652339056726) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 9150566962934502342742) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 7231817309306648477710) (lf 3195139) (lf 3195139))) (node (node (lf 1812127759) (lf 1026922978548154426) (lf 1812127759) (lf 1812127759)) (node (lf 103916399665325) (lf 963870381587218478) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282128667113555558440) (lf 846758100450377748) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473719) (lf 6936768486617095995412) (lf 3473719) (lf 3473719))) (node (node (lf 7046766629) (lf 1026938371710943318) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 9372080995515052818484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709681) (lf 1022420480646676518) (lf 15906709681) (lf 15906709681)) (node (lf 3359079) (lf 8117540252421261557782) (lf 3359079) (lf 3359079)))) (node (node (node (lf 5033271307) (lf 15301927012) (lf 8117450188125295378468) (lf 5033271307)) (node (lf 31339638579221) (lf 12214452278) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 1026940568519524428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 6936615359831718608908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963853893275631750) (lf 98964972601396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 819749693805674540) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832836769) (lf 9150621013826612281444) (lf 14832836769) (lf 14832836769)) (node (lf 3293453) (lf 6125057700878335901710) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 119855693643852) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 119852807847982) (lf 69823216672815) (lf 69823216672815)) (node (lf 909411) (lf 1130506870629826582) (lf 909411) (lf 909411)) (node (lf 3547567) (lf 6789095455934860443670) (lf 3547567) (lf 3547567))) (node (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688581) (lf 100061195911222) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056437) (lf 1130512369932877872) (lf 2056437) (lf 2056437)) (node (lf 3539307) (lf 8191102050933888303130) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 8191345245313766752282) (lf 1335435)) (node (lf 97318390243469) (lf 1144052852273938437) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 8486529194683838267446) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 1130511271226540092) (lf 8389566565) (lf 8389566565))) (node (node (lf 9597698182) (lf 94566926155820) (lf 7010609521500759752752) (lf 9597698182)) (node (lf 134702591025301) (lf 688204) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 1144031961552699470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056379) (lf 7231871351402665394188) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 100064618463286) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 8043618180232095678508) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132901) (lf 1022438071088152588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 7969840194643703595022) (lf 3260709) (lf 3260709))) (node (node (lf 8412490009117514285188) (lf 126452897726542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 104466222547104) (lf 1135026961187029038) (lf 104466222547104) (lf 104466222547104)) (node (lf 1663147) (lf 1022408385615937568) (lf 1663147) (lf 1663147)) (node (lf 3473749) (lf 7010501420816051503126) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 11543814188) (lf 8117423164328507850784) (lf 188423)) (node (lf 91277957943850287122169870) (lf 139649520484396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1026922976333381690) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 1130522266477199422) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 100064484048942) (lf 8191210153817619808312) (lf 3422740499)) (node (lf 65425170161703) (lf 14362001492) (lf 65425170161703) (lf 65425170161703)) (node (lf 68725718605901) (lf 1144031961552699476) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523604031) (lf 7010438366023221690382) (lf 8523604031) (lf 8523604031))) (node (node (lf 981886983751221386) (lf 1135007170716205110) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 9298194935630231552044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407277777063) (lf 1022425976594284558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211569) (lf 8191048004439824875540) (lf 3211569) (lf 3211569))) (node (node (lf 819747502366670982) (lf 126452897726548) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115941660810297348) (lf 981883680853688372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927759) (lf 1022420480512458788) (lf 7449927759) (lf 7449927759)) (node (lf 3473755) (lf 8191183113528157863958) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 1089614) (lf 8117360116132747804708) (lf 598041)) (node (lf 92484965266054652776169490) (lf 12080218164) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748167) (lf 9372080998813587701818) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 1022439175700070488) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 136348368306222) (lf 8191327250706466537534) (lf 99516071190675)) (node (lf 135802505322663) (lf 138553095848026) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070935) (lf 9150611998930776129622) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 8191048001141289992206) (lf 3514795) (lf 3514795))) (node (node (lf 6375563279) (lf 1116994971095728186) (lf 6375563279) (lf 6375563279)) (node (lf 16980091061) (lf 1135007169977434158) (lf 16980091061) (lf 16980091061)) (node (lf 15638257893) (lf 1022424877485293588) (lf 15638257893) (lf 15638257893)) (node (lf 3227961) (lf 7969822183543728963604) (lf 3227961) (lf 3227961))) (node (node (lf 11342766245) (lf 1135024762163740677) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 7896044233139708969014) (lf 5973286983) (lf 5973286983)) (node (lf 974965) (lf 1022424878693253158) (lf 974965) (lf 974965)) (node (lf 3506535) (lf 6789122479731647971354) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11476770955) (lf 16643981317) (lf 7010555472807673069606) (lf 11476770955)) (node (lf 33538930286613) (lf 125356540198966) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1144039658134208588) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 5903633720499123699724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 963864884029014060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859683) (lf 9372081021903331885156) (lf 1859683) (lf 1859683)) (node (lf 3293461) (lf 7231862345302922264590) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 125353386082380) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 117653516173358) (lf 17114325179) (lf 17114325179)) (node (lf 811083) (lf 1022425977131155478) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 7305604289999667413014) (lf 3162439) (lf 3162439))) (node (node (lf 12550774955) (lf 1135032458745249797) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601153092) (lf 1116992771199713334) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056439) (lf 1044959919931719728) (lf 2056439) (lf 2056439)) (node (lf 3391859) (lf 6936804518712649908250) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 8560117997202043240474) (lf 286739)) (node (lf 1417261) (lf 1144039658738401380) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 1144014369366638646) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056403) (lf 1130507972423172152) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 17046741118) (lf 7010609516003201613862) (lf 11476885643)) (node (lf 93091568007182266614972436) (lf 12482871354) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711885015) (lf 117653516222542) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 8117261023746805940236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214797333) (lf 1035926879402246196) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 6862999537914772619308) (lf 12416639145) (lf 12416639145)) (node (lf 1876195) (lf 138001326563388) (lf 1876195) (lf 1876195)) (node (lf 3490079) (lf 8117315068041846112270) (lf 3490079) (lf 3490079))) (node (node (lf 55528894275619) (lf 138547525812300) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819341489) (lf 117653516222510) (lf 12819341489) (lf 12819341489)) (node (lf 1941731) (lf 1022439171270885398) (lf 1941731) (lf 1941731)) (node (lf 3375437) (lf 6789122477532624715798) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7010510433512864399392) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 9372062982216054931510) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 1130522266342981692) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731791) (lf 1026915279751708679) (lf 8117459201921619902512) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 16643981388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 1144034160575987790) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389369917) (lf 5903624714399380570126) (lf 8389369917) (lf 8389369917))) (node (node (lf 7969822190145161576596) (lf 981884783251111990) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576115755) (lf 1144008871808434220) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003074085041039229092) (lf 1022401787338113038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 8117423154432903200782) (lf 3260711) (lf 3260711))) (node (node (lf 56628003282983) (lf 138547525812302) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 1144050653250650158) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 1022424878290599968) (lf 7315693613) (lf 7315693613)) (node (lf 3473751) (lf 7010510428015306260502) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 12080685108) (lf 8117540257918819696672) (lf 1368199)) (node (lf 11215841098488869093392) (lf 639022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1116994970223018042) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1022435875822960708) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 9060335662) (lf 8191327247407931654200) (lf 10403111059)) (node (lf 105015777091763) (lf 16912449620) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 1117018059967332436) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 8191029986742780477454) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375612443) (lf 102263507501114) (lf 6375612443) (lf 6375612443)) (node (lf 68723570860085) (lf 98961684070446) (lf 68723570860085) (lf 68723570860085)) (node (lf 8781695141208057757862) (lf 1022439170734014478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 6936714443421567451156) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 138547391594580) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1026919677798547508) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 1130511269615927332) (lf 1958119) (lf 1958119)) (node (lf 3514795) (lf 7969849206241004863510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 14362402902) (lf 8117396144929766834212) (lf 1384583)) (node (lf 12550856883) (lf 125356405981236) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 119852807913548) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147481) (lf 1044957166320771166) (lf 8121147481) (lf 8121147481))) (node (node (lf 98966248267908) (lf 139646432821253) (lf 8560262135479863541828) (lf 98966248267908)) (node (lf 9076653869361651925142) (lf 139653278580836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087321) (lf 8486529214475047567450) (lf 14967087321) (lf 14967087321)) (node (lf 3227913) (lf 6936696425724523053070) (lf 3227913) (lf 3227913))) (node (node (lf 6375858191) (lf 8926117964) (lf 6375858191) (lf 6375858191)) (node (lf 34638576148527) (lf 963872580610506798) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241449) (lf 1044959918052671508) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803))) (node (node (lf 12416524453) (lf 1026940570868416602) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 9297996782744185028662) (lf 5302231115) (lf 5302231115)) (node (lf 974931) (lf 1130524463889874982) (lf 974931) (lf 974931)) (node (lf 3309929) (lf 7969714100451206758426) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7305766421785276301338) (lf 1335429)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879339945998) (lf 9150548930943806783542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1728691) (lf 1022438074040942648) (lf 1728691) (lf 1728691))) (node (node (lf 9887652990688889487364) (lf 810742499852582956) (lf 7231979452087373643814) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006220952) (lf 138546787287118) (lf 136354006220952) (lf 136354006220952)) (node (lf 1024123) (lf 8117288045344570212364) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 1135006071204577332) (lf 5972959257) (lf 5972959257)) (node (lf 136901614297241) (lf 9371756731943835041836) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 1022401787203895308) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 8191147080333092323342) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414891845003001860) (lf 139647037456460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819243169) (lf 139646433132590) (lf 12819243169) (lf 12819243169)) (node (lf 1958115) (lf 846761398985261082) (lf 1958115) (lf 1958115)) (node (lf 3440975) (lf 7305631311597431685142) (lf 3440975) (lf 3440975)))) (node (node (node (lf 303109) (lf 3506559) (lf 8117396142730743578656) (lf 303109)) (node (lf 8707709976289488437388) (lf 11543412780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995625029) (lf 963872580610654266) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 1130525564877914172) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288604689) (lf 1135001673023848492) (lf 8191345257408394657840) (lf 3288604689)) (node (lf 31339772796967) (lf 14362001486) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 1135043453861691470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 8191020979543525720078) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50031738707979) (lf 1026920779659116598) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 981879282807242796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 8191237152325639897102) (lf 3440941) (lf 3440941))) (node (node (lf 88859811084653856798556166) (lf 119852807913477) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 9150404814656219037748) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 1130524463487221792) (lf 1941733) (lf 1941733)) (node (lf 3211609) (lf 8191102048734865047574) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204805) (lf 12214919222) (lf 7010510435711887654948) (lf 204805)) (node (lf 1450157) (lf 15301640238) (lf 1450157) (lf 1450157)) (node (lf 52232641470535) (lf 9298122885732774887482) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1044942873944719428) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 117653515911173) (lf 8560289150480558047288) (lf 14161240211)) (node (lf 135802505339063) (lf 126458199326806) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1144040757645852756) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523849849) (lf 6789095451536813932558) (lf 8523849849) (lf 8523849849))) (node (node (lf 4228128783) (lf 963872583899070522) (lf 4228128783) (lf 4228128783)) (node (lf 12685107381) (lf 100060658843694) (lf 12685107381) (lf 12685107381)) (node (lf 66527500755045) (lf 1022407285298987028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 7231871355800711905300) (lf 3522869) (lf 3522869))) (node (node (lf 7046766631) (lf 139647037456468) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768159698950) (lf 9371972909123995729972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927409) (lf 1130500274633703462) (lf 16040927409) (lf 16040927409)) (node (lf 3457381) (lf 8191237156723686408214) (lf 3457381) (lf 3457381)))) (node (node (node (lf 92369178378372) (lf 14630838362) (lf 8117423166527531106340) (lf 92369178378372)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1035945568885194828) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 6051171644292049518604) (lf 8121032761) (lf 8121032761))) (node (node (lf 118207768879251) (lf 837768495663366196) (lf 8191345279398627213400) (lf 118207768879251)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (node (lf 14967054497) (lf 9371981937213971415130) (lf 14967054497) (lf 14967054497)) (node (lf 3195149) (lf 7969714093854136991758) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 9060384844) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1135009369000722478) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007725) (lf 1130494776001740822) (lf 1007725) (lf 1007725)) (node (lf 3522875) (lf 8191345242015231868948) (lf 3522875) (lf 3522875))) (node (node (lf 15637881001) (lf 1135026961791287386) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 981884780365316150) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 1130506872374657072) (lf 679987) (lf 679987)) (node (lf 3441003) (lf 6494001596149522546714) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 8117540254620284813338) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1135043454465704056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 8486484158687564480566) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 1130507972691607612) (lf 8121131109) (lf 8121131109))) (node (node (lf 11543879812) (lf 837764097616855084) (lf 6936804530807277813808) (lf 11543879812)) (node (lf 134702859493557) (lf 138550948364346) (lf 134702859493557) (lf 134702859493557)) (node (lf 50033349713947) (lf 1035945568885194830) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 837769595309211702) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280873) (lf 8043600165833586163756) (lf 136901614280873) (lf 136901614280873)) (node (lf 107598678076773038304280612) (lf 846753702403866636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522851) (lf 8117396132835138928654) (lf 3522851) (lf 3522851))) (node (node (lf 125905692598437) (lf 125351037091845) (lf 125905692598437) (lf 125905692598437)) (node (lf 12416589985) (lf 1026940568519524398) (lf 12416589985) (lf 12416589985)) (node (lf 1859787) (lf 1130524463084568602) (lf 1859787) (lf 1859787)) (node (lf 3375445) (lf 6125057705276382412822) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1351813) (lf 117656804573189) (lf 8191201133424225517600) (lf 1351813)) (node (lf 61026184060943) (lf 126455380754476) (lf 61026184060943) (lf 61026184060943)) (node (lf 51133264076821) (lf 102260219166778) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 1022424880303865918) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1144008872412823596) (lf 8191201146618365050936) (lf 3422724115)) (node (lf 34638307680279) (lf 16643981390) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810525) (lf 1026938369496236116) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 6493929531958414721038) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 119857170497674) (lf 1116992772206690358) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015911211163) (lf 8486466138791496826924) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563847118798886) (lf 1130506870092955662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 7969669061156398088212) (lf 3440943) (lf 3440943))) (node (node (lf 100616656707747) (lf 125353251864660) (lf 100616656707747) (lf 100616656707747)) (node (lf 46734412161093) (lf 8043618184630142189620) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 1022408385884373028) (lf 15906676909) (lf 15906676909)) (node (lf 3359067) (lf 6936804516513626652694) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 1089612) (lf 6936768495413189017636) (lf 335889)) (node (lf 3959857203) (lf 17046683694) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 9298140900131284402234) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 1022439174492110918) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182836929063844724740) (lf 125353386082350) (lf 8191327249606954909756) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 125358956118106) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 9298140915524447191126) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 7305604285601620901902) (lf 3227907) (lf 3227907))) (node (node (lf 4228079639) (lf 1026922978682372154) (lf 4228079639) (lf 4228079639)) (node (lf 139100906021045) (lf 981884780365135918) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807751456828358694338600) (lf 1022420479438716948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 8117360107336654782484) (lf 3522871) (lf 3522871))) (node (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 126458200121478) (lf 837769591349788726) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941681) (lf 1130506871703568422) (lf 1941681) (lf 1941681)) (node (lf 3408231) (lf 8191327228716233981974) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1812062219) (lf 15435874309) (lf 8560172045895129923620) (lf 1812062219)) (node (lf 33538661834773) (lf 12214501430) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076770979996205891734) (lf 1035947767908483148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 8117206980551277395980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7896026202252887867526) (lf 98964972617780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 837764092583591980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810593) (lf 9298194966416557129828) (lf 1810593) (lf 1810593)) (node (lf 3162383) (lf 6789140487533087719438) (lf 3162383) (lf 3162383))) (node (node (lf 3422904355) (lf 119855827861580) (lf 3422904355) (lf 3422904355)) (node (lf 8523341879) (lf 125351037075502) (lf 8523341879) (lf 8523341879)) (node (lf 1007727) (lf 855766399216762902) (lf 1007727) (lf 1007727)) (node (lf 3195205) (lf 6936669408524805292054) (lf 3195205) (lf 3195205))) (node (node (lf 3154468899) (lf 1035953267681312868) (lf 3154468899) (lf 3154468899)) (node (lf 42336231399437) (lf 963870381587415094) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1022435874480783408) (lf 2007267) (lf 2007267)) (node (lf 3285391) (lf 7010555466210603302938) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 8560289133987883630618) (lf 1597579)) (node (lf 130304007577765) (lf 1144052852743716988) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 9371972910223507357750) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 891816086956720188) (lf 8389566549) (lf 8389566549))) (node (node (lf 9597698182) (lf 963864884028997637) (lf 8117414165925346115632) (lf 9597698182)) (node (lf 103915996881045) (lf 14362001484) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584816600607743361050) (lf 1026940568519524430) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 8191183108030599725068) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 100061195714565) (lf 14563877013) (lf 14563877013)) (node (lf 9150418326558640242840) (lf 9150422824656682041388) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134705812644005) (lf 1022439170599796748) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 8117414147233648443406) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 136348368306254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 104465954111648) (lf 1144034160575987758) (lf 104465954111648) (lf 104465954111648)) (node (lf 9224444023323630321834) (lf 1022413883174158368) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490133) (lf 8117306065240637866006) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 11543830572) (lf 8191210140623480274976) (lf 319495)) (node (lf 91277957943850287122137102) (lf 12080021550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 1116994970222968890) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 100064618266670) (lf 7969876246530466807864) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 14630469716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556749) (lf 1026940568519524436) (lf 68725718556749) (lf 68725718556749)) (node (lf 69826975227999) (lf 7231799294908138962958) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981886983751221386) (lf 1144014369836744758) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 9371981911925203976236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608413863) (lf 1130512367651176462) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 7969714097152671875092) (lf 3244337) (lf 3244337))) (node (node (lf 1035920284480454790) (lf 136347495596037) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13222035588) (lf 98961684283444) (lf 13222035588) (lf 13222035588)) (node (lf 7449927727) (lf 1130506871569350692) (lf 7449927727) (lf 7449927727)) (node (lf 3490139) (lf 7010609507207108591638) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 1105998) (lf 6936804524210208047140) (lf 598057)) (node (lf 12282405043) (lf 12080234548) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 126450682937420) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 1044959922616074328) (lf 16577650871) (lf 16577650871))) (node (node (lf 810731505810817156) (lf 136348502523950) (lf 8191345265104976052286) (lf 810731505810817156)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587355) (lf 9150621006130030886998) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 6051252710184853962766) (lf 3547567) (lf 3547567))) (node (node (lf 6375858203) (lf 1135009369605242938) (lf 6375858203) (lf 6375858203)) (node (lf 16980091053) (lf 1144014369366392878) (lf 16980091053) (lf 16980091053)) (node (lf 136904835916005) (lf 1130511268542185492) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277113) (lf 8117396136133673811988) (lf 3277113) (lf 3277113))) (node (node (lf 11879653543) (lf 1135024762902249558) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 8043618185729653817398) (lf 7047028807) (lf 7047028807)) (node (lf 958563) (lf 1022425978204897318) (lf 958563) (lf 958563)) (node (lf 3539303) (lf 6936696432321592819738) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13624254603) (lf 16644087928) (lf 8117360117232259432486) (lf 13624254603)) (node (lf 31339638464533) (lf 126456051843126) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1135033558256894028) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 6124994649384040972300) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 981879282806931500) (lf 12416639157) (lf 12416639157)) (node (lf 827491) (lf 9298276032309361573990) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 7305649321597894688782) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 126452763508812) (lf 12013838499) (lf 12013838499)) (node (lf 17114325175) (lf 119852807864366) (lf 17114325175) (lf 17114325175)) (node (lf 811051) (lf 1130512368188047382) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 7969687076654419230742) (lf 3211591) (lf 3211591))) (node (node (lf 11611234443) (lf 1135032459349426276) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 1135007169977630774) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023651) (lf 846777891659677752) (lf 2023651) (lf 2023651)) (node (lf 3424627) (lf 7010591495007622332442) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p29956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4037801712af07ac18a824f0335240e71a8dd70a66388246bc5911372235c0f585690bb5235e4dc8db313ce235c4eb86990d3a240c8a491ff071647ec1b78e1691af26e46d989e70b221a742ed85610cfe481c46b8903862a240c89a8955068e2402481c957068e240a46bc30b228e375c64a89f7125e06ac46b4c959c4e44d48b480391ab2387421c89b6937348044f38db30bea17f434185690d0a32544dc89d793fe28048f849b98d361a6490191fb090e26e425d8e2b09ce38bc26589d713aa01ba64ac9e71b6632540b783a0a40f27fc903520193ce36cc2fa85fd0d0615a4904920124170d1c57252098d3a255c4aa806ea40318242fa8a6724020a92903ca0100dd480601a887500dd47e62fe85f50d0204943414db393ce36ca6f8c5d9074136ce18e85fd0bea1a0c34285d902460e8264ac5f50bfa1a0c2b486850d361a648fd89e5090e13e42768c951b65279e2fa85fd1be21a0c2b4868523f22b944f38699091a47ea4f3c5f50bfa1a0c2b486850d36123424384ed09e6279464a8e63097648024f2c9e713ca01ba64ac4cb099e32528a0c4bd02564502901c9e713ca47c24dcc9b9136e47c28ffc8d711aa47c28a4c95712aa47c26f8d1f915ca47fc0f78561063a1a6c346869d070a0e441859207229237c44f2895513ea24b446a836b03f206ac90152078d3247ea6e7cd2f1b9e08d46ed52038c8216ec4bd89990b520fa439d4df180de480c02188d71a7337c46ed82331a7148168858750a4071a6418e91fb0d3a44d44ab836f11ad1ba603086e90f65480665f84bd18d147fe2c891fd8722176a8fdca05140e01ba8fcc5fd0b2217d42b285db23ef0e4434151f5834a0ba2664c4b9199104ee34d869d027304e409d51f3890e11d209cc01b027147c6128806ea3df07d41a4832ca3db0cb48f484a0a3d71a4c12d812b221e126c8f4c76f0eea1f028f3c6990caa172c36351d38c96474a8e3d1c70d8d1e9640787a4a3cb1f1c3c951e3824a07ac03751e18eea1dba8efc75523bb1fe43ed518f8b06463c3b5518b8d2a0dac8c551db8d2a096c1b48328a3b3449440b51d7a33e167a8cbc501232d47562cb860b0965474e07582c4a3a30f2429a51cf8b621ad28e6c69d04ce0dec1a050f78d3a43d419f90f704da09bc8d4511d8d3a1adc35c85fb2239472e3748060a1eb1a742ce8201040643d23aec8070eb91d863e28760a393107c22a44798d3a172423c51c78c060ce28e2c7f10b05470e2e486c4a383130c35b85f90959469634e860f04da09bc8d284b4a37f10dc86e4bc98d3a12bc30783409033187c5e446d98db220628dcd1b90f491ede41387b6a37b1724365517780c245dc17e51bb818e03ea23cc37d0d9511ce23c860108e546e6407882aa36f140429c51b58cae1b128d9c1e303ba149a8d8c5090a1a06fa8d7c17306120e6a3f5c7b70fd612642f585828dc31b843f58582a35b1aac3dfc583102e209c3f546dd8dba1efa8d5c81b0f7146a61f891a4a34f022409891a587de009a891d1230f71468e0118136819f02241d780cf004d46868cc882aa33f142c28680268f171fe43c54767883212e424c473b8a02160c3f686d90e6a1f5c41482410a72102c36046db8a021d9c3b586d90db61cd43eb87f1048214e420485828dbf1b7c39d519d8a6e466e39b9199901e1f62880d1010b05465e1e48538a32b1f6c3fc87a6a3271b048be823aa323160c3de918f8ff21fc28c6c24f044d462e12d8328a31307e412d8330a30f04640795185882e114a8c1c7b7104e205a8c0c7f90e7145fe34881f906de0904360917d8e721fe4416517b808e06f206fc033018a037a8bcc2fb00c245de3af86e98fee1ba229ec0470a7a06fa155c03703ba05ec0cf42a1854217ec15551758df220543855173884212ba062c0c5018618428b8c261067145be079865f01e945b612f82e6a2d700d431680e6a2d300d408e806e8a8314242a0859ea2cf05ec0ce819b0c660a928b2c17b0339458e0f4856aa2c3011c0fd81bea2bf1a740fe859ea2bb011c0f0806ea2b7030406f515983ae0bda8abc135026e0cdc255859ea2ab030408e80dea2a7205439e5151809201ba8a7c0c10532037a8a6c3330269024e01980928e37205438d5147808e451a8a5c1dd229542761c68397072642728a5c04702f607028a4c04703c2451e0e0800f00dd451602381df03851df6409877ca2870cc40b6876710361c0a8a0c68f227a127419587b70bc644fe37088170d5544f634787650eda1b8436e88170f7e126c24e85e10ae21aaa89dc36d013205a289cc1fd045a0cfc03d8094a26f1a5c2da862f0d6944d618d831d00dd44ce348864506ee1b02898d12f0d56205c37087650ff60ca42bf85f0a25f15b42b985f1065244b63ff880f0ed144ae05f80e4a2531e342c186dd0fe5449e210869b096a0fbc1e95125904e1d92891c6d9105110a621484b4a2431a740fe83510679447e2dc835f0455441e27f86250b4e441a88ec58d0671446e13082a8a233141c29251178cbe184288ac1852227090c10a511187ce160a887c12b06614436414910b90361d9a884c2570651441e0c48518a20b04ac0fc849b0bde0cc2881c5831052440640d87eca1ff1a4c20c84bb093143f6349812b065943ee4138824a1f31b7441750f78966183c19f50f5896610a62138429004d) (ReplayFast.packedGroup 6 0xa2421d86aa8a7319140058063013a0d946ba8037111a223c45485c3035637d429c889d91ae227229cc25509fe207c40e87f9101e1f6c3a985390a6e0afc1e3854d0a2609fc49248d78c3a168c34786ab097e226a0d3c037006637bc006806900c603cc005809d00d6003c0de80350052004401c892d106a23b445e889312620d2c0c48df5034e246c1e980991df23bf475a8eff1d520e241c280ff07b6235c8bc8ef69c17058c3604dfb801a01a403180f300160274035800f037a00dc4748911140a24fc45a8a11069606240d58df49aeb14246ba4df5a09a3e5c77a8389029240826f7c24f03fa08a26f4c6530616099c1bd895b05ce46c40df85610b8e1a242a1846307a13786326894e9bb713fc3e4872d0a2e08542a682430bb5375e82f8f9b056a41326e7c74b1b8f1fe43984dc187d643fa09fc90511de003400580630022137c27088ff027e0f5447e88f7025602641e48ed69b7f07e48844d7f81d60f247d54d758ac2193c3f54d71848608ea6b7c5611a93171c2ed4d3f8b4613fc310868f11d2258c0fc825706521d9441387c90e8e205c69cc51905121aac21d89cc9a6f107c265849a8f231fe43c84d2f8b4613fc310868f12c634bc47481f904ae0ca43b288270f92205c28a86ab07ea262a697c96311d207e412b83290b7e463a346c035006e1a32468c62d11a1349634a81f906ce0ca268dc283192b1f3c3fc874a975308543e6880f0e5d27be29b89e7065127468c0876a937344b42f848d1806a00dc12f88d0847f16fc32481ab233a08fa4d2c1891b7926160e48dea92b70c2c1bd82e491af235c01980371cde02ac76f48d7806600dc46b494f8b921b1a492c03500723d3c7b385331ed523c601980370bb6165411448d7814e0294745440983e6169c0c484089157062482647eb8b8e15123ecc651090e1a02204c6410b821a441ba81ab1dea414c204873a8c130c2c32986828a4b141c292459b8fb2203c3c745258c56159429243c1878200cc01b88ab11ae166c2ec82290c111a3618a82a68c13158427f869b0d321a3434e87eb0b4a18244f78a1f12be283445783e903ea16ec2c187f10ff21ef44d289c7099e1d9a304c5a50a9a13fc34d86990d1a1a7430e860911e1245e3fc87ce8fd713fc4c5897f128a261444d89750b7607d42d1861d0692259c47884cf07d612ec89f87ea91e3252c44e896d139a26ec4d8834903ea16ec1f484bd2359234618582a68c1318742d18035006600dc01c84ff0d1a18242fa83bb097e145468d8d5f1b8e1f34407881d0d560d0c10982810552223a461c5bb0a691b9e40386e700c122c63e6880f1039226608b806e91230c3c03747fd90361ff42f843c191ae0f0445585610ad2143c2fe859b0d3a17d42ec88b10d0a325400b83150616067c4618385044e2ea44488899069623c2448c34706922242461c04700861a74461895b11b624cc1b38d389187181c02285fd009211dc02386990d3a234448b88eb118622fc1b58924922f011c0218607008a17f4024847711a21a6434e8dcf0356250448b836f124b38f44e88e3891a3011c34c869d13c2253c49289b911a12ea630380450bfa012423b80470086389c69b8dd71bde38845d48d74992b17f42fa91350d092ea6119844d11a11be640a86f893a3010c022844d079235c46928d6f0466231a4d3cc9502e11bbe37791530495264e5878961868e2c82487c70d02e122c633f85d90ad212342768487120645440228043121e22c46b88d891a4a35fc119840b118d22c602188b11a7e25846a448b1921e01142fe8609008e0ba44c989611c2222c46fd496188a225824c9c0450bfa182402382e91bea22c470549618d361a644c989e1099e2742487c047008601146978d6f1bc237a4228840b132522c615a8233117d0f06455856911ae22c41e0473f8eba1cfa1e0c5fd0bea1a1434c869b0782240e246806e878327c41e08a20916322c418586990d3a240c4878c5d06ea2dba487c36b06ce2ea2481c6990d3a2f9c4818c28916322ac4d385610ad2235c287859b062a0c7418588b1226a457400b8a0f127a067c472822703560e146ed48b18a1e068c037869d12c222c44878345031236fc1c28dc09c2f20ac6f3c80f0ea536ce3128d59901e1ffc2f847b1900e1ec237bc8130ded32563d888070e1926e61b789b893cf47743b549a78bb222aa4abc64708a6465429a490d902a1bba481c36f16b922ae46b86050bfa164434e85f50bb61a0c8fc81eb11562434037915d009225842a28a0f062a0e44127890f12060d1445843c18032143c27684f3130e0f044d38957139124362fa85fd121a1a0a4abc3bb099e12e4874490d8d3a257c18a8391049e24344f38345115d22ae2fa85fd0d061a744558037062a0e44185824f0716279c4eb895711de225c0c48dc093cf00dc01c8e351b7e144c70e49578d3a255c4eb88c106ea24524ebc349068e223a4abc6990d3a241e45a834912c522ae2fa85fd0d0607ac8fc86810d3218142c8869d00de457400b80490a8a0c541c8830b049e0e2c4ab88ab1206241c4eb894112ca0d9c47549d78d4e1af44eb84f31bcd275e02489d70a6613cc72a49d789da39a2483ce431bb614cc71c48ab92b6284c4838933115606241a3836b20d126e60d58dda91af18142fe85910bea36cc46b85650bb61494341852703d6)) (q (ReplayFast.packedGroup 6 0x105424a842f098e12b44d84409806600dc0358409111a22f412782290ca60c2c6b79161073e0b942fd84f90d0910260d3840906da378436dc37912c510262d184ff0c4237840d3868f006600dc39c889d0b86093c47882290a9a07c42048dbf0eca1dac41387f90f92205c3f885150d56160c1fa8407123110260d384071229028644183c1034e23ec34780390a4a018c007806b06ca1cc415681bd1aea028445c890111de24142d181f904b60ca40d586490b7e1b6c47b40a180c601ac00783c11106069c47d8731055a06f46ba83650d1e00e4292891b0b56028446a895513ea07cc6df81ab0c9216fc36d89988143220c1e081a711f61cc448d825506ca1a3c0c480a10f9e2302050c3c11106069c47d87311236062427f800f001616ac310806300d60ab40de8d7506ca1a3c008803703e6251c6df8765104e1f2439688171bb6146410b86ab0b920fec05083d312fe259c204898a928f06241038d75110623ec01b895903560d8c826491b80c601ac00782ad037a35d41b281a70d1e00e4292891b11aa255445289f51b7e093c28081ab0c9216fc3b588f10ff215343ed8536923721042d184ff04aa1884031806b001e0ab40de8d7506ca069c3478033006e246c39c889d0c8a170c12788f1045215340f8873b1b7e1d943b58769104e1fe440787c9102e1fc43ff85150d56160c2f883f5085e25b239dc5c30c8a25644a2894703560f9c39d494d835614da48dc5a30c42018c035800f055a06f46ba8365034e1a3c32691c309c2137c4a68dbf0eca209c40b891b0d552536031801107aa0ab4006806901e625644a68947035635fa47dc033006e0d0c41a89d711de0d2c44b4835849e08ba398c1a711f6211c2d583650d1e00e429280290cc618843988915125a20d445e81f904ae36fc27f81890eca209c3e4872d0e8e145c28c821505060a240ec83e3048a249608491788e630d9434780390a4a1cc446a89550ea736fc3b28827102e1d4a398c3650d1e062439888c104ae1f3e0fa83290eca209c46b88ca8e63062427f80390a4a0d941bf89250c4216ac34785c303e62764355881f102e1fe441387cf0e621fc43b28519042e160c6df83f7128927660f9818909fe18842d5868f13b2095c6df8765104e1f2439688d70a32085c1fd896c93b3251425f894a924b28140c48d3e91f7069c47d884706ca069c44e884d06ca101a44ec68f007214944468897114a36fc3b28827102e2272203c30b034e00cc01b806b049e23c41148d6f03e216642ce916110821a3c01c85250b86101c4aa89f51b7e19043b787751062266426d86c0880f170c34784ff0b46101c4ac8dbf0ed61fe43f8897f2222266a203c5a30b8600342a686530c421a3c03480630022190420382e901ea2094308867907a611c426384dd0d82246c41486d90d5520962fc845f0d09101e32085a309fe170c310868f0bf6183c34284ed09e612b448d86ab103e205c3fc88270fb61fc43b288250a6a160c6df86c1080e251a48dc857097a21aa47dc8fb12220dfc47648fb86ca1ce41bf884c8e7300e42928a05116a093c4788d6f0a9a34bc50841a7834e14e631682610d19069e031806b001e00446f481bd1aea00dc0198def007214940d38de10a721ce447d834b1172244448283750356413c1098e9a91f700d401b888d116a223c45483750356413c1408f4c8e73018c035800f037a00cc01b8039107a1ce432288fb1172240448285c303e60dd427f81ab211e413c74d8513041e14dc8cd823a91f7018c035800f037a00d4019803711f623544fa83750356413c8438e9b1e9a083c13f907d0722420a47dc6450b56018c035800f037a01a4006800b03120274079837704aa188401b9069209e3bec7ce82b50506418447d83910466416247dc4ff0d1e1d2c3a787f90eea1f3c41188050a321aac2f8842f11951ce601b88e912222814508818903560dcc8274539806e00cc6f7806300d6003c0de800b125a23b449f88bd1126168c0c485c303e60d2c29c8215013a0de482782331df514e61a581890c3a168c27f868f0e5e1ccc40787750f9a208c3fa85190d56160c1fa8918834f018c035800f002201a46f481bd1aea00dc0198def0d1e00e4292800d0016198c1b2837d013a03cc6fd81a70c8a14e441e834b117224142e181f303561ce47cb8ef51d26058c10891928e7307cc2e1820d0426464c73f81631ce114e601c852500d6004400780631bd200dc0198def037a35d41be8dfb06ca1a3c29c88d5120222944fa81f304aa06ac39c875391f626da39cc5c30c8a207c40e88170ff2203c41387390ea620941208e0b058923ee2d586210d1e1aac25f897a8a7300e4292806b0022003c03180691bd200dc0198def037a35d41be8dfb0c8a0034079800b013a0d942d1861d0a72246c45c89050b8606ac6fa89d90ff2207c49288fa93b307cc27f803300721ce43ed823b0a6e083c2898e9c924b1a3c35584bf11e9246e322800b00c602741b2803704aa06246fa892511b2170c48d865113b203ac7cd8eb5070e08cc7cc491b8c3a168c27f868f1c3a246c41387fb104a17c43608415098e13647084e1d8c3a13fc34785f91376235c41387fb104a17c43608417098e38468f989d8924b06ac420491b89fe1f243a3851705061534177868291af18742d184ff0d1e1f243a388170a32) (ReplayFast.packedGroup 6 0x6ca06cc02d01b10f3602083cc879701041e543cf80820f3a29bc5010a6d1e6640d87988f97206c3e54717904e1c5a375c8270dd51f1e41387d48f43209c3d047278fee1c9a38ec7f70e391bce3fb86f28f031fdc3f247418fee1d023bac7f70f01002640380088e4b201c39241798eea05e23abc7750ead1d3e3ba874e8e671dd439947098eea1c223d4c7c70f511e7e3e3879e8f1b1f1c3c647078f8e1c1a3f9c7f923891f36407880c8e93203c3a4479b901e1e6a3bdc80f0f991dce3b9877a8fd31dcc3f447c58ee620ca3c2c7730f0909763e2825c8fcf1f143f347718f8a1dc23a1c7c50e851ca63e287288e3f1f1438f46d5902a1b523e1c8150f851dde40a87768da7204c369472190261c822f8c8050be11fbe40185f08e8b20042f847178ff617c22c1c7f50b051c563f985828ddb1fbc2c1425d8e8a09720bcc71702f11bae38a817880c31bb403046e58dd60182371c6e500c11b5e371806080131b5c00446d58daa0022046c3bb0b4a188c201808d045a061428c476f8ede1dd441886c09c43134c1b8812b065617bc348832d0b0217a42bd86c11c3b20a43dcc81b0f721282194c69506510cc634a833086571a54195432f8d2a0cba355c68f0d551b0634886c0893b1a4c24e44a18d26128224cc6930931126e349849a893f1a4c24f451789fe145a28cc4ff0a3123be02488ee9c2301148c34de18d3237824a7c699129d1a36316868c8fd714243f543c18d2e0f02705c699237937ee34b91ce9beb1a648e14de98d3246d26edc04522dd14f60ef853c9aff07748bd4d3f8a0e46ca69cc045237534be34d917297471a748b849ef83ba45924ecc03522a926c601a915a837f011c0df41c1808e07020e2c04703890f6602483d887a701241e943d180920f421ebc04907ad1b2634c86c88d8f1a6436346cb8d321b2a362c6990d891b3634c86cc8387011c0e1419d806e0672258c69b096112be34d84ae86831a741a044b58d3612d2256c69b095912ce34d84b28d6f1a5c35b4095806602520c1c50d03050ec628583b081cb00d407240e1806a03822a5c5090a95266601a912a81eb011407a40f7808a03da07dc04501f503e602280f892ff010c051409f8086027a04bc033012d038e01a80e281e7011407940e7806a039a293c5070a4d14ae283852a8a9314242a445478a12151a2a2c5090a89150e2848542833700dc0cd41a3806e068a0cfc037033d068601b81a0877f00e41df43c380720f0a1e2c03907890ce634e833886771a7419d433d8d3a0cf219fc69d067d14a628385288a5b141c29646b98d2e1ae235ac6970d691ace34b86b291b3010c46c489d8d1e22723e7c68f0f9d005e01b80168a4b16bc292496d8d3647524b3c047236125661a4894d825644f487e494786f2136418746d38da600224a2c9d10481027604e8083010a167a1eac4df02710eb61ea850b075a184248dc5990406080430889058846109401348fb89be0fca47bc5bb0a6d1e4e34885c1081e1b0487c879291df0eac1e948d9810a027a44ec6930d2a315a3ffc5c309b60264899917d04811fc626d84d919351fb631585650d011f6e2d3818904291f3e349869119e51a2e3458765809211ca187c5bf0c821b02186c30f06191d4e87990790a2643a239dc5c30b762e8a345c65108e611d41d683d28d131a242f9868a834f069c55447398232045c342430d861a01ba398c6530ad20c34341401780ce005c0cf44959dd63e340aa8fe288133fa47c981551de106f60098015026d069e56384b915b9028618a82a080c7220c01c8525006a018c007803700d60f040d380a10c5a0c5434688d10542094c30181bd06860d6c3418d750a9a12541b28de10db6102439888bd06d623a2398c36f06ce24fa36dc893111a0d9c44b44958d1e101c20481f506521dac3fc87db1082125449689f5085f1404217449589fe213443c842f8b7e19244a644098b561a3c4aa88c1122a256427f861d03e606ac2df86490a6e1f543eb882710361f2440b87ed0e621452203c8a91126223444b85010b7e19240d581f913dd028642383c10142378444181a711f61a3c01c8525080e102446a8955140a0dbc3a9440991060f040d388fb0142101c6f08063001e01ac0c4842f055a06f424a88c111d20dac2044495892a07cc6ba81890b5618843478037209e06ac508895923161d944ec913e885f0f0444181a711f6028420381891bc210bc46088e906e210261038408885f062444185ab040e0f046f088fb03e610bc36d825706de24fc1858739042a090c1b183988e7313fc310868f0e5e1ccc40787750f9a1d244118d388e631aac2c183f5128910be0c48883040e23ec204c03706c641a2203cde1034e1a3c01c8525081223544aa88a5140a093c478836f0b8635bc2a68dbf13ea1dac28086410ff21f6c29b81ab080e24b2204c6211bc2069c347803300c6003c01b806b09fe168c20482ad04aa06f46ba842f111a230447488d9049e23c4114836b0b7615340f883290eca1dac41387f90f92205c3f885150d56160c1fa88c4885f069c217849586ce0dd44b1442f80c601ac00782ad037a35d412a85a309fe18840d3868f006600dc39c889d0c8a170c12788f1045215340f8859d0e7636fc3b2876b0ed21dbc41387f9101e1dd43e488170fe21ffc41885150d56160c2f886c1096e))) (q (q (ReplayFast.packedGroup 6 0x16de0cc85b7044d202e3e5880a8fbf194c182916c8cf310bc0d587df0eae0b1233bc679023203d4708845f05ae19da961c56900c601ba33cc0c9019619de33c86770c214b0606292b6a57f08e40d652bd8196032430852a382324a8a95dc26d04020cfa95cc0d705ee1d8437e52b78236038295ac5d30b9a167a02fc05f00b6015c4d38480a567010401e8fd2835f06bc38c52b187be1b9a957c25f25090bae32c86c885c70bac30182e2a55b042c059844d01d94aae00c806ea55347743a241af8e4206ba953c0b301b14a9628f819e800b035c002808ea547118c07a52a18182038294fc2d50592184294ec52107854a6e05a80d8a53311ac1e8529780f6025294ac1b10e421c62949c71f0df94a462ec839e813701c404d451b8a360f0a947c079013d4a3630685ff05d14a2e03e8094a51307940cf528783ce0672942c65305c94a0e01c806e9abf00b40188d5ea503108423a527f883e105c661527d9ca2378c2998e5ea4f70b3407c52798dca1f9c2ad5277883e105c66252758c32186c5e55273920a11d2938c60f08e949be0ba818a843b08740ce526d9ace0a046e5526b8a9a1a223ffc1ab0ffd445e34e8267222d49a608f80e6a4cf0d4c91e81fd0bf60cfa932c4170e2d498e08a80f8a4c301ec09b525f86f249762e186c0a4b7055477452598e920a1292bc255239149561a99254a3ff187c8ff525584ce0dec19d51f9882e47e2827c61f209d494e2d2921ca4a30fa4201524f8b720d6435a52258ca64892926c0c701e9492e12a82c0a49303ac16052478cb20e0436352458b2a0d02921c1f921f949061ab86b4a47f099c30852258c5a489291ec5b924770d7c35a523984ce0dec19c52378312189428b52358b020cc2919d10b102917a62f486c0a4630d1c403517386a245ca917c6310d69209e1be83532326209c35a522d861618a4342522b8c763562914c63106ba1ad2913c36d03f22052912c3050d09488e2b986aaa44304ac197521f8832126a90ec3bb0a31486e1f585c5082548660d591d28be31d5c2f8521781320f9c12086df8dbe160a90ac91b067d484e2439206a42318cc88c51478c56451a907c57d0931473e31085ab239d483632686c8a41301e401352078ca247b2901c5c12265480632691eca3ff16a435551f981d647ce23f8454a3df16a482951ed8c5a0c5434251eb81d6477e1e4845aa3b7044c07951d78c9247560d5842f23a3477c15f51cf86961aaa8e4c5010c9235628e3c261067538be2e28e2ea38b07d41a491da847b02642e2823c9f8f05040a28fc6a38703ec69c80c90675470612d91d2a37b47a424e51bb81d647228dcc59d045546d6075864b239146ce1f580990b8a103a8d8c25b065546b608c80f891ef107c0fc88f6a33b07840e1519b8a9a149a413c5850b1a209a8c9c5f30bf61b1c2ca8338a31304cc098833723ad43b622690ec8e7f1cfc125518784c20a928c1c333027145fe7eb81491e6145f608a80f2a2f3105c21e517383fa0ce28b8c083013d45be0fe9164a2cf01f404951478c9e451a8b2c34f17450ea61d483bea2b719542e586c4a2ab189c6ac5153a37211528a7c9170a29114e1e38452a29b0eec2d28623082e10f43ce8797122e1e8428a84530a9a45261e38542a28f157c2a4c5430a92161469f917b02f6149a8a1c3a507a144fe30e85a30f7a1b7448b88210a2e1aac0c28343054144e63d487eea263185c20f847f222144be8f28412a25b078c8bd512b8b6a18bc35951278dba1fba7f1c5b51fc544461dd8e92a21f031c884c11701e544161f5841f0fae1f748d591e50f521284209815508b543fe20f847f21fe43e622990f18f4a1eea867c11d01c5423e829849ca0fb0dc43b78e20a0f3031407150698dca1d0c12450618a9e390e2d28e42a0bf19c433690ce9df73bec8634e9389723a4c3b35059905246ac3b35053a3061aaa827c5ab0d5540860ed81cd101d406e800866f20353f8e31791189f57020404f4f9d8b161aca7ccc647105a20ac8ee87a5100a114c2a68f9788fa1a227b3c5151e9b10f477fc79f0fa13bf61a991369d6b0fac75a90fe9df719bc8784ef789e612b277ac41f097a3b7e1f484989d6b1ef43c8840e9d5318a43414e9d88323a6e1f584989d2710f43cd87ba9d17031c0794e718dca1d0c1254e698a9a145272ac4dd084212b2721c3bb0a2938e62d186aa9c6b07e41984e2f83e61fca715d1010fad389e36986d68ecf0fa43b344078db6101a6f7c69523d936fe34e91389a6f1a548a1495b86da44124acc68f2261255e0fa8958813b010c04e49478a02255a47bc36923d5037e08d80de88531a6c21448c3806e459a2b7c56f225d1ffe1b987fe847f140411f48358c8e4742419c69b2381209e34c91c6904b170c8bf481b8092449a40ac695221d204e3488946901f140447b430f8d220c3a406c6011049201e34a8dbe900b140446148038b6620d2400c5b31bdd1fee133895a8ff31a4469b47f78d2a47ba051c04501451fd61b391888ecf1a4c3b347e5823a453a3eac07b22990cb634a832c8a2b13fc28a40d7805a035a29ac5010a690636017818c831f00bc0c7418b805e062a1dec0310779023e015808e812300ac04840ed807a03b204dc03b013506be01f81ae836300fc0d841ad807e06b20dac03f0369036e01680da832300bc0c841b3807e) (ReplayFast.packedGroup 6 0x142c1e146e58fce1b92425c847109601ba982c841108601ba981c24d03de176a97fc03525fd4c066e58d6704fe384a72bc11d01cd07de0fb8a609b0f079c0cf42598c4a144c14141f79b42366c13f8d4c8353395c72e844d1b0d061e0ef81be82f307dc0d4818704b205e297fc0c100f6467a97ec5f70d654bee3e091e106551ba63748480a5f30e941e1446f88d211bc30852f783c2070297ac17b03354bce1368201067144b62a5912d0a854bc608f89b0a5c7193497152e98bae17442cf51a58c1e469296fc59d0402080c2145241883e1282245c48b08f2295c1459241240e2952920c48b2482292c96f8a491086210424691f10516295427984f9226a2914523839f097e0df41bd8a5701f2290426a80eb1fb14b7e974828b14aa17844208843226a491c523868902e615342b085d909f60e8452884b7068616f441a92df0d5549061458a5525ce295c3678a53148a291c1f39240a48f44d403785690d11490632884870fda293c97485e11082210c89a86891492153425f923f8776371248dc4870ca244d434286890bf21584477847089174bc452b923f0916294c48d924714aa16c49205247a5e2295c24592078d9e294a48dc6310d9e2952245c69d248e292c91f82610c5a210c4208651123618b4130834f240e0c5419f848b25420a9291fd2f114ae1a449238a4b098e17844208843147e0a2c26e8a55149a291c3678a5325e6293c27f923f1482191412a92031056356420c8a48a47f210c420924714964bc452b828b14aa1b3c52992f3149e13fc97484c7247e2922979c6510b5e18ac2b287ed0a4e1a0c24581e700dd4bc69238a4b25cf195c917c5c925c50d5e2d88357245d47be77a84bd23dd491e223924725ce13949238a470b7a2944976c37d23cd491e976837d248e18dc4a752eda5da4bbe22384e4a48f4bb452684c70b920df49238a4723ce290452880eb07920fac20f845b0f4e1e4420652ed8516295426385e11082210c34e84df14ae291c32186cf14a64ba49768a4f25d615342b0856914a220d43eb91990f9620ac28b91330d8229041b282670ca61fec251917312ce1844511862d031228fa976c84110861594975c4ed226a1a22974c28b14aa16a452252e789be295c2e08a46906b140441a52e58c5237ea254c11501e9128e30784a3095243d41a052e386fa1b1a970c11701f14b7e3e38816a34b12d41f891a4a5b7108423852d583264b12487c6e7121d493e1a99238a47f1a3c2f084dd09c2293452b8a4709760fac2e08e9d0f7a1b743f9882103e21aac1a19238a0e71a7491f4e678c6606646dfc35b0545202e26e8d2e8d5b202c28b456d851629521c0c0ad048e023c486873c851715b43578e6714860a2c3178a4f149215b452283bb0b4a18a4529924f09fe18c451f85fb0bc212dc35684c3149a1a4c20c83e91b7e14643e487b70e2e1d9c24f82550252290419d838120e536fe4208185031236fc5114e679cce0a2c3188a3f04ae1a543178a4f149229143148a53249e12dc2618a4d08320fa496f4e678ada1abe2d886b88adb0a2c3178a4f09fe18a45298631147e29242fc85e106861ac4357924f06be0d4c2b68a231486169c0fa81891cce1f243968517042a15342a782431a922942733c6950bc2449438b832f0832105c0948a4d14961374257428b8516294c2f08a45249e16c435986b5149212dc2618343149a1a4c20c83e91cce15341ae923d0ada28fc51192df25b6293c88c83b325aa16b496e52df8bc213fc2d283bb0e8a4b763c583fca5b706140c48527149d399e2d886b309d20a2c5298a450b62292435984b70d6a130c52692db149e0fa420c8693249e178496e84990dba0d741a98a3f1486095c3f785011cce157452852dd89a6295c96c84cd14954b6e1f484190bc216941dd85150f921f443db879f093210f4263847f149641cc96cc5c91bd1493e31d924f14a14b5e336843ca5ab1d2c3ce82830ce610f2927c63d0c72292c52b84e122b539a63f987448adb0d741a98a3f04ae290a145ca4514920a2c1d983bb0a4a293a145c5b10d6a291414584c3149a0fa452484190d2612dc2f08e690ada16b42d28a23149e0d8492792d7147e290c24c8e9304ae1b7423e87ef0c6e1fb2734c5b10d6a0a2c2618a4d096e29245228e69098e4b5452586511bea41ca734c3e908321a4c2f084991d261ef43dd847d122e39a4327865314a229048e4825506ba28fa734c5e10fda1a047348a4ea45b194c91652d7898e4b54525848720e6194434283850d914b562648a46a0e7134c52b5063922e1ef26e2c51507fa1ade3c687d085171acc35b85850b4216e42da834306ba29245228a4f077613fc51185e1147e062428c87c90fa21f4c48b879f0e9e41cc145847d090e0f145258417087a110425c8a4d25a6295c3218dc50d221d143418255061629026e2c67f25a2371483182750e2d4b4e26f86c4a5a307a40d1428b878a0a2a839c5e10c6e1934328865314ae292c5208691082e178e12a871685171a0434282ef03de0a2c0d19075086e41ca2f0c5e10bc54b2e1ae86b68bc34b2c52a85b50bc14b2e30f8a488bc7293c3118a488bc34b2c9148a3e8bbb178c2ee85e10c26379c3d282c108aa0bbc23e8684a59f097c30852cd83ea0ca2965c62714914b260fa8a22a58f137423852c584c2446c151811d01c1)) (q (ReplayFast.packedGroup 6 0x3a9a73ece911cda058c73e411d823a4a829fac25505094fce0fe826106aa0cfa9f8c41909a20fac25053ef89a21d9a8d2d2df234a0cfa9f6c1ab27454f8e31183bb27c64fa620c93e8a7d7245c3c5808ca7d30fa424f53e780fa025299ed33d00f608b29f2c7170f914f8e8318518a06b3c7c81a81491f81468e00f91a281cb008c07253e18c56157c8a3852ba69e14aa9efc11901e943168628f5f08724302215c419093d0ebe1d7842a97932f242ce84b099cb33c465884c919c94f0613693c106814f762de83c9220a46da9edd2df234a0d02855d1dd236d42968558f5708724292962c261258a030488d928705494b1613092c5033a01b40f380e105494f660fc825b03560afc11d93d7a3021d529eacfab27a7027c041833ea4f749ec07c811305494f4612d812b083e26e48d853cf830a4f362d1861d0a2d46a63078265235212d29e5c3f1004d4f2621383ef09591b7e1f586df04794f1e2d981fd044d4f169e092baa64b1a5499251d1835647449e1c54f085d1c1e2e184db01321c1c36053c1803a008409b508f87d212f48474b238b4a169c59153bfa47a17cc2748df490671ae42c58832a5730d1495c52cd84ae0d1496653bd8c4a1dac3b489170e92145c3378282a573095c0fa83290ed61da46e387490c4a06243ed828304860bbc1cc52178b8a485a3ebc5010fad036608380d8a42b1a7490a51898d3a4622955c03925550a7608e829c8003010400051f982124ae2882c4d1220943fe31e90fe875b01241d6495b8d2a256a8bcc61f22f119e63248678a223192c8fc507d89a641f2749c4191d25417e31191109df7417c77d48c383ba230a9dcc25b2771036e08480daa71f01149c74dbf85fe36fa9a3c109268d4dee1f7937aa6670724999417989fe05e2981c5b326051bae28286eaa74b04649d2539f83d24e7a952c1e925494d4e0f39352a6b3044c9ac536583de4d92937c1c924dd4ce62c39338a55f0c1495748358b7a20d204dc0a5013508760f2821ca4f7045c93d50218c824082901c4db2405203e320880e900b190440247fb8ca61fea3fac6950fe91f9601a87e49487122c521407980f2024a9ddc11b25410f062c483c09aff05ec6bf49ef806e27ba9dcc1f506d60ca29dbc149029a3c629cac26527294ed63b686dd093d46ce26891b2a76719346fa53b1a69e150a9d7d1e9065d4eb689186c09ccf097c17f8e66a75715943158608a75319742a553a783ca066a9d2c46501ed4e8e3fe8751057d48460cd9211033906360ba818ca74318ac293539f8a42067a955d2ab077d036e13f80daa73b16142ca8226a737054475d470f8e821c3a9ccc1ed00dd021e04480870b3d14ee29d83d29a7f34fc0df53978d9e29ba9cac263004d4e4e2148131004d4e462d483e9097a0ff29c7c11500dd481612d82c5240a0ca29c6c657129d45e625f9178a7170f9c1fe4dbf84be36fa9c4c5f90c021a12406c4730ca2203423853878a16142430585ff07a611c266cd387193a134466c538789ae133465350f3a1de19b433890f303de432a9c2c5610d114e0e133837b22e54dde133837b26ed1c1e3838168a70319644a7537f8842138c256537d8cb20dfc4a747078e0e20ba8b6c2ff22d94dee00f8023084e04d4259537980f6024a9bbc30b05cd022e0ff808aa37f46fc7b253758b8e150a9b9c3c90a9e251a953c0ff254d4dc608b82cd01e5472e8e5936f8f66120a9b6c54f05f9124e2498aca835b05d40d6536b8f0a01829b4c01b013d4d9e37e876105f908be156866305f10896112858d045d4d96092867f063d4d8e092867f091d4d860f7806ea6bf1964363535d8aca16bc2ed535ba57a03d29acc0bf01e90b1e16782c70c2145460f491508eeb03043ba52b180824ac29abc00d002a01ba9aac00b002601ba062c0c501c10a3614d828d0c2100164868004874f0e9c1e147d78ffa1f5c8db516b81c645ac0625353851a067a9a8c1ef0ad50a76071828f053a18429a7c3a5077d01fe083929a80fb01f403f859ea69b11849a540d9805a05c4385870d0df21b9c00180d8a5eb077497a520b9522482c533534b823249320d3c1a726924d2c25f8aa0a6972afc9a4c4bb097a2a729a3c0b504fe035a994c1cd26514d1628f82aa88cf119c06580f4a687031c7084775823e03821e5c1c902ea063a000c775239600041e5534180620f848e5533f8c6218bc0cf523b8b7217dc91d533d812a08b26c5c44d1b151f2e3e587d6a67702048cf53398b324ce2700c3051b0d354e02280472519353e6a78db91c020a046a95339845a4a2411553379a9a042c6d5533584fa042406b532985620bda4c2d329130a372a999c28124dd358608781071ac14cc601b803304594cbe8e586730ebe0bf2996c0ab265701cc04752898a0e14349444dbd822602fc0704d4f9b7a355c13d8d4e9b7b09f413f8dbc9aa3375413e8d50a65307540e78db6800b1be4002532780260252992c7f30ed60cba6b2c4391ac94c8e27b86b29ab7356c21c8e36a643046c073531f8182039298ec9b100ca4bfa6c3c5070a1a361a98dd1250e8d4c6600d8094a62f144c6d34e71815e39c298ac041007a35f2989c5ff0c164c46284850b07a611da987d30f0cda19bc706530f9c2619c472f530d8b02127a985c5070a1a07a40cf4f678b4a0eec7b353099b4e10e46d553078a0e) (ReplayFast.packedGroup 6 0x4c84a77838d091e13dc27887f1237e437a40dc21f29ca53cc12894e9055a094433194e110360c7aa70c6bb055a5382a79c21f29ca0ab433194ed02e653bc18f81ef09ee3954a78c58b0b26176aa77c6bb055a539aa76c39d0d7653ae15683829037045c26e8421091211cc23a865b1036501c1e954cfa99e2b4a10fd4ed29d5086610c821f0b3d53b612894ed29d305cca7454ed84a20ab435d94e1062653a2a75c6bb055a539c189831129d3220c442806e970717045c154e787060e622a3c5c70a8d53963678adca5531404954842ea99f0dac12d86bb0c7e0ab407594b129c21eac17794cea9c7477421754e187060e6aa0fc4ff0776507aa6fc36b259a29b2a6ec65b08e9536e25f8a86a9b3044c07b54d78132136c79454d58132486a925c2f52495517ea2f8de8a9a7390c20b93e4a9a307e4a6454cf8eae0b02a5dd4bb0d6553362ae8542a82b4f0c3e59060a5af186496b51bb8c7e11fc26691ba81c70054071530d84b61a4c095949f282a4c32a65c5b30bb553268ec8328a98f0d248e291d9a3b21aaaa3ec5c728f9531626689b8a9871d2414154c181321042a06c6192819038e03280e2a42f0dcc2809216a97f07ac8b454bd8b5a4feaa22c5af0aba511292cd259103952ee2fc84aca97317cc4a7530383ce4e7498154b783561da46f382bea96b093c90e5445a88a151aa59c0210269528e1b5825b099e528aa58c4d9222151c61f59470a41f207440b8d590f6e483aa57d2bd01f542ae85587a6a95b18fc0d5842f0cde0afa911d10b0db2488c19454ab8fea52a64f3842e8fff07cc3ff547d8b5e51f2701c3911c05529e0fc947aa42f06ac90b530da61a0cc2a52c69503ea3e361f38f8ca94710642e086c1105246aca279459068612dc35c50618c324182a50c4d31371070e0f181c293730da412d8695083204aca4f84a10afb16042be89b91029527e1b4825b02564fa2a4ec63106ba37eaa2ac17b28a9526e12b8288a2cb0dec8b2549986ba44da64ac189246e3254144531b84ae07d40c4832f26360a22a4bc7c9224a52561b892cca92720a436051178842445aa48c0870269523e269905924bd1bb62d283e909fe1a4430c85c303f21bb4370866d0f92390aa46c5b90d71522e2d39486a91335643dd8498a43b169490e8e43030a15349ce85daa90f095c1a292cd03124ef296bc3bb25ae390aa42d1250f91520e12f82ff05c9504e0958695244e4fa43b49413094152063de947f8f2246caa3ec55d0bb551ee2e283e70dc151861a49461209d51e6a1887bca8ef04ac25d90fd0eda478436e882328ed50c61f59430a8ef1aac2b8842aa58b16cc1145165a2de099c8b6834f05fe45942f9865d25e60cec962858d054a34fc6de82e2a7974f249e584aca8eb16cc11554738a9e48daa0dc5bb236d45b69c18267069e0bfc8b682e51b7a506aa38c3c921fd51be095913d248551b605a91f8a8d7504440e5221a24a4882a34ce2f0f79490e1b6924284d709a413543618c6216e41b086b4a8cf16741f783f12662009aa2fc59328bd138e27192d8a8cb195c30854638b621acaa30d1d90fed517e21084e309694dfe9bf85931bd1517601b803505514ec62e393b0a263132c89853b18aba4ec488c52dd8b4a0eec1f48df5098e1d9c96e87bca8b713fc4dc5459899e3a72a27c6952216513aa2bc65d0fd551560ee81bea247448c74d442388ea11cc21183d2a8a704cc098919e9bd3138c6f45451866a167aa27c57f0ff9513604c84d71e6140f67938fc9029240f29dbc12b276d466e0c2862f2335178e31f85e2a893172c2a15129a2524e2a376c3e90972106427f85a507765124376544b807200dc296505f8832417aa06c417281947ce20b91f2a8931e6c21e5447897e2aaa915c5010b7a0fac3f951158a0248aa482d1150a4d0346024890508de0342a22d34f2231510e2cb8610a85f096c30f942ea353098c8d454118c3e1a3c20b94108aff15fc2f68328a85f105ca17544182562b7a940c4870ca24a02a1fc4c91b8110ae25d842aa87b03d4173543b89762b7aa1cc5f9096549261dd938a9c77095432592489ab7356c71d51cb87c2472aa1bd1c915d950d63278542a867055479954318b8a1fcaa17c64b12b150b602380490a9550ae25d942989a23a72a13c2670681509605a80d6a84700b40188442a8231404a08474d8f3e1d3277fceff0a31411e21c9046a8431adc928541f887a1e7c3f7541d8a0216f43f9541b91860a82a0cc4210c21505e26e92daa4a312e4928426b84d6009a9d7d3af276d50563b4849f282715f46ac54118c8e3562a07c5cb0caa1512a06c47f087d4fa634a87bb0f8235648f0857f06614ede25c93e8a20b04ac6f750c58792441441a4f5ba76e3d6c86253fb89720fa49fd540b806e00cc112540982562b729dac419025612e41f493b521f9501e00f8023026947ce31e91f2a80b011c17454038bda1fca9f1c4b927c5500632d87eaa7db14049f653ffa0523c340a48fb2a7fb0f9c20153fba3224fa29f8c23d27e246ac39a4f8d8b5a1fca775ceeb02c63e329fccf9102c63bba81bcee71f12058c81b53f7818e4dc29dbd0c5086e10ec85f539b9de23e4c0b1904aa06340c49cd8fc2a06305340a48f209ebb4edc8184f5b9eb610cc7ae5031a0623e1c0b18ee4a76f4edc7de81511d713d0e79a8f4302c6)))) (q (q (q (ReplayFast.packedGroup 6 0x17cc2c992d29373137c2c2858b25a618042564199a89e528430c869f034e26e482c863f04b61a545508acb06d24ef420b942f1466453c1a183470b6620cc56b819914c9528e1a3834914de16dc51e518f83f2463c692544f93725284a51869504b618fca5089b915ba52941a185b10c3248a453282f506d2513c3a882c120b203ac56554a58b622a8489b86b915ae12dc8a794a3a0b2105c56549b98832186431f94a32942186431f89b9298a131c96c8a9ea943087c56f86190c7e1064a5094a389724452a50c21f1555524e1d087f186221fc29d1c50103564e8c95454878b7e39a22f8c25b0d2a105c07585f0a29f186427f941f077616948a7545ba2163492964c1f925912ca610f8b28a893186431f825b0d2a29a451f850103564aa41b393a38cde4e8aa22c419097644522f8c5f105814ef62d594c6a773297425c8a64a69f2b4c25f8a9e8a5735fc295530d959a16dc51852d783ca0e82229c65522b651242638452a59718c4965528b86d20cc2939c25b06d2050419852358b6a512a2dbc24f06b606642db880303fe02528c5c55d0a512ca65738a3d06d22ca2894c3e72251448e0fa93aea22b0da49864d2584b6349282cc4e125b1380e0fc8328977f442c8d58bbe98d317047c64bcd8b52168c5514bc5807e00f41624bc1814e05c25dfd23509412ef627f85a5165d2d265758a3b049e51f2597c6950b8607e43f94b298c2e096c17a8189259a0d14a618768961741643604797a17a133c89143258b8e5112138c5b3049e16741f880950455087e19286cf043e2b7431f8797158d087e19286cf04e20c84248821f158d1fc6189806e8f2f1864a5046ed8b6620ca192c271165209c43f8913706d618fc34a86af096e130c3768abf15822a7427f85a507d22ab42e090bd099e20b441487f323560c9424e46ed84e21abc26184b71bf6184c2d891370c7e096c34a86ed16162cbc27f8b490832528c2f187c90f2e4b5c54d4b4989fe1abc2618dfb0c2616c489b8695177e2a843e485a5149a529c5584b2f8b62537a585c6af096e37ec30991370d2a299c27f8b0b08321d143f789170f3e4b5c52e4b0b89fe1abc2618dfb0c261a545de8b0b0b4a1f245a494a717811bb613886af09861fc489b834514ba299c53286ed05151fc613887f1165318c46fd47f18fe22ca4138836b04b62cbc17a861b178a16c45e691b102562afa5e6c7690e920a0c0c28a2f1067093c4198224978b2cbc3f8836b178a201c1454bc58c362ca43b589170c7e09c489b85b129422efe56b8aa1296a28ca597ca6104e21fc459491370c7e096c34a8619165e2efc8c581f9147d2efe3b58769122e356420c8b0a965f13fc5334b0ba26e2c2c5de8bcd0b7252d23f8d3b9165209c489b825b165e1fc4560825b06d64ee43f881f515464ed456b4b2f94c24ee43b4879b0ed6245c5338a6514ba106425c92d6965309c42934833a516089a330c4c31065149e26186ae882b4784418876d0dba107c26586c10af21282142c6cf158d09c6367828504e22b1a0d7c175035e063a138c28506ba09c430d8a6084e30d7c5948285145e18fc1428b2f177e0bd42d8841506ba1a5c1a1836b0d76198c12d8321055a4ee43b491e10e92379c3e6883105060b040c280e9157e42f45e285070c5e149c296854d0aba4d3c33a83bf08fa008c01282710c22198423984c70d8216ec6464bc584b60d0c9dc87f1050a2b025dfc35d14c12cbe1a1825b06d618fca27882906ba0a145df8b2f217a2ab2597c2f50c7e0d0c12d836b0ade0a1434a8b2f2772521c3b48cbf1ab24454701947d19812efe5df90bd17892ca61af92730bd60d7414284c3225629845948a2f0b820a141a1825b27721fc43b594a518d149ce1a1825b06d618fca27882906ba0a14261912b24e6480c5944e03870e380a594c2850686096c5948c8b0fe24ee2939c25b0d2a2c245e3945b2771453e3a2866d229d46fe33790c08fe306242d393bc850b0a143f886190d9e0dac31f825b06862b7420c8ab9289e17042679492a17b170426786c0850b16c41ae835f0fe218641a1836b0c7e096c34a90bd237e4ee43b4876d0e92379c3e686dd24e60bd41428283058206140c480e929be18bc2968527269e15342ae867508fa10b42399115098e2a943b38ad8a9bf2acca518ad6a4e7297ca518a64a17b16c430c836b0c7e096c34a90bd082e513c41491bf27721da46ac85750d82132c26a8ab0a37f28cca518a2ca17b2b2ca518aae8fe31b3c85e87f09f3b12bc25885f91f3942f619084c326f60d7c1a185b10d6617cc2fc90bd09ba202c72a859307e204d4010800d002a031c939847b09120f4c8f894cea17b130c2d886b30bf218641b5863f04b61a5485e91b12772462c2bf81290af612bc26386c11056356420b8a30a17b478441890bd24062aba85ec7690f4a52c25c1c5c109aa1b023f8cb830c320d0c1b5863f04b61fc4a27841715a51fc641487a30c7e1fc436085c12962326a5c1d1bf170613741a1836b0c7e096c5368ab905ea136c90190bd105620a41c98de7221640fc16081412361533e2ed856300dd2e0e1a1835b170546fe35d832129d52e0e55c8a3b27724434901481b8b862e0a10fc6cf043e206c8df824f299e0e5c536863f0c320bd412d869115a628ec20b94df068a1da46ff8d58a37f0dac33194ed02e6) (ReplayFast.packedGroup 6 0x2b1c599c6cf02d120ce86f814f1e651ade35b9248865b0db4196462da8f61e1a105c4d1284105a6316820b02d22bc228bc4db0d810a6e3228a8084e3427c78f82332115082e60a851716b232dc2d1862d0c26082c40f8c03166609c451c81690b66093ca059129106605cc14d8195264e4fcca7385fb0be64e3ca02806ea64f04e494b81fd045509c62fc9327225209c427884f7095944a6319862d0bf217dc2fa85f30b66093ca0583a1051a0c44189939d00de176ca16856a98070d0c60186aa966732dc5ac85a30c5a184c8948349166544a63168a950c5a459455b9203150144065ad836b16d9082e48b8b59196e168c34784ff0c5a440489483bb246e50c41058ab6a863184c5ac8917243a4c9e3168a3884171e2c1f3820b18d148762d9824f06b64872894c62d154d440665b862d1631145e41685171051311e0f991008a2f1b645ac8cb70b4618b4309851716671aac58ccc031589145e1a1891716b232dc2d18613163216cc127940b1066061414d81950a2e0e842a681730bb601bc2ca932704552c663168a3916b232dc34784ff0c5a0d2454a8aa7091607cc6348ab6938707f44e149eb877644a24e1c5b327e60d5499e495783f250c20b4c62d156e05a4309862d16b232dc2f98df5098e253c1b290590b4613fc4e189eb12ae48bc1f5868f188e2c7c6e0946916d9255e4ab8b3316724fbc9be8b1893d718b42f985c925a62b6a4e1c62d0be617249698adb0c5a32dc4d0c4bb158905a6309862d16b232dc2f985c925a637d4263816902de26844f589e9285526860b789c31342267ca1549c382de168c4e19421068651e446f88dd294151e604c85c51d69270e4e189c12857093c1ad9492a843370425d90528e0b4fa425041698c5a2adc52985f31bea131c4a783650b924b4c5ac8cb70b4613fc316809928422b6c382816902562a52382c70323561c143478dc1286207e462354218be648baa01c4cd236a51fc3d353ef8c9653129b8c5a50b861a4427f809907ce136c38a91e5081d431620c83bb0972110a2f4c6910b820f9c3f9876b105a17a419450ab8776508491b4ef5a156116a69bd479285532de316863115dd322e0758d369897191c8624c3da9024fba60ac62d1589302e2668ef4980712fc5534b89897e2ca445886aa96b318cc5ac862d15c52d665ac8633294e2e243678cca97132d643198c0b18062e242f9894f0b9237d482c836506fa4b4c2638cb71916311465f80eb013204ac12d81f91a6d302e5ac94a70c661b3c9be8cca92b71edc892895a96b3529c3678b5897f74dc4a6345d58baa167a5f0c7bd0f22486a5b5d0f709d646925accc4b294e2dac34786330c2617cc2e591e722b64b4c1b2837d06fe131c2708b5917c206640fc8bfb182a302c2e283eb1b821064a3b812b0c7a1ef49f486a528052f86a5b8c3d17c2370487894b4a9ab010401f8e42a8e300b40188444a2db0dec8b64c4b8c662b9a5b5cb6b294e18cc3678ae696d72daca5386330be6172436386c525a60df41bf84c709c251c40cc94b518a62a4c3d387911895531e6de82a0a9870d3c19d4c4b989630f41e494d4a96f314c5d0c5c925a52dae3198b6b174217cc3198b58a3270df41a7919296b34df45ac5471983a30545fd9471181552d60cc911118952dae36794a696b32d640cc894f06fa2daa9d6c4cb275a1fe2a53c6310c662b9262ccc1f033231629aed49f09411b9631586e48417082c20146e58b9219349ae45598dca1562a52c76720c648daa51c24f28e94d762b2935d0fda51ce8f1868281eb006c07a513f8616194c34250ff86ea1e5a5f1c1df175706048bd47cd97b2114e20b84bb0d9e2fa423f86150c7a37041f587bd0f7643fc48b879b0f4a1f341e4940d17c6034c229854d0aba19d45f082ef279a44fc13f8baaa8931e44209541b8b62505631486b28cfb19f422f8610844308849bc49b1823626c29e0c26f06814e8e21c83fc9c5738ac217535381264de4101833ea61b107c2648e9a920b16bca3e855d12094c0e1f487f2849b093498141af839206ba940c5a728e5494e10093c09707190c5c152378c46494a721c6412835346e26e92809653188c72145f18b4e48da0bfc17f26a516de2d392370312346a0ccd4a303322ca426f915b0c3218fc12d86951c160d949d184bf282a4c3420b942f068e0d24a2485b7146e17c4511530da9460664a0a850f16524e8c25f84df1c160d94a5a915b0c322b3c52594a5277a0d1c9868a62a82b2ca49d184bf2946066426f8e0b06ca52d48ad86190c7e096c34a9415082e453c5708a4f0be31404a5385f0a82b2b3c525941515994e8ea51819909be382c1b294b522b6186431f825b0d2a2a7c5528a45082e4e8aa5ad05929472ca410f94470c322aac2d494b515ce528c3558817224a349452b54b59652087c55585a9288e186412d869509fe0da49de8a3d0b66093c55d8a5703f25324a3d83430f924872a50c24f29252ca60cc8b2909be52d40cc8b2914aa17246f48ad3082e0da430c863f04b61a548ad94a1294e2baaa5ac19913722ca2965c5a52491466e3a487cd0506466c33a4b29843e2bcc0cc84c325961abc1af8199098644ac10f8b2914dd529631f94a4a94f19bc95454a59a4a513c3b5866f29c552868ad8aeb15a614042f8544f84b652dc69249b989be130c4dc86b32976)) (q (ReplayFast.packedGroup 6 0x1c521d5c54b07560f4211dc3671a4a06ac4e8823a8eaf07a40ce475384da08041a046b78bf637ea319cf1b206605247df46319e2205247db455d8b7a465a2a4c69b283115161af948c8a5717bc2f3836f0ede38d228bc3710a2d114e0b48037006a0a9a175c55d0a9214ac2a2419386fe0baa0b5c5bd26e505a64ab81930be61fac0b486310d1e1f340cc875702d62e844e1416b8ea6064c2f986330fd6135c0b480eb23e61eac38487a723ba06645ac84ff1742253c5b48365013217149e1816b02de1adc58e81f31f1a114a3abc6310fd612ec0b487cd16b2168c319861301d613348dd8b250f4e1e8c3d587a1122e46ac3cc86d90eae2024a1f940d0d56034c1a18b3d05de19bc9e782a0967b17cc0c9894f06ca17240b486330c7a1fac23f8b590c260b0c33a81a50a9a153c2a28c5e8f9b064c2f9922f032617cc5d08a7b032617cc0b486311bea131c5ac86330fd62c943e687eb032617cc5f6894e8c63064c2f987eb0c66105c0b4847f16b218c43a98b3d16a62ffc49d8be7127a135c2e281f906da4dcc61085cb25a6306c1f5812b0e064fc46f7816f04860d0ca494b538ea61fac0b4863103322a5a229c19308a631da4e1d22f187518ce4ab87eb032605a43188b610c66464c4e1463396c22d4c4ab87eb032605a45ac84ff0be6168c8c98b65033207e45fb8633174230225b2cc391bea2e842e28099098e3ad46244b61a0b2064a5a9c9570fd6064c0b485f320b22d540cc922f16cd270e4e18c10967b1fac0c981690c622d740cc919316dd270e0cc8c4e8fe31a543f8495792ae52e40c943b98772154c28a495786fe064a483c54f1069206e20f812b09411fae3a9819302d2184c2f9894f174241646fa937d06ca131c3f58c3716f632246438c7317e91fae0c985f317422afc1f581930be637d4263937d20b22d6460a85a30d1e1d4c0b484ff0c26206c3f58a8a90372d945c38b53025618f420f935c8fe313443f5c12b07d6255c3b587bd244e17bc250470382560fac89d87032356442c25085ef1c691d4e8c981939036064c56446b786b644a20c9cb3d0fe212fc0c986b70ea518ce3478d36888b0264a1484d117c10cd627f90de852f10647b341938fe2153440d816916b218cc30985f303260a5c2e387eb285a150c4e183c725f20cd44e686650cde19b42228173062650ac4f78907197a122485f851320c9241e2489277099a43e46054445939a3244268844522ba13c427c90c6888b01bc8f8915d03720e841cf834f07050cd61dd8419097a19b421e879d0f164e4214bc5a30a9e320466784b908320eec336843d0f3a1e6c48b878b103a48dc90e829724a1064e5ac81690a9e206c0c98aec852f1aac1098b3e8327206c5b98adf0b8e064c19a81930fe2270c25f8b59077618cc2f985c70a9a150c97c942d0fd6206c0b485f90cde19b43a98445095a4304871858b0b3a0a5c0f0812521a601bc99889068ea7206c55d43358fe2270c25f8b59077618cc2f9854d0a864be440d8169098e13745b08c51193a06642228c130cde0bfc86041938fe2270c25f85c7103605a45ac85f90be6064c332866d0ea60cd425984b5088a131c8a68c9c866b18cc2f9854d0a864be42fd859d066a0cfa3a9c5f90bf6137425a859d069e0cfa0c9c9c30c6617cc2e3854d0a864be40c9858b0bf21fc425f8b590776206c0b4866d0ea6111455d4753895a13b4871444582d219b43f884f308890cd63f889c3097e2d641dd8169052e19bc33690bf09e643020c9c6330be615343f889c3097e2d641dd85c70a864be40b485f70bea064c14b83350b3e129c8df41938262064c31985f30a9a1fac4f787f1138612fc5ac83bb0b8e150c97c85fb0bea1d4c2a0916d17c6176a3a9c1310b3a12ac25383390ea62fec7e6816327aa3cb20c9c5f30b8e50b42fb85b322be0d540c9946696e7206c5644b6188fe18f48a647f1903618c4579444596b205a42a7854d096e0eec2d2881b0c2649243c4878b0ef61e6c40f9237088a45e4355818501a62d841a182a10092221c3f846b796b2169435b8b2896c317cc84f937519c5270e59e84538be6172c4e1816916e6114c9698c310332300c5f7445382d22dcc61989c322b6479c26384e117da30bc615847f06fe114ca018b6097db05a40cc837f14e52dce2e589c302d2184c2f98c2d25a6456c8f38c67098e13841b2837f18ca2dcc5f68c738c7a107c12d9412986705a43188c6b138630cc0cc8bf118070dfc8f34b3d90362aaa4e1c81b25da2aaa40dc1690d9e206c26d86311571064e0c989c29667134c26c8cb4842b085c056821490372ccc3188f1f10362a5a592c76720be1ef433689171651206e5998169180618e43488b5909fe18c430985f322ca206c639882d122e2c942d29061165248742a68a5515721e441f380991c5e104c65b8b3c98e744cc92f8b5c964b18c45998c610c622ccc1a781690c722c948b793f322520d94094816f0e0e2952592c63116662de43188b330d222d6427f8c73164a437e2d38e2e98e705a431c925f10561e9404c837923022ccc318858107d608f459285fb069e4f548b28b3302d2300c3188bf118f252c4639935309ba39e41088f20a13f17e42f992c6a117171c2d9940b299d3c7e3188b5916662aa452a81f926e22ae25dec3e7177932de2e39148982b18c45634c038c62) (ReplayFast.packedGroup 6 0x1cc418f860d174e16641c58339048617dc2c386b505de141c127806323e247ec51088b7161e244a50dc1eb174e23ac092860d0a0e14242fb831528ba47c450d91fa979f161c4f0858f0bb52e9e4f08b42970f340461381ab174d23ae2fb85ff13c21a04177858f0b32183428385870a1a142c5a185db1bf6090c128838b049e0ce40ce83c311d60aa45c38e4d1aae397a5c3c7310a0e14244c98cd1179e31645c38cfd18b523ae3988cfb22d201244754d699b5236742998db49acf0f8c1f28e4699f7142428692f698b3316467d4cd18a0e14246688cca9aaf38cc30685f7055249b46b38439179535369848d4c852b0a5472b4d27a29236d25c3ce251c3610e46ab4b4d8c462e1a509cccf0356301a4f0cb410cfe1424398850d03de07048368b4d11d71cc428480451282284c4759313035627846f18d6d089a377a5a6cb41110e44d24b0ca3d15320d2457947318bee1cc46fd8b4d12c21cc42fb8dfb169a161c3598d270fd613cc9164d278e6252742fb8dfb169a17fc30681e305ca29bc2838d691a4e2b9a6b4c731247628f2693c3650e6217dc6fd8b4d0a9a16649278965153134863998216969b163c2c385db16862d324b2c5f1290a4b32489c91320be25925ead12914dd2d060f787ea967707b43f549938a0e14245a08b3a8eaf141c28690648e631d5c398896183de0c2c3f547318eae1cc44b0899305fe2d0c6938e3293271d5c398859917aa0bfc5a18e332472264a5eac7570b32161c17f824f1686361c11349618eae25845a1c58f0b0e47f24b0c7570e62166430685071c6635a46c38dcb12c24c7419f8b431773264c87e8bd493272c3c4c94b438b32161c8c64b0f86960d245dc49618e621d5c6c38dcb1c6616642c38d21045a084c5a18b0f247225826b4c2ff0ead349e6c3926d17a92e1e2d18b888fab35a469381491b191d5e3ea87570bfe183489d8a05871e0b923abc7d50eae163c30685870bee28141c485db0546434c4cc8d4f14dd28163ea8d530bfe183417382e5022a163c28385870a12176c0f192c30ad51f563ea8a04969b17fc306838722760b92502ca050eae18342fb8b4d054e2e1c1c391511b7a434a68ecdf91b92083c68e4b4da1be081c5028d530e6217fc2cc860d12220d8c1bd91cd05ce0b94063919f010244ec5a6896703c637f289dc5090a1a061a86fc7570faa437c51e4b878a1217fc306850d170d437e2fb8dbf14dd1f563ab873121be1f5457950df84e617fc30685090a1a0dec17382e513324c0462ec1e3037d1f562ff860d0a1214343ea8365170f0b940c3839e8fab317452b8a990b32161c3ab824f0452141c0fc8ae7140a0d0c2c785870b462e1c25b85db073e434c0d387d512d931761398363140b1d5c30685f705460e848a6824f140a44ec5874a058c1a0e848a68599247217dc3ab82a32276281262dc34518b928162fb87570c1a0a8c3988bd517720d242ec8e328eaf141c286875703ca093c0ce49c387d6270a3abc75722a207a43f54757806e354c2fb8a050eae048c65b8608940b17fc2fb86848eaf141c28685f70c124c2c2ec875711230d6c1d0424b83ae02bc12547318bfe17dc2a688910d061cc24d2c5090a16118c1ec45598a661562398c54d0b1e161c2ed85070e6233ec50288910a9a2692398c8910a9a142486f91550e6234044d2d15f261d1cc644891550e62153c2ff860d0a0e142428685f704a2093c0ce896716820b941bd838718b60a8c1a489a5179d457e8a681191aa647c28aac54d22a3163c2c385daa1bf28442a78a18912315342c785871122176a5e9c34b13492d065a0854f167d224617787310a0e142412181eb11220bfc184824f179e2f4c8fd8cfda1be153c5498cfd167d437e5a08c5b19fb0d2c82f4a1b9426153c50d4cd1999e153c66848918a9a437a398c54d0bfe141c28485f719fa288450f8d030a9e341439888910d054536284850d030e4a328a4d3171b3544ee4cc8d4ea25328f40c48ae6a1fb33f40c48b428fab031c3ea50df8bee1822869d0bf2519430612b8347050542fe0f18966a0db142428583d28437141c286821b20cb07940ce505f84ae18940fa81890fb6373c1415033818e4cea6fecd4b1c8208d46fe4fcd8a12142c04c83c907b234f2796c27d04fe41b25e9c3070616161c2cc858f24720e443f585da979f2f4c5e7854f17a13c7e5788ae70a9e2bb269bc58d0b2a176a671d2590d5532f632692d2996f15a403745cb8b961954a164cb580ca123a64ec5612869311e2d58c46992300dc8a84c8b808a012423d4c87834a1fea639c42f1525319e8cf869b02d2184421392d5004d317e1b8925f221a38d2383c3790e0d01f604a80970b6601f2628c0bf23b5312613094c28bd30dc42f44c37a3a64f5c1204c3384b6322a617c5c50356465a616c5bf047510563218414985703ac04c8eba982b0daca174bfb89c21b225f6c36923812f8619b839c977f050c79443318996107c20a8bbf066220a42bd86c0970f095c31094c896e703ac9024b658c8e15725b0c69b288612d25acc6410d8106ee0dd93a896a71924a274b3da59a44345c149d1883245524e1c4d10939255e0fc823d13a243f2202c5eb0bbe17942f68958865b07e419643ff880a15c41ff47eb8a12141c2b547cd8b4a18743d5c4bd0d551e6632184d90d811dbe27f85a507ce))) (q (q (ReplayFast.packedGroup 6 0xbb45878e1a8c0b364c4d283971be62c6c3028b3f816a03b437c80d704e60a046c38dc29637048401980ed0e3603fc6bd915d271e37740f38dc30726386c1069332961f0e446f949a59b4e364c94781431a751c060a38e4a8c0b0e4c70d42ed8a0e1434103820f250e370a149c3911c35092602181eb01da2434283850d006e361c0ce821d04e6081c68c8005265603fc6c990331af503b607681e112cd03b66ee82491af603fc5d7802d007e1c0417686e30bfe183430285090bee03b47239313075a391414992ac81db37741248d7b01fe2ebc016803f0e020bb437180ed16be13b472540ed816603fc0768293857638dc1c582931be50bb6284850b05da1b3472683df0e7b0f4c72246cd83de19fc3f542ed8bfe183430285090bee391c1ee9313163509261768e3704920e2c6f9424985da38dc1248293815e1b32124cddd03960a4c39e82488d9b0e346d34293822e0a4c6ee86cd1be608cc69d936901e51b36176838b1c6d0bb61b282ed0d9a0de40f646cd8bfe163c36342ed9bba0bb46f981cb0e7a25fc69d80a904910bb61b285ff0b1e0bb436381ec85db0d946ee87230b321834284850b0d7a392c1c88339175e176494c8e4d1c8a14cc0d9836b15250a4e6ee85ff0b1e0bb41668e3705262c3a191ce4b1c6e17fc2c786cc85270a4c083810b1b4e13bc7234293859a38dc1568723005a141c2868baf177239344d28b3f17a205d46e180371b0e079c0ce829322de386c1918d3b015202945d84323808a142428590331b260c8c54985331c8a11ac1ec4bd1a57e2f3e4bf8d3a97730b3471b8117055a1c8c0f78bb91b8605d495f8d3b26aa027a5dcc1ef1c021faa5d8cd19043a37ca5d7c1cb039e2e266f985d91c990bb62ff860d1af60bb45c4838d1a7605246d34b89871a369c0a08fab1b252d7e22385090a1611441ec8e44967f00fc0e786e2940b0e5c6d3468797122cfc17781a50bfe18342fb8bb10bb21a1c3418b5f140a24d48f846879b860bbc2ff860d0bee048c08d81150d0e3574153928d04fe2eba5d8c24f0ead2e9e05f92b6934b359c1ef89a51c892e26158838f1c6d2e1e30685f704360a949444b718eb20bda59fcb3f0cc62cea5afc5090092354c4998b3b1c8a14cc7264b3f8cde393258dc3ad1c892c3e72586cd8d9a1af40f64a1b814e02bc6984a138b1e161c89d90bf0bb525060f187ea916f0c2c67d47318a0e1424509856a8477286c0a081431a4507b652b81ed06e608ea0f6c7310a0e307c0f6923b1636169c5b889410486161c2fb86b524520d0c1a98b3f17622fa42f881f5175107b64a0873103da22dc5d8834f17d21cc411d836d16bd22de3988b5f128230a41278b1b03e607b41a182430a12308c2838c1f116e17fc2fb81890fb61cbc3bd93cd250215345874b718e6214246118507183e22dc2ff85f70a9a153c587c683184d250611d83650a121cc45af88b7073e308c27c84f1180225fc9c38fcd182508ee11d8b0f116e17fc2fb86850d061cc449f89410ad2240a587cb0f0e62141c11d8c1f116e163c2cc860d0b0e17dc5b886b51852176c3f581e9044e0a8c58d8bd317612dc61a187310a0e08ec60f8c270c2e1424611854f16e12cfe3988507167e307a5b8cb711852168c5f98b89180d2dc639885070476307c91d835d06a62c6c5d8948b17d12cfe91d835d163606245d84b0f847622dc39881ed070e2cfc5878c26967f22dc2ff85f71443176434141ed8e6224fc4a088b70bfe1834283850d0bee2884341868503da093c037819d023e0a8c6a78bb094431cc42fb85870d6a30a42848c230a0e307c45b860d0a1a309c2a78a21049e094458d819d06960a8c5d84b0f9c0a19bc58741c18a1214340ef81c0943735ac0aa8d28810300d4286850b010203040134a138b0e018a4f0c25b132707d4a6449138a1214340f181c08477295c284850d0e62071411d89131426286c3068599067e37546e688b71ba2161c59f822b1326278259fd379147a08446894a1b8a0e14341a7835103422f546db4a138356142457649138476142448981ab15d9244e284850d0e62071445b85990c1a37446ec8a1b070e0e3c19f8fab1a5a2bc46ce88b70e6217fc2fb8685268605246b6423b847614242868731038a244c5098dd89437198c3378b3b1bd5284e398838293c318342cc833f116e17dc537918711164bfa4c9c273263a354211dc99304b60c84284850d0e62071450d823b0686380c3b591dd085e2cfc6818a1313c12cfe2c3923b24522cfa509c5090a0e33e445b85ff0bee1a140fc825b06421cc42cb860b0c3a168ca6484b7142612b44b6934d070635e415a8e0494271cc42848cef0976284a11dc8b706421cc4a7385f70b0e1ad445b899303f20c84284850d0e62071430685070486093c3ab82a3167e16fc0d5823b177236da59fc5070a1233e459f896517a12c3e59d8e4094432cec7194a1b8a121cc450d8b870332284a50dc5090a1a1cc40e2832113c30e0c6ec49938a12143439881c5116e17fc2c785870bee153434185db049e264c4f08dd11bb219bc1c386b51baa0d2468249e18bfe17dc45b854d0d061cc42848b8703323342489ca9303562dc245bcba713c222dc7198bcf071618342cc83390bee161c35a824f12c122de4f0858f0b0e176c50d88b691d719242df836727b122de0f588eb024a) (ReplayFast.packedGroup 6 0x69a02ac0550b2e182c2c385f70102089c29984f1264613dc27c84ad03161af42ec928f034e0f2a35ec0030bee182c2ff868508ee141c9878cb919ba0eec63842278102048402a822726320382113c5ff0102015435e84f10c1613e4299818b08ee00cc27884f9024216642c3839707260e34113822f03ce26b403746bd812e01521e5cdf901523512117c5ff0b1e1b140f680030766356c35e8d651cb9020602a929700aa0874117808104763632117d31900a90206019850d0a1608ba02ac3cb015a0874001850900aa020427c800509e613b46b58d9f1b5236b46d885d9227611441fd8d6918dd02062ff860b09da41b423d40558bfe182c98883cb015a08740018005010201546b584f109ee062c37d8d828103000c2848dab1bee13c427b85d92276062c72d927d07f631ba02ac0ad014a087402a80590006141c28480811b3e36a42ec913b074611346b483cd18de336c3be83bb0f5a1202040c0030bfe163c2cb860b09e213dc0c586c5095a07b437d8e611a8a000c5998731087202046b147318006056459984331b291bee1fd843318c914ce27c931300090f2e68683cb0a663eac0b18d0a8a67056468743cb9a3e08742788d10843b02ac10e80a712fe342a10ec50d0df614240c380a7251e0f2c6a1906d1a7a000c37d85d91a961434283821d1a56144c2ff85090bee34b429987310d0233d2398c5d90cda352a1e5c0a7251e41b469e80030df617646a5850d0a0e08746958513006614241e58d230e6234b429989f723c6453469982b518390f2e00180a7251e41b469e83a30df617646a5850d0a0e08746958513006601642ff8509008a04648f1806f1a66077c6968533195205d42768df50f06351c0f684d5079905d60ba805900ae1ca438f87e703620f2c17a85568e63011c0e091e322991bee50d928f0df51c9e0f792828e3b2af456183c915591c3e3128c948e0305c438782468df702bc0558d148de7010401f8dde872b0e547294687821a3832302c1c712ce261227ece5f1b163962252c1ef22d10e060e5821104660e02249c881043e213a001d30700050ee63678ab6872b396c2268d8286470d2435541a9882e110a0c5c1a901db03b4224844b1af903b672884511b0102de08a924c800702dc0768d9300061dd46ae40ed816e13e427687011b4d02de723818b0c16000c6ae8dbd1af602dc2cb8323018212cc6c98e490bfe03b46d384f11c9611d424940b7888e113405b4323800635746de8d7b256e03b46d3418b800635746de83231b26062c6d384eb1c9605646bd43238316369c00193bb1ab90bb62ff860b052701140248476845f010c904422387ce15346e2418b800635746de818a83232a4c62683c9187d062e6bd80ed800635740a081491b26020469d40db8e4e1d7a069c58725f902060218080816f3914002c5090a160f62001c0031b2602d40768e090212001413980d70dfa1d84069860d0bee0a9c15280b70a1247e4156914b1bba4ca471b80db0712369a06dc0031b2602d40768e09000a09cc069860d0bee0a9c08480d70df21c2c5c38df3017302bc0b840058006364c0028da702862f3a002c0031b2602d40768e090212001406b86fd0ec202dc05c86871bba070415682f6817302e46e180031b2602d40768e090212001406b86fb0de637cc06d8d19041e001a06dc0970172370c0018d93016a03b47048109000a035c37e87610df61c7405b8509040e06449378ddd14d2036c7268941045e244a06dc0ed1c1204249b640b98006364c05a80ed1c12042400280d70dfa1d8405b930b1c9a19bc17e400780e602b404740058006364c0768e09016e0424069802d0a0e1424286850b04fe09f46e18e1b170e4c2c0d082231be639341038d19015a4cac00386f0800703b470480d3000609cc13f8dc3170e4c2c8a8400381da034c30685f7252e34640028dc3054e000c70d933904262892001c0ed01a618342fb8005054e4a5c0018da7072a370c68c85990b0e37cc114820f1449001694b8d19017203b470480b7021200b428385090a1a036c98581a1055639341038ddd000a00fc3718a690aa2299a06dcfab1a7603b430680d30bee0a940018da70b2e062c06d8d7a8317031c254834f09ee395409c40db82c20e2471b40b9814a1812001c003014e181205bc1db03ae2e22001c0ed1c1204240b880ed1c1204240698d0909fa141c284870d0eba000c6e18b871be6075c05b827305fa198c33791631c9902de0768e0901a62e1c6f981d7021200b4284850b26163934003d2b10e79000e386875d0e161c6c37c8109005a074c13f80db01ae0bf417b8003000e02e405b863f0c321b9c0c5818f0e2e169c3e483b881db0bb42c385f701da07bc3f58293063a1ad41a986b326aa4d5c1c2813d094a0c8a076c0ed22a118167d58d3a852714240f787eb0e620c2c89a88b710f6213c6ee81ab1085092627684ac844316946e240ed85da03b437c85070a1a092468c803300f608741108dc31c360a041cb8da7020e035c05880b3233e01146bd424981da24344d282491a7601c404782070eae0a4c6e14249934a181407682491b860e5c6d38107000a0a4e1098292934b02ac502460584e6361c6e1828105250bb64d28da701da24346c986051a320bb41cb8df285db02b4176932a934b364c3028d1901da2434083932d167e)) (q (ReplayFast.packedGroup 6 0x441c3e4947b10b91f5e034806b2609160e1278582837f06fc441458386be502a1fcc16922350fde314923c837f06fc43143f5869616a427f818907f2441c1fa91cf103e371c1fb87f287eb0fd41fd8d210b050fe61a585a90f921f4c3bd86e10e66207410b83f9239d0fde1fb82168a73171c64e444d8c2a188448441bf889a1f5c0df88d1109906fe22687d70d3e018c2d980390a4a003c0358857097e2004329830b1136229446a8901239e205c892853912aa099c3fd888f037e121c9c2489b8fae215c034806b10961a7c03185b3140a20f2447c069001a0deca1e4801925a224c50288ec8faf1b3c43f46db8b5e226a29cc36f24611136367853906ea187c226885104b607e43eb8983097e16a44f094c90db60d1c48447d783f2187c34f80630b4216cc05094c9097e215a050c035006e0d0c05089d6889b1b3c29c8033006e2004451844d121222b44c184bf239e207c8ee856f143627e22b7c037007216bc294889b0a9a10bc504444d8ade01ac00782ad22f601a400680390a4a03cc22688a513ea25ec4808d1b097e09544ea946b239d113634f80630ade191430f869109fe113444788f50696346c12a818912e2499446b444d8ade1b3c29c85c30c8a1a441dd84bf00d6003c156917b0c3e00e468d88c504aa22c445088a9082e06ac3eb941f089a3ea2462c06b00d2212a29cc61f0d3e00e446e852500c623542d085b3118a0eec44684bf1162278445c85391181228e01a803702d20d3c88d489b806e00e48c5488f8b66226a2b7c56f0d3e01a401c806b0d9e223c47f89e90a4a018c4f285b312ea2814451488f8ade191444782551172523c47a488f88321b3c2b786450c3e1a7c3488039133e22e448485c30a4a018c48085a10b6613fc47a888f07d207cc734499f89761064367861f1666267c25d91cf083201ac00782ad22f6191430f869f0d2200d401c852500c616842d986ab1136223445488a507760dd40d593ed04fa3d3a4cfc64511ba0dd43cb899e966701ac00782ad22f61914348881d241e47244b384cf133e27d601c85251aea27d22b7c61f0ade1b6c2d58b33043e278425d89e896672cfc1a78b32967f05a401a803722362cce367895c8db705a401a8033006e1b6c10f8b332236200c44b4b3386b60d3c44b46db806600dc456835b100515be32282ad0c3e00d401b868d062a094c13082a106860d6c5998b3f111a225c45186db03f210642b794c8967f01ac00782ad22f6187c34885ab0d56278440e8951083235d48e48a92966712ec4354b1b84aa259a587c4bb0c3e16a4829876694370eec4584a05877612fc45849f782d20c5434149e186d60d244f048b1a39e22c488349ad834a35d2454cd75115126964db892d033225524c9c037007221cc1dd9075031220f212cc259220d259e27f8db292c7107c89c91b4922716a4847490d82ba05547ca48b79de6056475948a789ce1b123aecfe124b63e2a39ec12b0e634bec24d46fba082411c7a046bd925a021449d46b1927e273450c819912c517d62d589928a830f4c23d429784ae189c25f85a9052d14ce32f816904be1522229c4bf28c10cae1dd9106852f0d1c8ec832a810b18bc91a408384be0bfc2294079807e3ebc04280830b5e27bc7d080791d064acc2eb85d325f23ed47ed8fcf041e144c45340858b66020a03cc0830b6600ec03c8ec6810700ec763803f1f5e4acc6c4809f003e020c042854107a509de9499346848f08cc12340c5a4d205a40624223843e2a0a104c649255102360468209152d02362f9808d15322a2452180990b8a2a2c11184d11d69088e5d08a8e811b09dc54a862b152213fc3148a970b462a2c348816914b6184c14b8533151a2a242e08223151e50fc25d83eb28421ef41a1834b122e1e2c3f98a2903e216cc0468a86844709dc54a8a890c562a445458629152e184c2fc85f5145216cc12786b10bb6088c2c984ed1ded1ac63098277152a18a454b8a8b0c562a442998a8d052e2a242fa8a29049e16cc6b78a930792105c321867b1f32497c52145f584ee2a5414b8a890c2605a452d8629152e2a2c3158a91040e0d2c1b1822329b613b427990da8a672a2424382238b46214c4288a8729b644d4111429784ee2a543158a910c522a5c2d18a8b10a6214430984d9151a121c89a8a8729b62a24111c6890776088a13bc2090d9e2a5a113c37f17f50826113862f152213fc3148a9502d2296c13b8a990d22151451485a70412171c544828b152607cc94087c928f62a1a104c62f1522089c2a28a290b4e05a452d81890d2216c427f8a8b0bee17d414b85db0a9a4b445448a87078a01f459485c107ce0eec3e48e9720b6082437042978c5e2a4411385451452169c0b48a5b031216c435c83431516090c1458a8703e62ea491b4277951618a454a862f152217cc6fa8ba1098e2a3c5928a86844f18a454a8a8b0c5e2a442618a8f150e089c2638b24844f2a2c3178a91150e0eec2618a8f08321a4c35884b70c522a540b48a5b0c2617e42f9853309e61af414b822708e211d497c899921aa3dac3338277229d1af65458a91150e153c549915b15322a242678b24844f12dc11345338c5e153425b8a8b1522184c2618a8f150e0fa41e5c5a5247d0a5e25b8629152a2a2c3178a910c262a3420b847f1ece2a1a113c4c3151e0a5c5434081895a) (q (ReplayFast.packedGroup 6 0x23c6005939491db002c9c948e98016478a471c00b25bd2376005939891af002c92348d58016246a251c00b0945234600592ea9197002c90a48c580164622067c00b019d0c36005830c9183002c48148bd801643d245cc00b23e122d600590f69163002c8d34429801610a2457c00b22b9009e00580269107170c44148ad8c061a12450c1ab11410836108820d1cdd22ae880837506de2f92454c08907e5229630e8e3891471a64a3248a196ca46845c1489d8c16180430385f9295d226e99f86b480df002c037489986d230ca44bc24f21150bae2e382ea8cfb194433e48938d262742447c3732431091e05482468023095c008488d8d1e311a198c6430661221e1b689568e070db4381420b8c3e082a441c643275921fea1d8af290f3187ca22470f8b4e1c3a113c657044d21ce31090c0864716ac19143ab8b260eaa295c5c30a55145e2e0851690d7188c86248638b7a312a42ec5a52155215e26691b490a30d9c5a9462d868a18b2426c5a527c5035e07f80d6835b07240d6484782d2461a31ac1691b7d0a8e0b482a2855305a415442a582d20a9203cc1690c6900f601e80789083093c1a893c6907b1a549e846df8d261b7a40cc623283d021e04391569003187ca3b47f38d264fea36dc64923a11af60b4927a8d631a4463445b78c4a16da346c37929ad18b6312931a8bc7162ca3345af8b5e4ec229fc61b0bc5035e05980d6875b14fc1d6459b82d24d122c2c2d1221115be1a58a6e8a5b107c22d921b0f221e9a294c00b28a625b228fc1431d89124e07583c91fa511b6249885288cf012402284210ca211da226c14f02963b1a218c76720c62ca2153c169054d10b623091ac880f045c233929f01e603e423692bc85ef158c6a440078422001a146c00b226906fe005936083772bbc55384bd15b504fe084827f05ed0316308828d254a147c9a885c70375028601580a50dad021647792e8810714d42cd840c80d71854310881880d3047c0624063846a08cc84940399e1a3c1c1188f26806f16e4112822b02fa067a01ac00b273251ca019c5af0aca4e82014c00b008a2262007c61f0976414c215400b8052002c041884d10c6003c0cc887e801f2104035800f001623448bd8169062a1a3430186831aea00dc0058035062a0a841a1802911a2153443c884d085e279c692402990a2228c00540118c420d1ca68400d829e05847c2400b810a06fc034803900d62314005852500c616cc006937d143e22d48fd898b140a2732006c00b010a018c2d98585007214944628029037e01a4007806b22f635d41b192e311d2287c45a91fb13160fd4508400b837e221c01488c500220d4491786030be611e41be8085001a002c01b803909be04dc1a0858d0a5a131404281a710ae264c4314011837e101c00888c500520d0c0df8033027e24b449f85af0142512a09fc033085a26940df85af28961ac4050c5f3174100ce042803304aa10b430d80a1027e271a216c8dd12ba27e469289e70add04fe310825505ea18fc0508037007226dc4a588cb0b5e1b6c2948367137615348ea40a18c7e021444e8037007206644d288c112a216bc36d8529152610642a692a8806706fc49686bd126a24fc48a89270b5e1b6ca25862104ae248449885f30976106431d894f06ca2562008c029010a10b49be83630b92143c007801100d616cc12788f10ad61954896905907a100a604281bf0016003c035843100c61614014891111724df49d992e322f635d404f813e805302140318585006600dc40181bf089a00a40508a1f115e4b8c1a2895e814306fc050834b112e4b8c45a444d837e101e9be88868053021401c8525006600dc401800f00d645ec6ba8029127622f4449892d123224c41fac68f03e616fc1fa402980d6003c8bd8d750072149401980371006021401488e3115e27fc50681ab115500a612a806b001e45ec6ba808500c6161401c8525006600dc40181bf0d1e00a445a888d1152229497181ab080e41342899088805301ac007917b010a018c2c280390a4a06fc0348033006e00a48fd89f511aa4b8c0d589551d3241341078582805301ac007917b1aea06fc01b8189209a00a447481ab142100a601b806b001e45ec0c4904d007e00cc74a803920d600d47a3862104aa01a4014800d0016378404f80f31df2375c7cd80a505de0e3407f85b720460f8c0e7890e886300cc01b8803010a06fc034800d001e01ac3168a19121222b450b937d069611348bd831f126a095421889f9031203cc6eb4431810a285c34788dd006a00dc01c85af0db614a44e08a090a9a19240d592a9211210c47a5462d908e01ac034842d26fa0c7c0198037100600d401c9059091e1fcc42682f521623d6431690b28fe70214441834b107918b621c88628b0707e4616442d837e221a042c1bf110e02142d8941504f313a49d94085810a21cc034806b260a21fc43181bf110e52744dc84ff010a1a5c034800b002201ac42b85a50776000c2d885c920b2123c216869307d2160c25c86550ad6176c13c83f325d2153c1fe81f10c5a266a216c9b910d509e61dd80390fe60eec01a80370072439c7b590771c9e10b421b866704f2453a3f9c8fd08fe439a3ebc5b10b92176a2c1c4b925b906fe0df87d70b0620f23ebc8570fae07cc042869100d201ac2d6887310c6527427f83bb1096) (ReplayFast.packedGroup 6 0x2b8453385010c82095c96687691126130c56b407590ee1594972835315224b941a9949d14b64b941a9887914e24b941a9807526fa2a6203ac87910ee15941fb949d25a22184972835309062a4c331941b096e00041a1869710b648b451485bb0c821a44311854d0a02198c2f885a703121f243e887d30f8e1e7c39994d5101e069413a85ef083610742db870f1486408408481f302f20bec37082170eb201d4369427588fa0c2c3298717087e094c13a82e505d236e433b487990c2188c43b854d25ca0d4c2418a930a020fdc324825510fa1a4443c92e506a6506c2618a8e90fb21dc2a6886125ca0d4c2418a9307ee21f444f85f10f921f1c2178a42913f2c8441d8b1c90fb095432486230a021a4c43cc4190e2e08243e485f115ed21de972835310d22a64496886125ca0d4c2418a9310ba1904a0d84b7151e10643cb8a8890e3144c1f1927890d34b943eb83871bc12186972835315152176972835306ca378442e8a9906f2290a42ec3651bc20dc41b68a5690b74b941a98a7090ab0da4542484d897628ba422c42109ba235425a483991261eea41bc4f902e6235a40ac28d25221a22406c129052d1ffe0d585bf06e607e412d894510291e9e0eb890e860b097c18282a68a7f209c29f835714dd14fe1a9913706a64b9429f81fd049e499c94b911e8a7f1ecc4138adf0a7e209c573453f8ffe203434987a7083214fa3c6c78d07f914fe4138af1031213fc29f87c9246e2aaa406c7a7104e2034542481387763d3491b480d8ffe4954094882715ce06244268aaa8fff209c51e47cb86a61aba3d9c3530a4d1e9e4138ac88f3b07a40f782a686cf0d9c008474f84ae259a2bcc1eb03ce0892131c7450546098c8bd40b381664cd22bac5790aea52223a6c5070c5618423a2c25f05451ab60168107015e1b5a30bc36f24b9167e0f282a28abb3a84109907089074b942d884828ab7116c6664535947229ac9668a948907193c2b08d6f07223aa222dc5bb16b1113e34b85c70b62167a0dcc1b90ac6515a201c6170d5a19d21ffc69326050dd61be8de080a31f2c402400190ee1d34000887d06ea27f43158051143a19344d188e108064804340868512161534177830b12720dcc1ff44038b7a11f424389c513ba105c32383c909ae251c8c2854d0f4e18248ee8c2f1271100626c80eb22a6100a1bac87d000201441ba43ff84aa475a1bac8770a020dd432683ff0a9a15944cb90591742274c43189e287ff193443b83ff136a41645d0922f26fa274c4f189531256191c43c43ff8c9a18ac3408683091a0c6c955852486eb1a3c0158031140620e40cb88b31352239c4c485ab03e60f9ca3d87870801014642d800100a221c2143c68f0832449c6e0405190fa1594028405385de1a22028c87d0c56182443b828700021354320805124be480c45d405189aa0f242dd864100a60144416882b0f2247743d285350ab61e043d9837501d6530445d4375809e014c22d8459082e1212187c37511410a1e0d488372756065c491889f0ffe233a0d4c4870ca21fb2000c855000216943a68a1512321f443c6802b006226fc25f83fe809b1944a0b400190aa21dc1438001009a169448c87d10f1a0c3c015803107fe12dc25f89ab135e121c3288e5509ba23bc96d404d8c3a169448c87d10f3e06a448f8877009a18742d289190fa21e7c0d487c921f6272c2dd840389b244ca187c02b00620fa425e8402835300c401681a8809b169448c87d10f1a1f243e387b70c9a01346058ba11329013648d8b65097e23240d5891e80034df4143861d0b4a24643e8878d0f3e0c3c3e9874f0f921f1c018802d000201340d4c4bf03510136223861d0a1e272c2dd804d078a113c0d2855d1321113e329830b0062000c3fd89490f3a23e40b4825f255e1824174867726b2357a026c30b244a0132000c30f061600044e589ab0b76121c909804d8d1223e42a6879d0a6e321c4a44001809a013c0298051005600c425f8403123651c42bc847d09061a243d9854d000214d2187c5e70c824df44e584bf28450a1e3a682870c82191c3248a1d13ba089c49c42878e9a1d1449c82870c462712143c5a5005e00c428c87d10f3e0a1c22789c4850f27142d28031005e14643e490fb005621744f6883b143a16ec14384c722650a1e47086910fa61d3c3e487c721f6245c28081ab06ea10bc721830f0a9a0a1c344831512151d163a6802b005e271442e92370c4627b43e487d121f61f1c3cf844f0e8a287426f837f24191d1618586890a9a194c342874d11c220141e38813213e2772227c031005a11f42438441082e2772143c3c7005e00b431282550e8a0a1c22782ef13ba121c406483b89be4eca3cec02f005a0d1ca4d474d90fa24b4434892d12621d341fb879d108a5264438479d90c20fa401580310972189c493879d0f16100c2d6883a8e9b00bc016897312f244ac89b9499096e0d0c1a988f312d6250c12b874c92632154496802b005e21a442e8860925b130ca0d474d8832189ca11874d0511249e20c942292430a246e78216923700ac01893fc832f00cc2b28197118201bc18e8688923300bc018861d0a31002e0058cb6922b002c633491180164f6a372c00b0dc924260058b6a9207002ca15490180164692135c00b04d523fe00593ca81a3002c06848fd801646a247ac00b271d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5247ee45438b8e158c2a1414b9356052c0a48f2693573f240a78ec4847700540098043008a04dc11d47ef86e61fba4d4c0450086004c00a81350ded26962dd864116150c5e18b806e934730c458e8c53140a2eda4cfc0990ffd266e8868616932f2b244caca3d14de2aac5028ae693270074a59495da73625747ec81491e6526460ae8ee893172aec55b8a89043e29d21d1c3a307b60f32444c77d07991c063808eed1f1e05547f247018e023b5c0a48f7c8e03050c0a08ec0848b21244448245029a1c023aac12b0ea9260e8189036909304a4424497b8d2648aa09fc1d3027d091e0e5824692f3191c9ee470389a21c0a486c1071219113e284844e831b07240c6404d890e01324bac437274516d62da919a81a3008406846df8b8a1b7a041c5bd010525ce34994bc92e31884671496b86660e7a4afce631b5e051c6cb495d829a054476248339066412a478c06f11e21e720dbc1b705d1256651c8a29043e289a4abc8d9096111b6236888a92a73364178c2f115621354565494b99ca25264a484cf099632624a4cca309aa3352150c10d02023eea148c2a105220a9213dcf611ebe09ec7a4493b820e3d7a492c02d1249248e890916706791f563ea8957028e05347c047d59fd23e4c0ac904a8ebb030493046cb862a0e82364c6c90d96180c922475588321cc228fccad07d633b2052c51f01491c3e387893a8e7b0dcc3aa470f92963d4c13d8f44847708ec3ea451f815e248a24ac4950eba050c0a08ebe8813107c39e406392921c3c28f84088073018c01c89532141255e80e81411fb125567c981611de1254e11c907e90d721ac41f4951817e53624a5c93b050209f482a49498e1e3e02479c11911e5251e5778a95068e29aa031c063007125160869176845b161c2cc822c9287162c8dc493f83ea4c9249dd057212e09fc7aa49398256244a450c041007e00ec782489f9272074c0ed907a8def228437b475d9daa05247bd470182a23ac237bc75d113e3b240b08f70814302bc380409b81421bdc04d4939a0ce075486649358e36063a498c04703be01ba496c41f2229239e0ed88e692573dfc0a59010924f055475348a1913e22840a7814b1d6102964938ee3014a3a32006c00d02923ec2493c0ab014e39ca41ec64b107924660838918924702a40568e6c923f05440a48f3a923705247414919821603fc7c8490d8202043c79b490ba6aa024a47cc50d0b0e183490882a691e7031c07b48e787ca4cba470c4cd15f9233e23580fa919318ac88c41238c0e17f408a812308e9148e29183c483a3232484c81d120cd23260e981d720b922ee20b84018c86100245bc3e9220922ce7738fdf02aa3e22450cf791fc20524769489f913e056c0a281571d65227e3ae814302823af2424c889109205040a38ec69113222442488b691133b247b881631fd51ade0cc8aac85230a4435b487d8a722a4a3aac1ab09ae0f243aa487981d63e9a43bc36d06d22902435c85306922212434c41f21f24c32430c3532239205640a88c1051a09441cf485d824206fa24dc41f099a126a42dc37906e2290a3aac0990b8a474c61b87550b0251220bec17d033521460bd853d0a4227bc1d382189093050c486480f8312525c91b47efa0de42ec13f8f628fa7130c7ce47c7882e192c8f547598c46189c533473389961d9a387c0e9081205040a48eda8cef401479e827f1fd918a6022804705c50ffe1ff87bc8be304ac9d7455d87d6464221fc04703c601ba20ecd2515fd106e91b8ac88347068c968831b0d110fde3228a78857f3d9486890710aba0afa194c0990f250bce26984db15610bc626584cf155d0afe1408a2484eb28d41a28a668427084c2898a3484b30dc4a20420d841a3be41078e7482f3191415f407585e248b40bc807510ba506c25b92e50686527424183f709860bcc12c8a25145e189412b85a509fe1a5451b8a33144e192420c83e9112620643f787890f3e4e8c43542598d2a07d412c841b0ed609d4194441b8836297a179c2f102f201d442e92e506860fdc51582f304b3095c4b292cd0a9a1dac3b48689122e1d2417782588837169c1f3941d066a2d2a179d49d14b90bc6279941a840b007c0128204827b4d549ab813c848b3e0c0a48edc848317043608b8308b61914606417982f2159443493ab00ea2174972834309060fdc9648245144e288c51e8a370c8a34942e181ab10a21dac8f0920505de46048ee88311d520904721845b0ca2102c2288b2a848b0fdc0bc92e500ea4b249d5885d068652741228329259a09d612d8a58848b05e42b28869275601d442e866325ca120c0008343293a1dac3b491dd1bce0bc413a8a59147e29a4424825b0c8a06ac4288583085e390c1629021048a0f7c081927884eb198c241949d25ca0d0c000807502f24eac2b288690ed64774178885d051609d41798a79167a29d2179c5650c521f6213ac85d0ed2379c3318483293a4b941a1941b000201d40bc93ab0aca21a43b591dd05e2191412b8bc50f163f8c13a83b3096e2a9455a85ad271509d60d588510b0610bc721902105e6091413a42f1950a2bb44448a5714de19242df81ab10a2160c122842f236e0bc4179827587be49e20bcc07510ba527424183f7146a05e45738ae114ce4df443492cd14fa293c2a694a882f32b041fb8a3500ea2174a0d949d0906) (ReplayFast.packedGroup 6 0x70617680350baa012402285070a12219c440887510f6153c27e418b800a062c261823a831700d40028049008a17fc2c7860b09d2322c279818b0d8a276c0f689de834300d45a08df081cf1834283850d0d02068206cc00308720f8410e80d8812f166430685870cfd001627b84f309d2025c2ec80e7049e52fc45c87570d0e4c3c08985d9006a000c018850900aa4c4c8a68005038208b40c5898519be472c93e40e7812e176427484f309ee141c2868bf320da4e1c5d8822d01ce0944127819d0c0a08bc94b8a21042508be5f9858f0bfe1b1401a860b0c1a17dc5b08a211b5636c46da81f78cda252a073c0970bb241b411684f3176213a427b821b17e600d400183b30a0e0e1c1c8822f261e18146638a211a4d025e01a85870b1e025c2ed87eb00da07dca4e80e683ef00d404b85870b1e176c3f5806d09d2165c30584c5254212d204bc4e909e613dc01a80030062163c2c38bf30bb62ea43f5894120da071c0f48bb10de6025c5e386e70e1a13cc27b8bf303ed025e2ff860b0c1a17dc94b8b61178a025a340c681054907b636781ec9443000c01886e9843a243a0fbc17103ed03b621c86e8806b03b427c80348beb0d242fa47a79bf237941198d448a17142c0ed81cf1ba1142e70981cd1bd500d628585ff0bee288428581eb01da049417782430f4e17fc2cc860d0a1217dc01a830b07160ce4429884f260a23ac43d4945800600c46d689451c1d1e9e28585ff0bee17648fb41d5800600c46e48d6303aa399233fc2a71665142e07684ed17aa161ca0a850b0eea25b40d38dad1cc2051c6ca450b81da2f54284850b090e0f6400180310b2e182c2c3941509da12b48a8867f034e36b47078e531bf224ec10e804107b61e9a5eac4f301d924f64728a0f0b0624f2116d13b0de507de30682a717aa07da109c22d0006141c1094bc7843a367c0568d108d03000c1d985870a1a079c90840ed8bfe17dc342831d0bfe14242fb86810a9a07bc037906d005221ec176886710be216432380ed0792020e1f3808297632ec40014687978e1a1c6d54bfb808200ec69e4bf39ac24cda5f4c87510de2164218886497ab000c1d98d4c97a7330c6478ccd10c632ea5e8c0030766141c2848dad1b4a35a469386a719ed2f3e0f482a28427366c6d28d11042636d25e3c111021e36825e2d23b0989038600a80e09753163c2c38b410bb5175603387ea81c3019407045cf8b9e17520c0c58d03022ea24d5c9ab178a3b940aa8f86978b050c0a08eb8826f02242558136977f2ee433890b8977319bc33690b28c6318c481546b3a8721aca5dbcf7702923b425d5c1e317552ec61ed83e11ca1108ea0084f908452ebe89b8036961b18fc58644778ca24e2423b4ba9a2f60bdc0e2493b9752043449d4ba9a05e04247a048cb88ea2c1c30788ca961b18ec6114b0984663c6a48cc69d28a124364868918943b165c50e4b078be617e423a4a1987b60f748714919923228640828f34960b2c1c5848b0d03322c12464c55f119105fe0bf833e833707a40cd4b6f971a2d740cc8b6e9713046c83c483990723a7243ec3c7079221f20cfc35110824f140cf4b878c8e192c6114b6b8c962c6a5afc491034d179e0f983eb0d262d7c2f385eb220642f25afc3eb0d263a6c3cb87bd0bca38ba5acc5ab1c5d2d4e2ec86889697190c4cd49eb89fe27aa59fc25f054d0c5e0b483170d092cf63678ca2966708a41b14b1d8486532a22bc3c91f310ae620b83c90c8e207c40e91dd0f4a504441a8b65057215347cb84568897187c30e8c448893112c2248fd090d3107c31e84c907923a6c43487bd23ba19b441a4aff8792020a57bc64b04b635624cdc36f1336201a0eac10703a909b6100826d0305026e01d809a949f08d411c9080946b180c3414a1f8bf218043414a1d8d36162c2c993e694373b9c0ae8fde870301c41c04a19921a246479f4a17849e532a251c4a3096526be0f3819a82af055c7938fc902aa404a0abc9af1db6055c762492b92563f9c81d81571f211bbe3778a0d02ae3b1a50ac0ad03ae001a2b3c56700dd27d64fa8ee493d327a481d89e91fce056c7774a118bae174404e46ef82b62832003c2110dde001a506cf29202a05547e54a09a1ba3f5c0ab9018940b158462e41b78c02183c0db4a038ca61a142fd82e893ff097c15249fd9e62050c80c49f993f205145df49f9a02a053c76e49f59fba056c81642d781920b5c07d49ed8286050475d492b9f8e24aa4f4c9e92022050c79249e9828a053c76c49e7923e3aba4f2c1fd2945246e748891b1cf125567948fcb029240fa47ec8fd054902860eb80a08297052c4aa903c93c70a341d045798ca64dda115c99715e507ee12785b3100608ac2bc81fb033d278654b8a6d068a28ea4eec37706e229c24ebc87714860de44eb43f78c860fda4ebc373150915be579856f147927560b492ce91cf044447349d38c3e18743108bc693a30c2c34449cd834a2fb24e5cdf10d110c26184830700dd271e1a4834b14b5088e54b822315dd21c627f869504ae4f94883474f8d2a1d3a18cc41710310c5e18c831683ab075443849c583f6009a4e0c3eb1c3a42f24dfcef302c23e524dbc9b715e1088e1118af2937726ec11882351d9526ee76982331fe526de5648a9903322a124dacfd9286640724d7c15b02c23e024d5cf751d9e)) (q (ReplayFast.packedGroup 6 0x2404438818b06ca0e1c5378995148653c4a3e82f504aa15348eb8aec908b0884262832515e22b2427484b7252e129c7d58845136e501c3624845955616a455d83e70d1e0c84342818b07b62a142b7860b147a290c537881f013238bc17a825512e21e2c4ba8d408d8b108432f92db08ea0f4c07886c487b71a1c4444325851a4e14422804d0d120f4c2ec8851280d08862748221098a12dc45188a90d9e0a541ca8aa7156e2314540889f052a0f6c19248c587ce22b61bb87930132294a454cad515922aec578847f09ae41244bf89fc914713a41108fab11461b3c7d588a3052a0e545538ab707ce294c452c3790651228e56a8ac915762bc423f944d14ad1cfe0eb873f05f5227e47191cc85db1364176488990a20d3c2e885d7118a0e6a438c34f1201215620386711eb91fb633f8ade861b17342e985d90276468c09c88a9000620545f04221896e2154329830d0fda1a242a688710441215642a8883851a1a2242ac4b70a9a158442a88718ac215942a6828d03ee37c41b2834310e22ab454d8b4d156508865648abb15ce2aac30f83bb07ce0882438c871159a2a7c5a68abc90e32e0c416882923ba1b6441a88a515c1215656a8ac9150a2aec18d8aec90a325ac1d0483d8a0207e4715400380064ad22e7c0030b9d205600189189027000c5c447eb800628423e3c00313a91e9e00194908f03000c9ad475780062142042c003010908660018218818b000c062471d8006228a299c0030a6501a6001806880fb000c03e45498006152233ec0030cf91bce001911681a3000c06846ef800645aa163c003058d0a76001829c8dd3000c974446f800611ba36bc00325791b3600190728d8f000c960409d8006027206fc00301bd021e00180868c23000c30846c5837201ba35ec49109891a1e188831300dd1a16133837b0612197c1cf82e505ce03c44984681a6fa29ea33fc6cf15b519ee01a8aea8c1b290c52593ef1481182e51e91cf14dd111614d925e814727a4051892a863700d48ca883482f30f242224053885e06ac2a6805302f1067e1278351033e0c6c1d0460586f2220a192c3950d222a9c54a8ad1156e294c2d483e7170607e40088099105a29ac4128bbd283a05a40d28ae3064a2ba22ffc38b0d1117de539821f154d0a6e31c829a8bab000c1ce83a1058e0e0a2dac78126dd10a600f802507de10a22ccc34f108d02862f780a08b2f096c39e458f906a2e622c3ca61002229222bbc5c106f2179a2bac5ab0b5228aa2acca39069629aa296c9c714520d1c5124529951a0d1c53142418482116c55a450d903e205c71790fb0bca497a285cbb9177e436222bc41708ad05fe420824f06a207f40bf83a08a131fec185837b0d121d4c50245078d9e2aaa27ec255286d132653d84cb14f1128e4f38f42880f101c9fc8151029a3b0a203d17f20910f6e54a836f14a50ece5ff8bc305ea32ba1cac6390c862b42176c4db19310b5e16b82ed02be054c0b38ec885db0b5c4fc8feb02b63bca16bc2d705da26447f042ed828e054476942d793f240fa14fc2ff13fd0a5626d84d9155d0a1e42a8a988477184c342422f8bf622b2116c0030cf6101a10ec1290ddd086e2518bc88427189443841f7906e20520f6c2d70d7906065f1818083ab096c94541c18c722c320d0c643170d062e1a889e4830f192c4b1411d84c22452076c61b0b69039e2bb857481b3187c14340d3899214b2050c6471de9025e1b4883c80ab0434050400d82de003201ac4d70f8d001e31188128007025c0e08002800b02b40034003800a034c00280350006165c30581a709e212b201ac00500aa399404b80051cb6000c01a85ff0b2e182c2788df5095a39849c381f680ab015404bc4f90005015601a8003000a17fc2cb860b09e221746fa84ad1cc24e1c02a894a8103222436b405f954e0eec5714055800a396c3388e0e800700d42ff860b000607042768c8b1969000e00280d300aa000c27685970c16001404040038b1e015400280030062161c284850d1b5a08748368e5300820f6c02f8e650bb623a40c38e0f1bca142c086866f0ab1017e001800520da394c1ed80411b5a087401a803116761b343f589411bf2383c0e381e9021a39c48348d1d251e1e9a02ac00509f641b400185ff0b1e141c284805509c24b4c0d38e531cb6017c6de83950e3a2b341dd8a9e80bf00140018509012d0156002805500be36f498984fb006a000c1d9860d0a0e161c284850d09ca25b408e92a1263e01b4151856b1206484202fc00509f6039c00280030b2e111c72a81a71b5a396c6b1843900be0362073cbf320da2ec4002800300621664272896d1f564a5c5fd8a13294606840738bd10c0a1ba202ac00509f617fc2c7805509c24b4c363918301da36f40d38dad1b2a05046c140ed800a41b40018509034e394c72d80979ac610e438e4055800a13ec8368bb1006a141c2848097052a36f402a9313262a13944b692a1263e01b4139829f0ad64c3c076889f128903b658c8aee812f001427d906d0b2e025c2ec822d043603b472a81a71b5a396c732821d0cda0752076c00500060ecc272852904a2093c5a188f906c5025e5f9906d1762001401a80030062163c2c385db17521fac4a081c703d21bcc04b84e5034e111c6d68e5b1ac608740764097800a25b42949297012d00160c584f5000a) (ReplayFast.packedGroup 6 0xa2e2cb8ab684eb09d4a4e85b10b924df441380750516089c8ad91e706ca00d40fc82eb0c5e00dc22b84150a9a1f5c1c384e90d71115e22b8ae2806f52742d8869706be093c17b807d006d115e5358a390a6a0d144b285a703121dac2a68dc722261f5a175c07526fa09d4145822723ce0d9432a949d0b62172491e8dfb05d60e1c2ed854d082a29ac51c896515c5105620a8a7d03322b0220ac415033229644b28a26882b29844b28a2e851709d4a4e85b10b924df44138075011a2a545388a5b152648f46fd825505ea19548f38a2906860bac1c38a910b6e176a13ac8271372416413a8a8f05162a1a13ac07526fa209c2e490590a1a26e4297949d0b6200d443b8415068644dc35c86b5277e17cc13a8df5114e131c27581790ab2153c5f4441583f20cc453b8a7b276a29ca198c1f90c8e06ac5b9422795d229fc0cc8ac2806b290c34a85e1044e292c1988a4d082a137c0c9915b14822944325825b0a02292420b87fd0f4600d452344158916290c4218a57082a2034520441594ae15b45238415044e292c5218371170620a4885882d0ada288c96483490afe1ac45224415849e16cc90382271496290c1b88b8309b20c2c6b78a4908ae2942198c58726fa295c42d858726fa295c1138a4b148604ac2b688430662105412b87f7147e288c17f888d052d161e11385e10c1a2922113ca430b0e29342b6888914ae089c270915b1482291c528825b09a2140432480d9149122265218587149a04ac2b685e109a622244898a449113290c2b68347147e484c90345878b0e089c52b856d10862224340888d906e481a444c587044e295c2b6842109ba210c25688d5240d161e521848b108621dc520858714ae20361c1821f03ee294a2c3c587147e29142b68a4328be20345244587a42614cc2c38a529007093c4018871a73a01f2131cd7f04c5215618a82968c7b0e5456a863d15e121160ff89c48fff14b44f047c182a2286a3a6c48911711d0e26884d319611c46a208a9889cf139c0bc46bd8e861c4405c46b783f22532352c5c308010a1e4ee82868d0313cc0bc467ba8aa0ba22fbc6cf173d179e62892e1054917568f789130256310a2c0c5a90b4631d222dc5c513d50fd60fb842913c505fe320845b0f2e20ac5f592571775014e2d4817f07ea170c0298c8d0bce2cc2029c5c307d2140422d882d105620a48ee8de72356223476f805316250fd66678ccb17960fd459a417f971e2e2c5bd8b4708b620a48d586d91386473c094817f15f5014e2f78052894f18fc925400f8256187c12b83470d56003c40b85812441101e2fb8a8686c32a2c53b821f1589001e0c4800681db1ccc23f80ed0f75039e20c80e7161505e620384c303f6129c0bc8a8f157e0d8456d81990d010d8603a840682f3129c20381fb096e05e420381fb094e416425b828b0baa4edc3e091e100ea52749be83608bab2af4a4e937d00ea107c5308a77158a186c31f911485172a2c546937d00ea13345388a950ece43c48884179950e2a7403a8aa7033229cc601822715360a2c5528179153d0d861b0819914b2095c913828a86c304ac54087f5051507ee20384c3094e0d845478adf05e6130ca4e807503f6299456d8a33068a18e44cd828a86c3101c25384b703f601d4a4e83610256175426983710cf6106490f87c123c2388429a83430c72186489b93e904ea095c5928a5c8cf7134c0958a9d14c228bc1f491bd292917565558ac914de28f412b834522450d8603a8a99150e2a2c54a8639291e0a2a0fdc3610b6248f4127835f0c5e0e8437681fb049a226c00e8094894f101c26184b7094e14fc17985d515422afc519807515b618e41ab8a651dfa2b5c19587c921f6497c14545d5894e175433d8a2b09a63bf455185a7051615dc54d467b89a6129c3b387bd0dba245c41780750cf512d631784b48cf70d5c77e828b24be18e453585ff94720cac57145d5953a28bc1f484d30b5a01d456286390d223bf456084ff0516170c92f81f3220516de2a685b68b5f14042df8714896b19742d744a786b24f142dc81fd24ce4cf444d81e5264d101e1108407094e13a46fa8659276641648ad897f048a4b8428684b50b0e165c04c84d7289a19c478c459794ea1adc54445879492290c0cc8a408ab3294c55b809915d22a0454a8a530ffe2b6a203c22109d212dc25390591bea19647d58d3920b24ecc6fa86590a1a382c1b2915b096a101c42a8385130514365688a79157a06645464407880e12d442a847f0d0e2b1c54586a50b0d12d655b8ae915022a542cb8a52894f13a423c822088a72ff465581ab170110a62ec85fe8443088435e84b715ba2aa455c83e715e6136c563842915de18e44528a5488530f9c34d8429244a194c1858a6d045e1a249c486270e9a15341e58ae488530f9c26d85c11506480c416882b0f161e443d292cb081a2b941e3804d228e19ec569405180a22ca21edc64715fd0c96a038428852f093c4484221896a1b3c25a8221098a0c942748aa7158a2adc26d83e7052e10a4362829b115a2a0214bc325154e108434d84e9096e04a494b84a707b62a54a03837108a60a5c362895914d6093c0b4835b0ba90f6e5538ab707ce16a426d868f03160f6c51c8a530ab2143482744b584421314192842109d22b245788845085212d436288d9143a26dc54282d70642))) (q (q (ReplayFast.packedGroup 6 0x14b2102c23f0322038c1bf837d071e0d94131915b228a25fc271820484c7137c11f41ed8b920e3c1c3838b047e25fc1bf82630322038c1be83651bd207b4102c25b006a07e410287f509be2122102c2430ed61da48c08de7047a2abc447824f040a2ad211fc0e3047e10741a4824f1465107682c823f0322038c1be824306ca093c20e876b0ed246048ee8de7085e07e42c1823d1942324c4e68204885f096c5cd8b910c7e03ac5f682c1034a19bc102858f16fd10768e2841c856b192c496423f8322038c1218365049e0ad41a486a720b204ac12d823f03f238d43b5876d23021b7411e849b16550ad6071812b032203641c5838706fe0df41c786990d760d948d887690f4a41642ac84c712fe44f425e82b50da21f1438981391fbe3ff4768810d17810ad615a8d390c6219c442b8a9e856b3f7c7fe8ed10f8219c40a4900d201210b47bb423f82562be44708afd16020fac325841f0c2a4d720c8c1910ada08fc07180d907160e1c1bf837d071e090c1b2824f20b225fc26584c70b0e0ad45ab8b5516a22bd4095841f07d607d41a48dee856b07e415a8b1717f20d2411e8099085d0ad60fc812b0b6e0d2458882b5162916de0fc888710022fd22cbc6d71c21161e5ad8c19181e2ff40fc857f82560ad620f82b48adb137c11f80d907160e1c1bf837d071e138c265454188420e3c29b9343064a1502265c97f0d3e14dc8d6824f1bea22e4301811f054a1ffc4c1442f9dce3c4439a867122163c743fb91ad13d90eae3378f14856b08f41f587b90e6908fe13a837f1505038e1bf837d14e2038c0c8c0d907160e1c1c782511182272a071c0d907160e1c1bf837d071e0d9415a80e3152606442ec940e8323098c32a915b12fe093c12190590d02137c26581391356018c353823f05ea31340c880eb1ae508fe5a28bb518562eca102c6550b921a64a07854b07560f4410285ce83232db458f8c3f18aa07cc2d586de81c70df415a856d0d860dfc29791450c9241645d084cb01c62db46268191187e3154075809901a5038e1c5838701c62d9c5b18b6901d6218c434866f0d4e3eda071c24306ca06ac071866f0ce208fc21780990fba30e461d87a910ad15b696c82b501b20e1c1bf838f0d3215663408537235a1fac2a7c95d0d4e260a29bc17909f5132e34c84e101f6023436b42c5834e018a131c1df04c50ad613a837d152d038e1c5838f204a038c7d58fa502823fc2071d0251e0205247d240d986fa214c1c5838706fe0e3c1b280d9109e172c12180e3058a0ad446f819911990b16505819913790ad60fc825b0c9206ac2df84cb0e6e1cd46f3910b058a38d402380430569038e12d85cb008e010c03a80e3141e239432481ab0b7e07e426587370e6a379c88582c51c6a0ad693981551dc1038e01a83470c9a198c12d804303f20ad432488eb035616fc26587370e6a379c8cc910b058a14dc71a81030a9a076c17e86830eb605a437c80e3284a050449342b58b9621ea06cc5cb07160e1c1bf838f04860d942b682b5127a03640fc855881b3096c2e58043008a236c4c18649098e172c46d850109be231c46680d911a50ad60338075226e15ac15a854f0cde15fa2a7c9fb0a9e282a2bfc043008a18c22a7c5830a9e237a15ac047008a42e47e282b5211915b62e58043008a019c1c3837f071e090c499856d127a01d489b89370ad624bc2a790391e4605247e2456d86fe090c45f838f070e093c44a85ab03f2172c021804506ca15b449989830a021b0c5d0891d0dbe24a22b6c1f90b9615662c18d250ed6460411e899c8a6b1ce43c0450d8d1e2d62265c39b07420d946b844c9808a1d92245c37310f1115e34a918e882b03ec06485e687ff490ca3f876a86c30db41bc8a98806f171c1af9137006d0baea47803481db317c01a40e786e2134c4d2400781ce01d413a863d24aa4e0c1bd924f0a7e3bf4094886103e200d425b84c30b8603b40038ad7291e2a8a003c0e7270614fc77e92550252493c0f8837b10c212dc26180350b8603b427f8007153e28c44b98aca800f0dec927853f006a170c43084c3096e07c492a812922ca4e0c03a80070c0a2a82003c41709fe16943f98adb14ca28cc23f800681db2af454e8ac116462afc3fc84ff07fd039e03a82750c7a039c1a9853f1dfa1a441ab80ed14ee2af45308a9d15821ecc55f841f09962c6c3dd86af096e3b7a076cefd0a7e0d4c03a80ed150229e45398a7d2262149c53d40ed9dfa1d6429f869100ea09d431e80ed15a229ac5538ae3082e095427f8b6b0e2e1eec3e487330bfe087e56d84c30a8903b677e835301da298c54f8acd04aa149c1dd85a509fe01d413a863d15960fa425c88930f120ff2076c47f082e14fc352803481cf039c03a82750c7a26dc286808d152a29c45458a8701da2a448988a8f0986518a076ca8700ea2a5489b949922560d0c52d84c304aa0bd40768a8e81cf01d413a863d064226dc2868361293a087c54088ab14d6096c31382eb15c644ac25b84c3080e2b6c4a480e685d7105c34a832104ea01d458d882b1706262a10fc275064201d4a4e850d136e0d8420b86950c7a087c23f8a5904ae105453e82eb12b2151425b8819080d105613a832100ea52744db821f14b2095c1b086190c7a44ac25b84c3080e29ec26489dd01cd0bae12b86950642259c3b489dd2599) (ReplayFast.packedGroup 6 0x86a249c013297d0c26009830888ef004c47841f7802607da236c013106d065e009819688d7004c39341bf802606fa233c0130949002e009800a823b004c08e446580262442209c013112d0fce00986e4872f004c484438f8026240a1aec013120109ae009826a8523004c2f1428d802623fa124c01311d908fe00988dc841b004c46b41bd80262342067c013019d058600988c081c3004c45e406f802622e2033c0131169019600988b0804f004c0134049802601ba023c01305190116338901a80870cfc1c6822e803305847c14017829a3ba200aca1f0491004e11f83650092221403280150026010c022806704ea01d444588810c72005c00c835d06be0d4c425883f10a604d4966824523c200d4263883124bd006600b8049110a00640218045226e219443a83c310b20eec24a85270379005e0248885047e019402380130032010c0338389071e0e3489b886501c221d41e1809510b20eec1488baf1096005c41f870f041a062474b906b0702414211fc397047e26a21cbc06500ce08fc024888504ea01d4236862905fe212c44588530d2e0e5c1c99137006a21d400b836f257220fc4388bae847f010c022823f0dee06f402487b3110908fe024888510c2001c27584f509910126021841310be01142328245047e0124427423f802a004c09a823f1116104c01a837b07e5119611f888b0092213c2328047008a0c2c27c8a0280930124209885f047e222c26d804508ce14e4000887b0926219a233c23f08ca222a209c23f11160124233847710de104c26e8866882711ac263823f111613bc42f8465079216ec42c83e70936479420980991085126e3ee882f106a480c2a689d1109d11de11f888b094e124411f92ee88cf119c43d446b898e08fc4458477037a137442f88670c8611ac43d849b24be210a24dc3c9047e222c2e0882d0f2221641f3840c88ef11dc235887a88ef11dc11f888b0936129e433800108c9126e1e4885e88ef012402180450e0111ae11f888b0092119e29c84658d9e220211fc69f002a004c9be884f006a11941b2806b06fa04d442985cb10f606ac2e48699008e011482c886700fa0cc4075886b1cfe3e8c7b98a15047d11962e5887b26fa213c01a81ab1c164e3443384df10be25e443744319dd605440a68ebe885f136c2688cf2847f096c475823f23ad10a626f84b1095e164c30092d2883b170c3cc43f3813e1a321dbc59b0c210c5e095841f04b60da415a86a30e610c361bd91af11720e72182c4eb09cd0bce8218f2f02923f3a14ecffd02b23eda149c74d29e213cc72a4265902a1e9a131c59708ca46b211fc54d163908b618291ed078201a2105c5bf10790746063917c8347045462880f304ca0a9207bc0bf01ee4e940d141a985e62b7c2688aba816709f49b380b28347117c14e419f82f21324433417f82fe32fc25f8ce882ff12f4664413d84aa19e2072d0c704fa3db2041c17300dd014e25f91fe80a3018c19990348003121c32880010fb217e414988828003121c09e800109ba020c116400180022a8403a8051000215840d3805318fe31ac630864108321e5c1bc8b7880a7000454e81a9027a121c328831713a6131411684f1098e069c02886930002158420c81f704c60d94342817f1549014682c8001035231f403a8c850b4631b409e848718c6082c1a1823e800301d4000404d8ab6334a000c04d098a098c11684c7090e069c02881a9078a04f43318561000215a482c83c1106e484c0cf830d034617642e985cd00de07dc284828d01fa0d9404e80e503a2070c2358dbd11420edc0298ac684c7121c09e85690ac2416441b921300de07dc14680e501e20e0a11fc83707e908b624385690ac213ec47a868a809b04f42b08487009a13741e993c9010720dc0bc4051827a20dc13184c7047e04f42b0854d0352416424383c109d2506c3e7822d051a11dc1e388ef000607c4041805119de33cc6758ca70b7a16a44f5405187e6327c0288ca087e70f9c2e0840d0f1e47948cc876f100a339a041ccc1198a3224320808281cb11dc09380e507a508b613184e9027a15a403780fd090e176411f81a9078a198c2b08001078208b42358113157e42947ad81d710da0ede37d90a5015e243c50c83b721c1098e09e8837027a121c29b423f896e07b6a0d81a6827b15a42b0854d0352416424383c1008a010c00c801300ca132423384c707e607b427884e90006506c0f8823f04c604f425e84bf136504f6031814b066e04f2131c69112de25a44c0897d12ee12eca2c85c10a02168c2ae423f940227244f88431130d07b64c789cf13e610c4503419195062bcc5698ab9061e2baa06cc437090101ae06c806b0322123445c4191885201aa071c48709c213ea035c27500d60d941be837f01c606440f6823f16de2e9211fc243047e096c0fc92270ed6460411e8caf0332323a11fc25b173a32940fc823d0e6a442ca048e34840b03ac25341ed81b20e2c1c3837f06fa0e3c26f89b90a6e07b48d6824f04a22e844bf8603130601bc08f82a50ffd07b626f915b01b20dfc1be86570a82517a035c23f06fe0df4102806b26fe03ec44e8d3926f6006c25788fb096501ae071819103da081425b826300d64ef2131c37d06fe098c20e84b701d2038c0c8825b06ca18842fa92230ea2129c1278a38883b093c5824263849e)) (q (ReplayFast.packedGroup 6 0x37fc4cc81091aa9085e282850103620ab404f801b1c21085650681d983b205740ac8ebc83b33b4c0b18f78836727d40a2814f1d9d065635e824a825f136c26b8ad481431cf407584d707920282096c437254d0026573800915bd03561ae830500cd00de06a8ad3006e2b545468195025a04bc5684195806e2b5406a8ad30d322a341a18529069228c41c78803032a020a097c03526fa29e41b4825b1a4a1dac3b4879123ba379ca568acf0caa2e8455791b3159504b69d983f31076131c5668acb153e187449c40d5806e09d456a4037951a00dc56986cf15a22a7c2d48aaf07ce170406a8acd032e4eac29280330aca28c401a8a79228635fc1a4854708ae140456740d5951a00dc5698aaf0b822a7c1f385a9157a4d3c34a825303f200d201bcaaf006a09d403a949d15aa2b4431e8a63052a145c186899b105a28c41a18917006e44dc5678abd159a418454f409186da0fac268812b0fe217ac2ef85e50bda1c12007c4bb001d0026564809115322aac25c83bb07d210640048a6f0c4a07f406a87bd0f761b7448b879b104248dc22182810f9a04b457940d5955603543b3412d86b216e49f540d5892206a2048caab01221e1c1e580d50a2614441f48ac909720ff206ac0910f92106c555409195561edc9db8ac880130f2c537862509fe1a4c1158ac9083210f44c68989164e30d42d3818904ae0d140fa82eb05661f6c10a821703b204bc1f6809101aa1bc4144862d0e4a1d2c3a3812d122e449438b8519259a0ed400486eb057a08c40d942b3868a095c0c485a708321534312872f1b8e1dec3a4874f103e146414482830c6e10ec177866b239e320c7548c84825f07d41a282570312169c20c86250dce1bc409783e3042e1cbc39687490e9e449414192cd0cd60acc49241b38a6206ca1f1c3ed012104be0fa834504ae06242d386250c5a2484097809085d710642a983e507c6154464182eb190212ec2418c8487db0d1403983ed080510f65648a6f087a0cac3e885a507d212e41dd878c887b08ac5908ac909721a4c2d28b03165a07e422d422b8a1e001c1154411899a206a1e5cac9155629bc31283e909720f2a201c41903ea095c316832f0ed61db448b86dd220e10ec24f43ff80ea2b12003c0070f96004c1a9c4f702f1034e01a835301a64df45f3435389c24eca069cc4101321724627864b01d632f462b887d01a50ca695082a4849304cc12442eb8c463bfc21e42cb85961d12149d21f093a0fa454e425389fe0eec3c6871481cb039486b40cf84ce1b34174817b019d08a618081950e89060e32f87c681cf02642df84d907921042044c4a51a6d004e0c190591576060c82c80131556022456f8c3d006902260c190591556039c24480890026121c14982290eea094c24a854d15e62b9c2b59351169a07a42cc88410add094e14984890383158c02441b995da51f4573418383061b3c244806f030618e40098619011211f40dc81c10526153433a82ef045213e4428422989ba13cc69741c1830618e400980e715ba0bac55441b9830618e4073880921f606e456e84d324be00d20dcc80921f6204448b848900de060c31c80e700260a4c2a68aa916522b94a3e8ab90e7600d426d83790d81060e2438aa70306121c244806f28fa2adc57480350132136c1f3864106f21e4a0c1c487154e004c0738aef0c3e11f403c8ae30776060c56d84d31d25060e243808900260a4c379854d15022ca43e490fb24062ada073c08909e61f2a044c0890cb6004c244848720b201bc2e3947d006a039c2b182f70372150c1498a170b1216842d889b713ba101c4ac822308ba262c0d387cf00f2170c0f9861f0c2227ac12985f51521039e244804881130224073848900de41640098487006a13e40c18a8f15b22b7c5588aa106de18ec1f381a90651060e01a818306120e841a18228830710644db81c113ba262c0c18796845308a454c83ff157508a631c85c3291e41f454341838972101a044c489052612540c18293090e15ac9a881e909e6108426e8293091201bc69793c9095a1dd494b858b0b3a0224114847709f20d8c6f84183884213741498487293a130c3e99463225615149e484ad0be617ec2b592d107a6167404481e308f6060c063802681cf41642438ae9152a2bc428085bb154e039c26e8353293a130c33087d3156e29ac8958545068604a41f3825715c628e42d2893e86a7121c553835307ce2ada1a9c48720b22bc45538aef0b522c640738501152a004c1a9894723fe207c597803486a70a4c2a6848720b22bc42dd86950a662a0441e803481cf121c82c8af1154e2a5400980e715b50a1613a8aaa8027004c82c8ac88027121c5628285002628bc27985448027527401a885b090e2b142448a610c7211f41a98a8b00263bf453b8a9d15820bd412a85ad03121b6c2018ac300de16c42a68d4886a718e418684db1559004e1bd86cf158e0d4c43084f50025077e2bc87fb06160dec277839f03be13ac5a944ef822a10fc27c89d089d70464024430d868a266a009c01306190c1600983048527004c14944e9802614da041c01301050fd600983f489cf004c42244e380261a1a265c0130e990c9600983248993004c36241fb802607ea110c013044105e600981788963004c34044a7802623f2252c01310b9126e00988ca892b004c2b3421b8026) (q (ReplayFast.packedGroup 6 0x355400d84471a0e140c28083e500d21f843f1877d0e360f340538e1f1b76148c0684029804a00a46ff802f1b46045447a823f038e07947188dbb09f2388c03487e30e36029c6288d54805f00a46ff8025005e25446aa80571c4613ac47981c703ca363c0278dba80b334e46c74057805237fc012802f12a235540b780571c5210dc02586712286387c1ee84850f6a1f9c03485d91c61015e23e8178805f00a46ff802f00ae388a017c11909d608fc49881c703ca38c46e9802f1b7500a60f5802880af03146aa844702de015c02e83e51c6208fc077805880bb11f402580d9017501660128d0707ba387c46783a50a7638b428d8151013a34d202bc47d018a111c02587b50f5a1ec438f87e70efa1c340348e3100ae01640b840579aaa05bc281850100ba0f3402b8e1f014e0e9494e8dba818b111c0258113092608fc02489311bfe38c40e381e51ba636ec0178e230ce60f942da806880bb388c6d1804b1aaa017405dc1791c5101764d380d880b7368c06381431b1d013e13b80a6805f00bc28084ff00b602ec0ba8782804b009408b80c51c32013c0e392aa809f009402781e70051013e15685050a0201746e981b10e461c6c0128117009e388c27f8dbb031a081c06583e51c6208fc0f78ded1216083c68b40cb855a1414280805d1ba606c427f80250e561fa40628e19022e013c711846b1c6219b42ab40c5818a36f46aa40c5809e388c1f08025059a385402e8dd3055a012c2828501087201843bc87730e521bfc0da82391a6a3eac94d8d8e804b01746e9804f1c460ab428285011bfe07340d887230eee36f46aa80251c3202ae1f08060804b0ab46ff805d1ba60734282850103621c8c0278e230e561fa40348e311b7a35544ff871b014e36ec290939f004a0f0a053c50509fe09fc0c740698a0213fc33981db07ca155a02ec2d11bfe013c71182ad0096140427f805d1c6219cc0ed83e50aae1fa43b182fa80c3140c27f8439077901761688dff05c20b641568d070a0a13fc02e80a705c20b6468385f9018a02ac0348ded00ba078c1688dff11ea368c057806107523862062c0691bda01740f182d11bfe013c71182ad0096140c280844708d2387c02083dd079a1e0c3be876122b209cc4cc8d550d5a23d46d14069818a01741688dff05c20b641568d070a0a13fc03480a78c221f1c2cd89991b76355413f818f0e361d6c09f406985c20b6468385f9014e01a4055c3ad1c3d029e0f188f51b4602ac053828880d3013c71183dd008201741688dff0096341c28284ff00c238643ab87451b7626640178d550dc609fc49a4061809e388c1ee8041055a012c281850109fe00c49a080610ebe1e143b983cd077a11fc21c82f91aaa09cc4cc405d85a237fc16c8d0700ba074c0eb80cb1b7637b40bd853d018a01a44618113047d0316078823e80d3086414883ae809f341c08c804f00d203146e982d11bfe27fc02e81db03a6075c2fc845f1c6236ec6f682ab02f61d5c247851d119234fa062c0691a0e07340e481cf01ee37fc6dd8e310cbe117c23182c90cfa031207bc1cd039e37fc9b18e3080d303dc6d180691a6a13b4039c1511c5901a608082ad0a0a14040348dd303621c8c01f804f1aaa00b4281934b1b1e02d436a807304a5040615685050a0201a46e981b10e561e14281810081ef0ab4282850100d2374c0d8872b0f0a140c07b8101888e11842318e2d1c3e0f3c20580ff92fe34d207bc2ad0a0a14040348dd303621c8c01f804f1aaa00b428180b71b1e02d415e406980d202fe27c8da28177118c70f80410096016c1ef936a80d3046416d8e1500d205149268d8e80d311840a98e2c80bb341c0e681db03a6374c7188dbb05b20b841db405b8a06140422384631c3e0f7c1e6404f80b6013c6ff8d07039a017202dc999055a341c282850100b61c840d8805d9ba60b84034405b809e09cc6ff82ad00962dc2027cd0705aa01a2025c5050a02016c0258da3020e04340808d551bfe35cc02782ad05a226646e99295042d013e0258da3020235cc0838d55021a37fc0878e2301fa341c07b404b817e012c0e88d7301fe4eec6aa404b817e012c6ff8109020635546288d728097363c027804b0a0a140c02e8d55021602d471180bb04960acc3f040bb81fe35cc0858e23017e341c0b4826280bb02fc02e8d070a061404115877f017635cc4a88999088e05a414783cd08de387a05dc04f0096016c2828503020a02ec7118299042e1c64159c2b30da50a6611587e3049702fc02e805b0a0213fc9b285551c6108ae02d871b1cae085e28284ff042d02fe02d85050a0213fc15680bf1c46042c08281111aaa35cc6ff82d11ba606c4391871b1332085e1398299042d02fe156804f0096016c28285030a0202fc6b980ff020635546ff824b1ba606c4391871b0456363c05d82bd8daa0ace03b8073051334d4129d28f1a2d08ae28284ff13621f94115424b817e35cc0818dff01fe355468382d300d108ae1398217831e36ea05fc2ad009e012c02d85050a06140410b8d35045602c406380bf1b1e355403b81090daa37fc39182d10362374a115c2ad00ba016c07e8d070a0a140c28084a92546376c223845f1c3e1f1c1e687830e5206c4115421780ba016c07e8d070a0614049b484a92546376c223845f1c3e1f1c1e687830e52085c115cdd305a2) (ReplayFast.packedGroup 6 0x31605a93b8817b00d452f80b514ca02fc537800714da03143678a6b017a00040ef8a6314b2107c87f40c5800e29b405a8a65097a297205ec0bf14de18e43228a6b03be296205ac0c514da02d40628a6d14ba297c05f8a6f0986518c2f986130c5e298453383bb01960fbc1d380bd1016137498f84db1ed243a421b801321c902f61dd85a509fe02fc537863914be0f9c2e0869114c6135420b847f02d629a41e893750a9a2ca43e487d121f61e8437087170f3e2e0c8f98327056e02f40bb825d08821bf406b40cb94ba031453684c328c618bc53385a509fe298435783430b62297c05f8a6f1caa1acca5d8a63098e105c23f816b14d2171c227881503e217a452d40c5818a298c065800114d5032e05f9396818b297c53080bf14de170420b8a5d0d9e29ac236807d14b2480c200882908fa1b64029834307e902fe0088a6b26fa296405f8a6509be11e452d819914c102fe52f905914c60fac9be8a59018a29a432a922f006a02fc52d40c592f206ac01a40bfa902104205dc3d10a9502d603a8a6a81633a040a481411cee3eac74340af82d20b1c4ff407d83be01d401a80af00fa01dc1b1407d88da01dc05881610b66016c0008077015e02c405a830b073e0d946b782070686077c9d58653055a0f0400880750cc644fc3449389044213ec309854d0b9a25fc024937b098e01f407e80a501764b140c2808d006e07e405f8257100e1dac3b491810e920a0c39f823d16962aea05fca5d14da299c5a68a608177167405d84b3018e139a05dd16103fe09ac17440b58162004403a8001098a13940b084fa8163081c18586530782016c008807500da15a410686ef29e2287c24384f909e606f42568953034e412c49d90cb032a42ba057c05b061602ba03bc31500b601dc057c46d074101de0b4834f00ee1824008838303ed01de909834f062a016c008856100ee0e0c236839e80ef0c540b483c10ca6097c03b85350cf502ae84a90a304663ca203bc65304590046236864d1bea137c008404b884e0ec2008c5c906ea0fcc326805b00ea00440698077008e012c6188c53157e2d342a694cb0d0605a44d1404b80ee0dd403a801101a619346fa84c726fa02ac5878bdb00ee0dd403a801101a619346fa84c701562c3c0238035009618743e6881f23ba02bc34484870ba902be2a6856118e502ae0088375150d025e18e8048809719346fa84c7161e0fcc622401186ea016c03a801106861b2c025407786ea016c1a186cb00ea012e1d087ff063a172402d80aa80234df41f98011096e012c03b8abf01c6187c25f8bef16ea31d454f8d2509fe105c040876880ef012c9a480108097004425b864d1bea131c6f0836526fa0fcc03a804b01c601dc93f80af18f62fc454e84ff0c46025a057c17f09720fa445b84ff0b4a30145c6857b08ad01de54f84b91975012e008937d07e601d45ce8ce9183634943b484ff096e2afc071862319ae49fc04040118c9a37d403a804b002201dc2708cd680ef00443268df5098e04ac03b92430eda1b7414940778c9a37d42638de106ca4df403a8b5d04b61d545c640118c9a37d42638de106ca4df4008812b00ee44f419691b1169d004655f83f30b02187c355881f102e1e2c8928011172e2dfc9248b7480230fcc2c0804b1bc20d949be80111a4a2eb49098c08809719346fa84c71bc20d949be83f300ea02bc0258077157e50bc53d40778b520fa48a0404b8c9a37d42638de106ca4df403a804b24fe22dc20481f904b62d72025d37d00ea2e7460d80eb0c9a37d42638de106ca01d40fc8d2500ee012c3b481a50bba35d415a8cec815f02bc5f88b7911ee31e2057c0af169e1adc5f740af815e2ddc5ba861d056902be07581f900ee253402589ad18ed02ae0df94ca814f17ec51a40818d2a2bda03fc305033d01de1b9833080e70d5408e406580ca0922037c4f306a501a61cc804f07350186349818680bb006c068405b84a2016c0b08b5280b70c74037405783a2015a02cd3791245015e19d826f22f9013e0b9806e8097192c902404181e603e421280c90e3900fe9b492b6807717f4303847480631a6c25786010d8d00b6158932901b606b2014c31125ae0a8a012c0251ae600b46d184f11c5a058c0ac8028805f071c024402d804a35cc0a081490053363c7d58d34804b00b40128ba71aa90096012802d00523864025850124c6111c017877f0f5e0e8c70f84631c460f8421c8480805f009401681d11b1e02d40148e190062141428187770156388c2318e1f00820af2016cda3004a00bc0168e22805f00946288d550052386402583e1087201843bb87730f5e1bfc240807f088e0162014c0291c4602fc0148e23004a00b69a1842d1b1e051c716402981fe00a46f6804f005e00b402481171bfe075c6d18025015e012c01d805b01f6111c01f8e1f074a4a64039403f8a0614041ee8080805b00b46aa8113009100be0e3806d009e368c0148ded004a14142818e8b01e603e46288d8f003602c40648d55005e00b46ff846b115e38c46e983e5007e027c3568d3500ee1b4a027c0291bda009402585050a06045447a81d1038e363c931917d18a2006c05880c91aaa00b40178dff08d622bc7188dd307ca00fc04f8d35015201dc713402f9aaa006c0e3850109fe00bc71881e9087e36ec6e9827f035e08cc04f8d34805f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f426187cb0b62131c3e994bb07e204d414a80c700262c1a07ec0dd01e605a405a862f01de18e435d8007011a040435784b7006a06a430b830d105a20a448b91ab01fa2ef45608e9d15ad040606e80ef01e6001c0468169016a18e435d8343035203fe4cd803481fb2acc5568a2d246e061437640f7844e2a4a079c06f28c503bea4e8275159203bc0048ae7050a169427f853f04ea2a64a4e80b50d2a130c2a28a3d03ea0cac3e48abb28f600d2077c53f04ea2a6406e949d016a095c34a8ac900ea26dc93a82850c5e44ac25a923d15da28f4280863b0b5a07d42618adf006a0fa420c948681bb01d406e80071529037607780dd00ea087c51c40efa93a01d413a8af1158a03bc53580f3101e2b8a079c07501ba2b6c261912a81df01d455340dd80ea03740778aa703ea01d4a4c8a6b04ae44dc1a185f1158903be06e913700ea0d7c51c40dd81ba01d451c80e380de151206ec3ff00ea09d45538ae315e2037427f83bb07d216940fa84190d2a0cac0c482130f92529435f86e081bb527453540db93763fbc11c8ecc819f05ec0ee945528fa0672058c48709d101663ce804908ce2f3a026c1e9009100a6130802909c60a92014c04d04c20164036802925420e5a02cc0590236012202cc04d02d237ec05880590d3a138c2748221009201a41d0806701ba17442eb8086809b013405884e500b2098427184e9108e0a8c027808302e607a469b92a1067d02c61be80da80af02c4747404d84c2015c19f804d062200a49dd8846809b01340244057809a098406780570091033e130804d01b6038c1c680cf0091038e130804d0052012206dc4e300d1033e2ca858d054607a42ed4085949e3c241188f0e809b0c4c034804d22e216741ab8059066e0c4c2cc8113023605e472a82c4809b09840b4869d17460cfc071808501b6013432f86f30596211c06794550eba1ba4a3a947d13dd036e6bf83130545021613080e3067e016434e83130b32046c6f8885128021ba404280da81c7098419f8ba327ee044c42340db88e60c4c2cc80dd026d02be101802680b3098402c82a5024a0aa40f3804880b3047c024826109f200a202bc1eb0b3d013618083030091007600e8121060e012200ec04d050e0134278838d00ae07848bd801d0042264c04f85850429015e01a804d024201241c683930622093405787ff213a421c4bf8b08809b13c41c68393009e048402b92f300860164044846d17460ce418f804d135e180c30788af03de275ca788423057e01bc256895281b3011c34440d783b205940b3815f1d61034e32f927105cd034676d81631f01032e800866d200d030e4dd8ff6815f13dc35740a99e5a419c14090b4811f3d5c7a882331d59010e04781fd09f202a494b8043067902a627c938303fa1a74057833d27e60cfc1ae837d071a17ec301826f000e204c8be849b01064f1c0f484c5034e254c77d90db015229aa057d297011d02a67b7827d2195023e0fe947480e73d0c48f8ea5029a128a038c29d216d01364ec90cf01860cea019c05b073d00560548033002a00cc027814a8067023c0268fb300e200ca026c37b015e01cc7d98f391d8a3f0405a8281009a3e7a057c07300ce029e9dd89d910a101ce7d98ec500ce04cc0988073015e4eec0658f93059e0a8405340af80ce04cc09880730c023ecc7628d85015e01341fc40cb9d8a032c94b806681973f047d98e81044a0e046bf8fac814f0b3c7dd820704e6029c03940a99f56019a047c067009e023c7d5814a811f013c0338131066e3eac4ae81371b0a1ba2038c0671f8208449bc8e80809b00d46bf804c80673f047628fb30642019c099807100660bbc7c98ec5029605440a7837b06fa289c01a8a3d046608dc32282c31c2e44ca038c0a92776024c79c8e8100e20e040478fad0dea1dc41a6827305024bd47cf403380ce3f047dd80cb27763ce442380328197214403340a7855a0b748ac8fad0ebe1d04123404d84663eb2019c27d016900567628fb31f9208d401a400b896e002c019804d157e158402d8047002a4e12026c4b728362d7a019c047096e506c000800b006632ec6668647153a323c1f383c90b7a032c66984d507b610342a6878f0f221a2405387a5233220b423e8b65009a11640d2836505764a1460240cb808e00cc00584b72836000441d93b309da49ac5e94033896e002c54e84bd157e00cc2a6805b008e005434440338016000455e8a9d097a2afc41d8ac915862ab426a83e707b5002e25b941b000200cc02d846d00fa0044023839f06ca002c26381bd0a9a15849a780cb012e10d42198241105a245c06884bf179a145455140d195062ae418d8aea81974d3c04b8241082e068441587a508aa03ac53984bf1505002e00584fa802b53c400a4097a88e2bca019c5650066032c34481e7012d032e2768525096e506c1df93c9034d002e00084ed2766016c00589530195002e246800b29e213cc2568047143d032e00084f309da13e4065934b1f56257427981ec8197000427984ed09f2506c0d3904b0faa40740a193df26d23cca062c6cf147102f619a8034816b298405f8a6f016a299452f84cf08320fac06284990dba20bc05e8a5b019629b43678a6b00fa000452c8a6306d62e0a065c0bf14de02d45328a5f099e10641f580c509321b7441780bd14b601d453586390a2d) (ReplayFast.packedGroup 6 0x2e0c53a8c15155903be03e801114fa2b9c02d846d0016011c56083a10686305205fc62b0aca011c341408d80fa004402d80010d2a008c0ca864304b602340a3947d032200d2046c00b017e011c11d808c817f11f418c80cc811b13fc0c480470d121534a6980cc8043008405f8021151202343298a7101de00dc32781ef152502360c78021150e16a4023802100fa29c402d800b01de00dc0818a89011a063c34183a10aca1584545834308962a4c15c86aa820711b401040ef8002008654a818f0d9e2a642e4937d20b229c401b8a8701d600d454480a109ae0264549865500424b4c54784bd12fe03ba05fc011153102ae519884d0339028e04b8ac8811301ac006d38101464e34044839f25c200344bf86f6801b253c00683d51c15028e4a7800d1c16137c182938d12fe498c09c81a702ad02260278089271a479c6f085c91c164d7c18284df129e18dc01a9145098e25fc12180a3015607e41b680bf0206026411e8f270e6a1a9ca2d410386da040c64b81c30b061a9c849410386da041c0758ca3194206ac10140bf848629d41b681f9013208f47938ee90e6e1cd435387a52216221c1968e031812305c0a085ef23bd02ae54980ab17ba2f7c5ec8be510d212f45eb40ab86e606ac8138f03029202641018c3e8147028c54981bf035e02840d040a3898e07e41b680a3036a05fc2bf81ba8147028c0c3816b133e06b2051c36d098e05d40758203035607640c1812b022d0226020894e80db42840a78f0c80c30f5c0b1404186fa003600686c909e2196400686c9060a180c1a081fd03ee02ac32686570be6312437b8c5100824b84216806d0206028c0be8671006a02fc09f87ef1501003632c800d0362195401a8195031a028408e400d8c060184006804f0726022419c400d8c0607fc32b86591a7207dc32a8061233a04a40d884b108f2131c26f814b0d4e00d40068a27038a29d2006c0eb06e6122c7df8f8b1d7a0e44119800c82eb05dc0bd817501420692030c0350c0607fc32b86591a7207dc094864d036219540308a2708f2131c26f91a307b229d404c81c502ee071c0dd886307920eaa0e2c1f30b5629ec20f83eb09421ef44bd8a7e80c301a41a7860303ee19340d8865901d60dcc75e8fb901320784705860303ee06c407583731d7a02646bb86590caa193426384df060a494c7e481c50d42122c0d582af08a63284338806084073e9c21692e1212219c484141ff86fa45ca0e1cc9703562fda0d8c1b10cb2195432686570c060df48b98b2b162a2ce459b8afd01320dcc0d581f71e0646740e18f130cde3caa0fbd1711f560d020d8c657153e16b432c86550cae11e426f8a7903ee05ac0d88187035a07cc349921683ef00d434785ad03e62b3c90b8aae83e320d45764081950a096c56484170046187c3a481f10102504427f8aed15ce157c9f0862b030a1a0c177887313ee02d20f8c0230c9e194c5768a8504b650420f7c30f006902860d585bf014107b600084e509f5058e0b18fd508923f620b1c16321de11448754163889243b200bc163002d07ae263802301321e4c1f5819e805b08e401641e99b7a018a09ac43105e501d603a8134812f01d404b41e780ea25820c8c0750321079603a822283c701d43ff41e180ea0eca0edc0750add076603a851e83a701d443f41cf80ea2d220e6c0752811072603a920a834f01d40d341c780ea30820dfc07517cd06ee03a8c1a836b01d460841b380ea2e720d8c075172506be03a8c40835b01d464d41a580ea32ba0d0c075189d067e03a8adc833b01d451d419580ea2a0a0c9c07515a5063e03a8a96831b01d4575418980ea2aa20c3c07519ad060e03a8cec82ff01d45ff417b80ea33fa0bbc075184905d603a8ba482d701d4670416180ea0d8a0a3c07515c9009e070875304360d041f783f104de009a097c295025e2aea082c111020a3ae2066c075158d02a6054827a80f301d40868e5527920334a7880790992122424a405180a2052a0a2c34f0051050e2fb8b9a827f01d40dd4137a7921322085cabb15da0f2456a40db8232042a057c753015e0d02061c0db0185042e8d686530f01033640584dd019a042a09ac42f194a134c659413381322ada092c075098904860908ab680bf017c562412195761b3c08ec0751571046e0cc8abe81ef0c148ad827904ea37d496c8659098a11e41458479006e0c941ec84d721520f2407b41178fea47a4920411389be064a06ec0dd15dd03ee299810c80a71a3c1f387bf00a503be76383051d8902ee7d58ee906663b9a011c0ef15e5008607c80fb00da008c010917b017503363078269019a0a32083c4cd0c961a3c18b86a1020d043600984dd02260434037810e822713740378d2e800f004c26e92e7000e044c697846506ba0e24110411380261374274806f0262004c8be810f89ba4f2421094dd07a611ca086c1d1268613a2085c65f0a91041e12d8369083e15f4208841f293d02ae26f8464810b02140554019843a085400c8edc820727d40d98fff02863c4a080c15902ba3b1207ecf1902aa3ef2079d359053e1052071c45f030501d601a80f301ba03bc31c8075293a02d40718a2b000e2a1c203836f04ae4b343b4948b154612d48958a9d154a130c2808893154103ce07980fd09861f2c04680dd02d202d407786390d5e0d0c07f80ef01e6)) (q (ReplayFast.packedGroup 6 0xb7c3c040d1828a0042054c34f01a102561c683890345022e34e91cd06f616342ca809d003101ee00884f900f602dc08a805f8682119402784f91a6e01bc02481a7092a0f14879805f21d101ee0ef9225001d005e07b80171d7a05447c5401981ae0062031c0e912a9010e0e893c122f900a60148095031500a60848029251e062a014c0bf00f6035400d8029006e4e0c0458043003a4424122830500c5010e05f81fd067e03549c181450d3a02a418280428153180c2fd81a7011e037c0f4408f816a023c6bf80a88117250c0454109806e02fc029c02700a501ee03d818a811f02d4047803482070f9c06340bf86b602fa074c44d137d038e0b480e304c502fe1a8800e8163047455d80b1016a01dc1dc40b1806a2aec08e8029017e010c5168103020e205c87d846d016102fe53a8255006a0e34058882b1bce25fc07440b1823a2aec36780bf156e02c455741078016473a021c351008601a2074cabb0c8a0d9408e82ef071a0e1416080e90962153a003c10709b613642698b7f000e2df2083cb8509ae13445ca810d173d01d62698b3d00e90406007834300d2010c0ed846d016a00d408184db01320402081c3b90239040678c827d1d5d03de00b815302ce3aca076cf2502be3b62007c08101f203fc07687ed004202d407683470c4203fc0408257001e04ac01a83611c6a478441180f715921b3c55340ed81fe03e40408021016a095c0e6819f01ba008c269863901d903fe82c80108143043400980a081f3004426e8325021a137400984c881030044328808081ef16a43d5404180822e8207ac4d3099a2e52079c143036503c626789c0818f136c45240c18d2a082a00bc165002d02fe1bc841c80970fbc02540ab932e008a03fc4cf0aed01ae305802280d301a401483a0801f04ac007834704ae15cc2b8832f23d210aa02cc0590091016e0e98ac8804f00a4006803500b609440278027088e004c03f897f09f6012426e8121034e02640a58f2701e2275a013c0270052003401a805b009e01bc4bf812f024220cc34680a2804f004434e8029001a00d402d8251009e0c142eb85d1009225fc2728121004e04c4255809904ca46bc8e1806b13ae3af40c980eb032902365688adb23de2a9a035c9d702961a9c3194029817e132c04680fb070e013c014806b071602ac0fd8dbd027225fc031c1a700c502fe046838700520042055c9ff0b320e0a046c06b070e0e2c027808d1f5602d412880ab017e03d427680f3130502fe09d81fb0092175c2e884fb024e031c04340ab82764bc406081fb0bae174404384fa811b01ac0468251009202ac1c180f1002102ae02d808d133200d4035804f01ea04840fd84fb0bb2093c05a838707160d9495d80d5274e02a409f80ab017e142c1a581ea81eb132c08c801106f603e2046c05b070e0e2c02780b5049e03d4223801300fe043c4bf808d1356018c0f186a7027e0dec17a819481eb01ac1c3804f002203544bf84e5048903ce7ae827d00e503be13e946c815f0d741c48464803f027c00f801b015e099c8be40db8fbe05a490980db2449023e138808f04fa3c5c8428233213100b680a8f3d200a3fd47f686771dba042401640e78326065445d80cc814b3eac05240d1908e0e348e340159a72005205fc6690cca199c86440a182f204da026c04d0d11023645989ed176d00de020922e8023004401b408981ea027a02ac16702ba404a012c9b502020342008c011004a093c02a80b506b6014c1c182ff0452020c14b4055806a00841b6808d00220094127844700aa18f4011825724621da4564841728221d3c0dc405588da00440468023004a081c22380210962093c03e80890016065c42a8a8502160f5c82290a7179a02d41b3804700aa430a046c4d90042190c05f80b5011a0d0c07f408d804a093c0468011014102fe012824f011a00441ad80a18706014a046c643004a111c010807d011a1b3c55b84d506e2145c41688290f22442c01a923101ce026405a8ae9104a0d6c12f82ff01e619748fa408d80fa0094321802101ba047428b882d23ba023405a835b1cce0bfc0a38297120e05cc209818c811b009408e80210c86135428b882d0f22081c139803501ce266c0e781c9177a0622029c069003a0e72012c02500222b240118a3d0b5600840fa81e7006a0db455d85c500462aac04b840500a50096012846d00b6011c1d0807702c100963218011004204842e080a10d9e15d451c8aa706920094416808c804b0f9c0108a3903ea1a546e38f8d283a13fc0128ae915c605840b48904814313542e086430022008434a819d03ca06240fa808d0b5a0f9c41687911f1a507420684ff031a0f1c0a385c70cba5332046c51700410226327808080230084044801126fa03740ca81990199022601a80210d2a07e4006837f011a022426f915b017e0284006837f011a0a2a050c0a1044d02fe5398a7514fe16a426b85c501320f9c1e4912f0b5d0226006837f0042022453d8a730b52024453a40898112135c2668ab0811304e4044808d004202fc095811b15b502fe0fc81d511321da46f38bed046603dc0d38ff8811b1934040c0210016000401b846d00b6004403e804707420d0c0408189153a2aac60a8a72810311b402d804707420d0c0198365017e01f4008800b011a16a4077861d0d56207440b808121f6) (ReplayFast.packedGroup 6 0x7c5764009802a01dc013947d0011007e005807d150a19242808077016a095400a8adf03522aec41c8ac8803b207c4bd8aba802b006c00680a3002a2bc430a801115aa1a3c0038029004e2b2420b8145000602d403580ab00262074a3e84fd150900560058ad500fa2a1400880eb00ee005405f806b103e001c8ee8abb037a15342b081f0802b0054033401b860a001a00cc4c7000e06a2006c4dd000d000e00682431f5613b427883050276006400d801703da002c06c84ab0262174c2e68003010e080401a8a050071006e00b801b0032003412184ed09e2131c428814505de0c244ec910f121a275c01a80b5005204a409085c50132007405d80b90e161be43e1801f081e46cc1f384c10a0e2a9a00fc78f0f2a1e443a48709105a05b42228af1012e2a1430d92a727e9007635381db03120a6c081401b803200a49bc800d04863eac2788305002e04844288145061200d4887805100ae076c108829b018e0f9c515400d804e006c7d584f1060a4ffc814806d001a4fdc034401b8016006401493791f5613b427880170036009c052812110a20c2401a910f0132243475b8f0b1dc63aac0b891750259006e00c8027028a029a00cc00f008a04e2006d18306660032001c00301b1004e07091cc801b13740084007800e03ec0684007804e001c236800d00de01e2006c007000a11b4007800d003a13e40b98027016e004ca7884f700924f2425683d100ca18049ba81b7025e3bec568817516320182009c007000a003c0148173092a4b440e083c507ae012c032843f04d9001e05080051f5600640038019048a01bc94b895d0026006c09a83fb00220ccc2a7818880374f241df4019800a4d2c2744017806e03fa006c5c925a6180c02084df001a005c0b98389071a0014194800e802f137c41d811320b213a48d6848f023e13cc4bf807308524f241df895d252e04d421d8a9d07f6004e73e891b029a05447354007802e018a002c007000a05640ae801309f2013c236801b12fe006475b8ec3071a041475c81d70ce2007c00780af08f206a200fc27305fa1d8c3e286d10d76136c17680fb00e9006e00d801f18920034009802b000d007e00d800d002611b427c8007000a057c0ae800f003a02bc00f80ed1e2619c4037813f1e4d006e6de8013009e0e341c4802d001e02bc1bd917d0036027c03781a7011d001600980051b7a013c012838d005e0e242cc80af06f611e48be801b013e01bc08081a721b500be01280051b7a004c007802d87120a7c04a4025801a001400380130056007c012402b801e0084008812b01f6067c56f86cf08da2b6a012c005002604540278025006a021421f8d36804b509c0214005800a25fc00c4005805611f40038013071a0e2400280711f8619c40aa8f21004a01bc86d8957027d00960098389071a00c2002c013071a00ac003800501fa11b433880dd0d4e01bc012400580260e340278173000e4a3c0168e9f213600bc002402d80260e241c6804f005611f4016867100de00c406e86a7215d00b600381d7000a4a3c009802b005a3a0a018c22f27a60202016c67103ae0444059803f1cf500ae003801309f2013c856802b14123f5c1c6838902aa431c86b8f31251e2854751402b802600ac1c6801309f2013c85690c703ae36f47b6800700560e2486b80e501de02d415680948057004c27c8007001a43740ad8f31003e003c0108011050e14cc12c4007802613e40b9804f0062003402c800700324a3c016808b001e09cc17f80d305c6254c7fd9019007a3a24802802b015a239c21f901e805b0164018800d035200c480a800d13ad001e02c8031001a004c0b984f91b7a022401d800f003a017402180070d1201345d581a7005a049402a8eda800f004c01880890076003c02e804322fa0324006804f02e6017c0c080c3000d0176018803b001e44843a9800d002600740448dbd00b2013c0b991cd04ce34dc21f819b05ca00b432f89528077022401d8dbd00b200c40068013009e017417f829f04be2cfc05f80db019e0b94061865f01e603d403d405d802600ec6de80a902d20224018800d009e13e4931917d0036032436b805d0cb602741c980bf054e024c8a580c3050e404480a8ff71fe63ffc8078ed31d0a04440e5840b07ba026a04ec00d003a068a044cdbd0062004c00f800f01120a7c04e4089802600c400f800f1b7a05cc1c9809d167e022432f948303ba012204ec01326d245f202cc03108ca03e2022c0fb002100c6009838d07120114057800f02d2129c0378030808b035c3018013071200ec022800f067e16342ca809d0712003c1be838d009e01bc99081a70202402a022c0d70c06004c1c4838d02e613e403780590d12011480180cb027d0116009838d09f205cc1c480d70c060164344806f054a36f44bf8025008a04fa06bc06f0026069c27c838d202e4074801867108da37d43a18cf109b6328a01dc6990d3a004c010801d09f2020401d80d701be36441b6803481bf1a74010869b02be04ac71e8e070ce22b6a06bc01300761a74010869b0d3238fc6cc83710e2100ee34e80110246013c00786990c0e17f42c88589003a13e41c4803b08e2068c3a28c910bb5004e009869b034e04944af401389d225fc16b824501ae004c00740d7823205a407180d704c5004e4bf82d7048a0dec00991ac81af))) (q (q (ReplayFast.packedGroup 4 0x5400886bb00a60dec1fb803502de007c00281290e0e02c200fc01d00121aec00a84e4803b007400a8009000e131c00f807708da01f402380b5006606f408383650ac2205c87d8240803f00243678ab7154e0f9c01a8009002a0e54063401d8012001c00e80c5002a28c4004807700fa02d451381bd06ee03ac2a68561006a04f451b401d802a004400e80bf01a9007600180068033005400880090052031200ac0190042020400a849100121aec0d4813902560dc40028305006a25fc295801d09762ab40fc812b07d602443548dee803b002476d86cf0265006600480010d9e2adc01a80150012000401486cf147216ac4d0807e802b002400680010cfd002600b801900122bb400a8adf004e1a3ca3e8aab15ce0fa400e8a3d003e0514035881f017a2aea00fc00915da007400c801515be00840f381a928de00d200ec5c7004e16cc05f802929960bdc00784e3010637c200cc01515be12f45554009802a016c00c8a3d0a02005456f800900d6207c55d83eb0a1a00d2004c145003228f42d5800915e2185400a8adf004207d400e832280330024014800f0032399c4db4019801200a4010800f0a5e2bc430a801515be1a3c5738f1f0b46006431a8035150a0304a55825b092e082200cc029004206149e687c90032256c01a40098012) (ReplayFast.packedGroup 3 0x240ce8081004203e406e81f5039a067c31c811d06e242f407888290bde48ca004c005005203e40cf8021001e0e3c08e816f0e0600d2002c015002200a400a8009002200141a1834f016a188400c846d0d9e007200cc0190069007600a8009003a0bc40464019801200540088005069e02d4013801d05e2170c1bc801f073e011c1ca80190d821b3c4148adb0db226848e7401f80120de42e18015002200141a780b50c420d0c00e82f106f60fdc36088290db215d436786ab001604fa002c0150012007417880110d76014c1b2837b006a0fdc92f882b1bce00140a28069016a0bbc02386cf15a238ec54040058012)) (q (ReplayFast.packedGroup 2 0x2d40ca811d170620ac5b584170199003e2b28005002e008c000807d01b2047423e85c101cd002e00280170046067c00780dd0002002c0c98643083e00443cb811c8023001400b802306ee01f40ca400f800a067c08e8017004618e400790bd105a1e448d98034801f001400b885b0045002600280170046) (q (ReplayFast.packedGroup 1 0x5c011800101ba18e408e84db0b821b044158de700120354009834f032a081405a400d801a002a000c005002e008c00781470002064c348807700fa) (ReplayFast.packedGroup 0 0x1400b802310b6002c00380030016006c002800d0326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29956 : (runProg 6 (evenMask 217) (s29956,get4 s29956 0) p29956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h104 h106 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29956 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,Z7348,(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1947 u40 40),(R Z5463 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2937 121),Z6494,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4040 u14 14) u78 78),Z7575,(R u65 Z212 65)⟩,⟨Z1305,(R (R Z4810 u14 14) u78 78),Z1305,Z1305⟩,⟨(R Z2264 u48 48),(R Z5701 u102 102),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3099 u128 128),Z6760,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1422,(R Z5070 u87 87),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5867,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z6960,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4496 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1592,(R (R Z5265 u87 87) u103 103),Z1592,Z1592⟩,⟨(R u53 Z2735 53),Z6214,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3647,Z7184,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7398,(R u65 Z31 65)⟩,⟨Z1116,Z4732,Z1116,Z1116⟩,⟨(R u121 Z2121 121),Z5501,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),Z6544,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z330 u72 72) u87 87) u103 103),Z4154,Z7656,(R (R (R Z330 u72 72) u87 87) u103 103)⟩,⟨Z1335,(R (R (R Z4841 u14 14) u78 78) u102 102),Z1335,Z1335⟩,⟨Z2321,(R Z5727 u103 103),Z2321,Z2321⟩,⟨(R u64 Z3170 64),Z6853,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4330 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2602,Z6022,Z2602,Z2602⟩,⟨Z3498,Z6998,Z3498,Z3498⟩⟩,⟨⟨Z915,(R Z4544 u103 103),Z915,Z915⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5302 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2753,Z6306,Z2753,Z2753⟩,⟨Z3716,Z7212,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3982 u14 14) u78 78) u87 87),Z7464,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R (R (R Z4769 u14 14) u78 78) u87 87),Z1155,Z1155⟩,⟨Z2160,(R Z5540 u103 103),Z2160,Z2160⟩,⟨(R u57 Z3010 57),Z6594,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4198 u87 87),Z7708,(R u65 Z418 65)⟩,⟨Z1364,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1364,Z1364⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z5763 u106 106),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3237,Z6910,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z706 15),Z4368,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨Z2658,Z6081,Z2658,Z2658⟩,⟨Z3548,Z7078,Z3548,Z3548⟩⟩,⟨⟨Z967,(R Z4578 u106 106),Z967,Z967⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5365 u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u53 Z2820 53),Z6368,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3741,Z7253,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7513,(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R (R Z5661 u102 102) u103 103),Z2222,Z2222⟩,⟨Z3050,Z6690,Z3050,Z3050⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4245 u87 87),Z7799,(R (R Z488 u78 78) u106 106)⟩,⟨Z1387,(R (R Z4889 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u112 Z2433 112),Z5809,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z722 15),Z4416,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1544,(R (R Z5223 u87 87) u102 102),Z1544,Z1544⟩,⟨(R u120 Z2697 120),Z6150,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3586,Z7133,Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1004 68),Z4620,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5425,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2917 57),Z6424,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3793,Z7298,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7357,(R u1 Z18 1)⟩,⟨Z1079,Z4698,Z1079,Z1079⟩,⟨Z1990,Z5473,Z1990,Z1990⟩,⟨(R u121 Z2941 121),Z6502,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4047 u14 14) u78 78),Z7589,(R u65 Z219 65)⟩,⟨Z1313,(R (R (R Z4815 u14 14) u78 78) u103 103),Z1313,Z1313⟩,⟨(R u112 Z2275 112),(R (R Z5709 u103 103) u106 106),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3103 u128 128),Z6776,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4302,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1426 96),(R Z5078 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5923,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3467,Z6968,Z3467,Z3467⟩⟩,⟨⟨Z882,(R Z4509 u102 102),Z882,Z882⟩,⟨(R u96 Z1635 96),(R (R Z5271 u87 87) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u117 Z2739 117),Z6224,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3674,Z7192,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7430,Z35⟩,⟨Z1125,(R (R Z4754 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z6553,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4170,Z7670,(R u4 Z340 4)⟩,⟨Z1339,(R (R (R Z4847 u14 14) u78 78) u102 102),Z1339,Z1339⟩,⟨Z2334,(R Z5738 u103 103),Z2334,Z2334⟩,⟨Z3178,Z6887,Z3178,Z3178⟩⟩,⟨⟨Z599,Z4340,Z599,Z599⟩,⟨Z1469,(R (R Z5138 u103 103) u106 106),Z1469,Z1469⟩,⟨Z2609,Z6042,Z2609,Z2609⟩,⟨Z3505,Z7006,Z3505,Z3505⟩⟩,⟨⟨Z930,(R Z4549 u103 103),Z930,Z930⟩,⟨(R u65 Z1694 65),(R Z5312 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2761 53),Z6322,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3722,Z7219,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3987 u14 14) u78 78),Z7480,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2194,Z5551,Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z6614,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4213 u87 87) u106 106),Z7725,(R u65 Z427 65)⟩,⟨Z1370,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1370,Z1370⟩,⟨Z2412,(R Z5777 u106 106),Z2412,Z2412⟩,⟨(R Z3260 u128 128),Z6917,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4381 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1509,(R Z5200 u87 87),Z1509,Z1509⟩,⟨Z2663,Z6092,Z2663,Z2663⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z973 4),(R Z4584 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R Z5379 u106 106),Z1782,Z1782⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6386,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3775,Z7261,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4017 u14 14) u78 78),Z7522,(R u68 Z165 68)⟩,⟨(R u121 Z1276 121),(R (R Z4794 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R (R Z5666 u102 102) u106 106),Z2230,Z2230⟩,⟨(R u64 Z3059 64),Z6704,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z493,(R Z4250 u87 87),Z7812,Z493⟩,⟨Z1391,(R (R Z4895 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u112 (R u104 Z2482 104) 112),Z5826,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3355,Z6937,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4472 u102 102) u103 103),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1565 15),(R Z5227 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u120 Z2710 120),Z6170,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3593,Z7149,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1012 68),Z4638,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z5430,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2922 57),Z6440,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3800,Z7303,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7365,(R u65 Z23 65)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨(R Z2002 u40 40),Z5479,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u121 Z2945 121),Z6524,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4128,Z7600,(R Z250 u14 14)⟩,⟨Z1319,(R (R Z4820 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2295,(R (R Z5716 u103 103) u106 106),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6790,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4310,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R Z5091 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2573,Z5970,Z2573,Z2573⟩,⟨Z3473,Z6982,Z3473,Z3473⟩⟩,⟨⟨Z890,(R (R Z4513 u103 103) u106 106),Z890,Z890⟩,⟨(R u96 Z1643 96),(R Z5277 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2743 117),Z6260,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3684,Z7197,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,Z7441,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R (R Z4759 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2145,(R Z5524 u102 102),Z2145,Z2145⟩,⟨(R u121 Z2979 121),Z6561,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,Z4184,Z7689,Z387⟩,⟨Z1346,(R (R (R Z4851 u14 14) u78 78) u103 103),Z1346,Z1346⟩,⟨Z2345,(R Z5751 u103 103),Z2345,Z2345⟩,⟨Z3203,Z6901,Z3203,Z3203⟩⟩,⟨⟨Z644,Z4350,Z644,Z644⟩,⟨Z1473,(R Z5152 u106 106),Z1473,Z1473⟩,⟨Z2622,Z6054,Z2622,Z2622⟩,⟨Z3531,Z7028,Z3531,Z3531⟩⟩,⟨⟨Z941,(R Z4558 u106 106),Z941,Z941⟩,⟨Z1706,Z5326,Z1706,Z1706⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6338,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3727,Z7229,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z3994 u14 14) u78 78),Z7493,(R u4 Z150 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2207,Z5558,Z2207,Z2207⟩,⟨(R u121 Z3028 121),Z6634,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z436,(R Z4220 u87 87),Z7738,Z436⟩,⟨Z1375,(R (R Z4873 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u15 Z2416 15),(R Z5787 u106 106),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),Z6922,(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4390,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1528 96),(R (R Z5211 u87 87) u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2669,Z6118,Z2669,Z2669⟩,⟨Z3574,Z7103,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z982 4),Z4592,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5411,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6406,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,⟨Z3782,Z7274,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4025 u14 14) u78 78),Z7536,(R u1 Z176 1)⟩,⟨Z1282,(R (R Z4799 u14 14) u78 78),Z1282,Z1282⟩,⟨Z2236,(R Z5677 u102 102),Z2236,Z2236⟩,⟨(R u64 Z3071 64),Z6718,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z529,Z4260,Z7846,Z529⟩,⟨Z1396,(R (R Z4902 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u112 (R u104 Z2489 104) 112),Z5836,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3375,Z6942,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4478 u102 102),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u15 Z1569 15),(R Z5234 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2724 53),Z6188,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3603,Z7173,Z3603,Z3603⟩⟩,⟨⟨Z1023,Z4644,Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z5452 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2929 57),Z6460,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3806,Z7321,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z7389,(R u65 Z27 65)⟩,⟨Z1103,Z4726,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5485,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z6537,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4136,Z7639,(R u15 Z301 15)⟩,⟨Z1328,(R (R Z4825 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2316,(R Z5722 u103 103),Z2316,Z2316⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6808,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4322 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1436,Z5099,Z1436,Z1436⟩,⟨Z2585,Z5998,Z2585,Z2585⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩,⟨⟨Z908,(R Z4530 u103 103),Z908,Z908⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5287 u87 87),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u117 Z2748 117),Z6284,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3708,Z7203,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3970,Z7451,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z4765 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2151,(R Z5533 u103 103),Z2151,Z2151⟩,⟨(R u57 Z3000 57),Z6576,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4190 u87 87),Z7695,(R u1 Z396 1)⟩,⟨Z1355,(R (R (R Z4857 u14 14) u78 78) u103 103),Z1355,Z1355⟩,⟨Z2353,(R Z5758 u106 106),Z2353,Z2353⟩,⟨(R Z3208 u128 128),Z6906,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4361,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1495,Z5162,Z1495,Z1495⟩,⟨Z2639,Z6068,Z2639,Z2639⟩,⟨Z3540,Z7049,Z3540,Z3540⟩⟩,⟨⟨Z952,(R Z4568 u106 106),Z952,Z952⟩,⟨Z1726,Z5339,Z1726,Z1726⟩,⟨(R u117 Z2788 117),Z6358,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3735,Z7239,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4004 u14 14) u78 78) u102 102),Z7503,(R u4 Z154 4)⟩,⟨(R u57 Z1244 57),(R (R Z4784 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2214,Z5576,Z2214,Z2214⟩,⟨(R u121 Z3038 121),Z6646,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4234 u87 87),Z7761,(R Z462 u14 14)⟩,⟨Z1381,(R (R Z4878 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u15 Z2420 15),Z5795,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3331,Z6927,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z718 15),Z4402,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1535,(R Z5216 u87 87),Z1535,Z1535⟩,⟨(R Z2691 u56 56),Z6132,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3581,Z7118,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u103 103),(R Z5420 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6414,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,⟨Z3787,Z7287,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4030 u14 14) u78 78),Z7561,(R u65 Z202 65)⟩,⟨Z1296,(R (R Z4804 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2240,(R Z5685 u102 102),Z2240,Z2240⟩,⟨Z3092,Z6728,Z3092,Z3092⟩⟩,⟨⟨(R Z544 u79 79),(R Z4273 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1418,(R (R Z5062 u87 87) u103 103),Z1418,Z1418⟩,⟨(R u112 (R u104 Z2498 104) 112),Z5856,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3413,Z6949,Z3413,Z3413⟩⟩,⟨⟨Z833,(R Z4489 u102 102),Z833,Z833⟩,⟨(R u15 Z1573 15),(R (R Z5256 u87 87) u102 102),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2728 53),Z6198,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3639,Z7179,Z3639,Z3639⟩⟩,⟨⟨(R u53 Z1038 53),Z4682,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,(R Z5456 u103 103),Z1933,Z1933⟩,⟨(R u121 Z2933 121),Z6478,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3830,Z7339,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,Z7349,(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),Z4689,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z5467 u106 106),Z1949,Z1949⟩,⟨(R u121 Z2938 121),Z6497,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4042 u14 14) u78 78),Z7579,(R u65 Z213 65)⟩,⟨Z1310,(R (R Z4811 u14 14) u78 78),Z1310,Z1310⟩,⟨(R Z2267 u48 48),(R Z5706 u102 102),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3100 u128 128),Z6761,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4292,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,(R Z5072 u87 87),Z1423,Z1423⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5868,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3462,Z6962,Z3462,Z3462⟩⟩,⟨⟨Z859,(R Z4502 u102 102),Z859,Z859⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5266 u87 87) u103 103),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u53 Z2736 53),Z6218,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3649,Z7185,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7401,(R u65 Z32 65)⟩,⟨Z1119,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z5502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z6549,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R (R Z332 u72 72) u79 79) u87 87) u103 103),Z4158,Z7657,(R (R (R (R Z332 u72 72) u79 79) u87 87) u103 103)⟩,⟨Z1336,(R (R (R Z4843 u14 14) u78 78) u102 102),Z1336,Z1336⟩,⟨Z2322,(R Z5729 u103 103),Z2322,Z2322⟩,⟨(R u64 Z3171 64),Z6875,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4333,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,(R (R Z5128 u102 102) u106 106),Z1450,Z1450⟩,⟨Z2606,Z6034,Z2606,Z2606⟩,⟨Z3500,Z6999,Z3500,Z3500⟩⟩,⟨⟨Z916,(R Z4545 u103 103),Z916,Z916⟩,⟨(R u1 Z1663 1),(R Z5305 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),Z6309,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3718,Z7215,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7465,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1182,Z1182⟩,⟨Z2161,(R Z5542 u106 106),Z2161,Z2161⟩,⟨(R u57 Z3011 57),Z6596,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4200 u87 87),Z7714,(R u65 Z421 65)⟩,⟨Z1366,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1366,Z1366⟩,⟨(R u112 Z2377 112),(R Z5766 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3256,Z6912,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z707 15),(R Z4373 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨Z2660,Z6082,Z2660,Z2660⟩,⟨Z3550,Z7079,Z3550,Z3550⟩⟩,⟨⟨(R Z968 u87 87),(R Z4580 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5371 u103 103),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3743,Z7254,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7514,(R u68 Z159 68)⟩,⟨(R u121 Z1270 121),(R (R Z4790 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R (R Z5662 u102 102) u103 103),Z2224,Z2224⟩,⟨Z3052,Z6692,Z3052,Z3052⟩⟩,⟨⟨(R Z490 u106 106),(R Z4246 u87 87),Z7808,(R Z490 u106 106)⟩,⟨Z1388,(R (R Z4891 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2439,Z5810,Z2439,Z2439⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z723 15),Z4418,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1551 u78 78),(R (R Z5224 u87 87) u103 103),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u120 Z2699 120),Z6154,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3587,Z7141,Z3587,Z3587⟩⟩,⟨⟨(R u68 Z1006 68),Z4625,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5426,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2918 57),Z6430,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3794,Z7299,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7358,(R u65 Z20 65)⟩,⟨Z1082,Z4700,Z1082,Z1082⟩,⟨Z1995,Z5475,Z1995,Z1995⟩,⟨(R u121 Z2942 121),Z6508,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R (R Z4048 u14 14) u78 78),Z7593,Z225⟩,⟨Z1314,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1314,Z1314⟩,⟨Z2278,(R (R Z5711 u103 103) u106 106),Z2278,Z2278⟩,⟨(R Z3104 u128 128),Z6779,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4305,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1427 96),Z5080,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5954,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,Z6977,Z3470,Z3470⟩⟩,⟨⟨Z885,(R Z4510 u102 102),Z885,Z885⟩,⟨(R u96 Z1637 96),(R (R Z5272 u87 87) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2740 117),Z6226,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3675,Z7193,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,Z7434,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,(R (R (R Z4756 u14 14) u78 78) u102 102),Z1126,Z1126⟩,⟨(R Z2131 u106 106),(R (R Z5521 u102 102) u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2974 121),Z6556,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4172,Z7678,(R u4 Z345 4)⟩,⟨Z1340,(R (R (R Z4848 u14 14) u78 78) u102 102),Z1340,Z1340⟩,⟨Z2336,(R Z5744 u103 103),Z2336,Z2336⟩,⟨Z3183,Z6889,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z615 15),Z4345,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1470,(R Z5139 u103 103),Z1470,Z1470⟩,⟨Z2610,Z6046,Z2610,Z2610⟩,⟨Z3506,Z7007,Z3506,Z3506⟩⟩,⟨⟨Z935,(R Z4553 u106 106),Z935,Z935⟩,⟨(R u65 Z1698 65),Z5313,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),Z6330,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3724,Z7220,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3988 u14 14) u78 78),Z7483,(R u4 Z145 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z4775 u14 14) u78 78) u87 87),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2196,Z5553,Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z6618,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4214 u87 87) u106 106),Z7727,(R u65 Z428 65)⟩,⟨Z1372,(R (R Z4868 u14 14) u78 78),Z1372,Z1372⟩,⟨Z2413,(R Z5778 u106 106),Z2413,Z2413⟩,⟨(R Z3261 u128 128),Z6919,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4382 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1518,(R Z5203 u87 87),Z1518,Z1518⟩,⟨Z2665,Z6094,Z2665,Z2665⟩,⟨Z3568,Z7097,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z976 4),(R Z4585 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R Z5381 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2843 117),Z6394,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3776,Z7262,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4018 u14 14) u78 78),Z7523,(R u68 Z166 68)⟩,⟨(R u121 Z1277 121),(R (R Z4796 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R (R Z5670 u102 102) u106 106),Z2233,Z2233⟩,⟨Z3061,Z6714,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z512 15),(R Z4252 u87 87),Z7823,(R u15 Z512 15)⟩,⟨Z1392,(R (R Z4896 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u112 Z2484 112),Z5827,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3357,Z6938,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4473 u102 102) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1566,(R Z5229 u87 87),Z1566,Z1566⟩,⟨(R Z2716 u100 100),Z6174,(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3594,Z7150,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1013 68),Z4640,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R (R Z5443 u102 102) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2926 57),Z6442,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3801,Z7304,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,Z7366,(R u65 Z24 65)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨Z2003,Z5480,Z2003,Z2003⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z4130,Z7601,(R (R Z275 u72 72) u78 78)⟩,⟨Z1325,(R (R Z4821 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2299,(R Z5717 u103 103),Z2299,Z2299⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6793,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4312,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z5092 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,Z5978,Z2576,Z2576⟩,⟨Z3475,Z6983,Z3475,Z3475⟩⟩,⟨⟨Z895,(R Z4520 u103 103),Z895,Z895⟩,⟨(R u96 Z1644 96),(R Z5283 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2744 117),Z6262,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,Z7198,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3892,Z7444,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z4760 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2147,(R Z5530 u102 102),Z2147,Z2147⟩,⟨(R u121 Z2981 121),Z6562,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4185,Z7692,(R u1 Z389 1)⟩,⟨Z1348,(R (R (R Z4853 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨Z2346,(R Z5752 u103 103),Z2346,Z2346⟩,⟨(R Z3205 u128 128),Z6902,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z645,Z4352,Z645,Z645⟩,⟨Z1476,(R Z5154 u106 106),Z1476,Z1476⟩,⟨Z2623,Z6058,Z2623,Z2623⟩,⟨Z3534,Z7031,Z3534,Z3534⟩⟩,⟨⟨Z942,(R Z4560 u106 106),Z942,Z942⟩,⟨Z1712,(R Z5329 u103 103),Z1712,Z1712⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6340,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3729,Z7234,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3996 u14 14) u78 78),Z7494,(R u4 Z151 4)⟩,⟨Z1235,(R (R (R Z4781 u14 14) u78 78) u87 87),Z1235,Z1235⟩,⟨Z2210,Z5560,Z2210,Z2210⟩,⟨(R u121 Z3029 121),Z6638,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z440,(R Z4224 u87 87),Z7744,Z440⟩,⟨Z1376,(R (R Z4874 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u15 Z2417 15),(R Z5788 u106 106),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z715 15),Z4397,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1530 96),(R (R Z5212 u87 87) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2680,Z6126,Z2680,Z2680⟩,⟨Z3575,Z7107,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z984 4),Z4597,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5416,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6409,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3783,Z7275,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4026 u14 14) u78 78),Z7541,(R u1 Z180 1)⟩,⟨Z1288,(R (R (R Z4801 u14 14) u78 78) u102 102),Z1288,Z1288⟩,⟨Z2237,(R Z5678 u102 102),Z2237,Z2237⟩,⟨Z3072,Z6719,Z3072,Z3072⟩⟩,⟨⟨(R Z540 u79 79),(R Z4265 u102 102),Z7849,(R Z540 u79 79)⟩,⟨Z1397,(R (R Z4903 u14 14) u78 78),Z1397,Z1397⟩,⟨(R u112 (R u104 Z2491 104) 112),Z5837,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3376,Z6943,Z3376,Z3376⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),(R Z4481 u102 102),(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u15 Z1570 15),(R (R (R Z5248 u87 87) u102 102) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2725 53),Z6193,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,Z7175,Z3613,Z3613⟩⟩,⟨⟨(R u53 Z1027 53),Z4648,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5453 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2930 121),Z6462,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3808,Z7323,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7390,(R u65 Z28 65)⟩,⟨Z1113,Z4728,Z1113,Z1113⟩,⟨(R u57 Z2091 57),Z5486,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2950 57),Z6538,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z304,(R Z4142 u102 102),Z7640,Z304⟩,⟨Z1329,(R (R (R (R Z4838 u14 14) u78 78) u102 102) u103 103),Z1329,Z1329⟩,⟨Z2318,(R Z5723 u103 103),Z2318,Z2318⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6809,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4326 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1438 96),Z5101,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2598,Z6000,Z2598,Z2598⟩,⟨Z3489,Z6992,Z3489,Z3489⟩⟩,⟨⟨Z911,(R Z4534 u103 103),Z911,Z911⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5289 u87 87),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u117 Z2750 117),Z6294,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3710,Z7205,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3977 u14 14) u78 78),Z7456,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R (R Z4766 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2154,(R Z5534 u103 103),Z2154,Z2154⟩,⟨(R u57 Z3001 57),Z6582,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4193 u87 87),Z7701,(R u1 Z398 1)⟩,⟨Z1358,(R (R (R Z4858 u14 14) u78 78) u103 103),Z1358,Z1358⟩,⟨Z2354,(R Z5759 u106 106),Z2354,Z2354⟩,⟨Z3211,Z6907,Z3211,Z3211⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4362,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1496,Z5182,Z1496,Z1496⟩,⟨Z2645,Z6070,Z2645,Z2645⟩,⟨Z3543,Z7050,Z3543,Z3543⟩⟩,⟨⟨Z958,(R Z4570 u106 106),Z958,Z958⟩,⟨Z1729,(R (R Z5352 u102 102) u103 103),Z1729,Z1729⟩,⟨(R u53 Z2817 53),Z6361,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3737,Z7244,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4005 u14 14) u78 78) u103 103),Z7504,(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),(R (R Z4785 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z5585,Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6674,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4236 u87 87),Z7763,(R Z466 u14 14)⟩,⟨Z1384,(R (R Z4880 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u15 Z2421 15),Z5802,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3335,Z6928,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z719 15),Z4404,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1537 96),(R Z5219 u87 87),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2692 u56 56),Z6134,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3582,Z7120,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z990 4),Z4612,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5421 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6416,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,⟨Z3789,Z7290,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4032 u14 14) u78 78),Z7562,(R u65 Z206 65)⟩,⟨Z1299,(R (R Z4805 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2241,(R Z5696 u102 102),Z2241,Z2241⟩,⟨Z3093,Z6745,Z3093,Z3093⟩⟩,⟨⟨(R Z545 u79 79),(R Z4274 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1419 u32 32),(R (R Z5063 u87 87) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u112 Z2503 112) u128 128),Z5861,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3417,Z6950,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z4490 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1580 96),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u53 Z2729 53),Z6202,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,Z7180,Z3641,Z3641⟩⟩,⟨⟨(R u117 Z1056 117),Z4684,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5458 u103 103),Z1942,Z1942⟩,⟨(R u121 Z2934 121),Z6484,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3833,Z7340,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,Z7350,(R u1 Z12 1)⟩,⟨(R Z1070 u87 87),Z4690,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1950 u40 40),(R Z5471 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2939 121),Z6498,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4044 u14 14) u78 78),Z7584,(R u65 Z214 65)⟩,⟨Z1311,(R (R Z4812 u14 14) u78 78),Z1311,Z1311⟩,⟨(R Z2268 u48 48),(R Z5707 u102 102),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3101 u128 128),Z6770,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4294,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1424,Z5073,Z1424,Z1424⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5872,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3464,Z6964,Z3464,Z3464⟩⟩,⟨⟨Z864,(R Z4506 u102 102),Z864,Z864⟩,⟨(R u96 Z1633 96),(R (R Z5267 u87 87) u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u117 Z2737 117),Z6220,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z7190,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7412,(R u65 Z33 65)⟩,⟨Z1123,(R (R Z4752 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u121 Z2125 121),Z5506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6550,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4166,Z7663,(R u4 Z335 4)⟩,⟨Z1337,(R (R (R Z4844 u14 14) u78 78) u102 102),Z1337,Z1337⟩,⟨Z2325,(R Z5730 u103 103),Z2325,Z2325⟩,⟨(R u64 Z3173 64),Z6884,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4336,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1455,(R Z5136 u102 102),Z1455,Z1455⟩,⟨Z2607,Z6036,Z2607,Z2607⟩,⟨Z3501,Z7004,Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z4546 u103 103),Z917,Z917⟩,⟨(R u65 Z1689 65),(R Z5310 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),Z6310,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3719,Z7216,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3985 u14 14) u78 78),Z7470,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1185,(R (R (R (R Z4772 u14 14) u78 78) u87 87) u102 102),Z1185,Z1185⟩,⟨Z2162,(R Z5545 u106 106),Z2162,Z2162⟩,⟨(R u57 Z3012 57),Z6602,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4206 u87 87) u102 102),Z7723,(R u65 Z422 65)⟩,⟨Z1367,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1367,Z1367⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5767 u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R Z3258 u128 128),Z6913,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4374 u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1505,(R Z5194 u87 87),Z1505,Z1505⟩,⟨Z2661,Z6086,Z2661,Z2661⟩,⟨Z3560,Z7083,Z3560,Z3560⟩⟩,⟨⟨(R Z969 u87 87),(R Z4581 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5374 u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u53 Z2822 53),Z6371,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3756,Z7255,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7517,(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R (R Z4791 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R (R Z5663 u102 102) u106 106),Z2225,Z2225⟩,⟨(R u64 Z3057 64),Z6694,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4248 u87 87),Z7809,(R (R Z491 u78 78) u106 106)⟩,⟨Z1389,(R (R Z4892 u14 14) u78 78),Z1389,Z1389⟩,⟨(R (R Z2453 u79 79) u103 103),Z5815,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3352,Z6935,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z724 15),Z4420,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1553,(R (R Z5225 u87 87) u106 106),Z1553,Z1553⟩,⟨(R u120 Z2703 120),Z6158,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3589,Z7142,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1008 68),Z4626,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5428,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2920 57),Z6434,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3797,Z7300,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7359,(R u65 Z21 65)⟩,⟨Z1087,Z4702,Z1087,Z1087⟩,⟨(R Z1998 u40 40),Z5476,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2943 121),Z6514,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R Z4122 u87 87),Z7595,Z228⟩,⟨Z1316,(R (R Z4817 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u112 Z2287 112),(R (R Z5712 u103 103) u106 106),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z6781,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z563 4),Z4306,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1429,Z5085,Z1429,Z1429⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z6978,Z3471,Z3471⟩⟩,⟨⟨Z887,(R Z4511 u102 102),Z887,Z887⟩,⟨(R u96 Z1638 96),(R (R Z5275 u87 87) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2741 117),Z6234,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3677,Z7194,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,Z7435,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,(R (R (R Z4757 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨Z2140,(R (R Z5522 u102 102) u106 106),Z2140,Z2140⟩,⟨(R u121 Z2976 121),Z6557,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4178,Z7679,(R u4 Z346 4)⟩,⟨Z1341,(R (R (R (R Z4849 u14 14) u78 78) u103 103) u106 106),Z1341,Z1341⟩,⟨Z2342,(R Z5745 u103 103),Z2342,Z2342⟩,⟨Z3201,Z6897,Z3201,Z3201⟩⟩,⟨⟨Z618,Z4346,Z618,Z618⟩,⟨Z1471,(R Z5147 u103 103),Z1471,Z1471⟩,⟨Z2611,Z6050,Z2611,Z2611⟩,⟨Z3527,Z7012,Z3527,Z3527⟩⟩,⟨⟨Z938,(R Z4556 u106 106),Z938,Z938⟩,⟨(R u65 Z1700 65),Z5319,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),Z6334,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3725,Z7223,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z3990 u14 14) u78 78),Z7491,(R u4 Z148 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z4776 u14 14) u78 78) u87 87),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2198,Z5556,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z6622,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4216 u87 87) u106 106),Z7728,(R u65 Z430 65)⟩,⟨Z1373,(R (R Z4870 u14 14) u78 78),Z1373,Z1373⟩,⟨(R u15 Z2414 15),(R Z5781 u106 106),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3263,Z6920,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z712 15),Z4386,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5207 u87 87),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2666,Z6110,Z2666,Z2666⟩,⟨Z3569,Z7098,Z3569,Z3569⟩⟩,⟨⟨(R u4 Z978 4),(R Z4586 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,Z5391,Z1789,Z1789⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6402,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3778,Z7268,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4019 u14 14) u78 78),Z7527,(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R (R Z4797 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R (R Z5671 u102 102) u106 106),Z2234,Z2234⟩,⟨(R u64 Z3069 64),Z6716,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z517,Z4254,Z7827,Z517⟩,⟨Z1393,(R (R Z4897 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u112 (R u104 Z2485 104) 112),Z5830,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3359,Z6939,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4474 u102 102) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1567 15),(R Z5232 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2722 53),Z6182,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,Z7164,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1015 68),Z4641,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R (R Z5444 u102 102) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2927 57),Z6453,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3803,Z7317,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7367,(R u65 Z25 65)⟩,⟨Z1098,Z4721,Z1098,Z1098⟩,⟨Z2083,Z5482,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6533,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),Z4132,Z7602,(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨Z1326,(R (R Z4823 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2300,(R Z5719 u103 103),Z2300,Z2300⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6796,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4314,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),Z5093,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2581,Z5982,Z2581,Z2581⟩,⟨Z3477,Z6985,Z3477,Z3477⟩⟩,⟨⟨Z901,(R Z4521 u103 103),Z901,Z901⟩,⟨(R u96 Z1646 96),(R Z5284 u87 87),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u117 Z2745 117),Z6278,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3688,Z7199,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3915,Z7449,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R (R Z4762 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2148,(R Z5531 u102 102),Z2148,Z2148⟩,⟨(R Z2998 u106 106),Z6564,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u1 Z392 1),Z4186,Z7693,(R u1 Z392 1)⟩,⟨Z1349,(R (R (R Z4854 u14 14) u78 78) u103 103),Z1349,Z1349⟩,⟨Z2347,(R Z5753 u106 106),Z2347,Z2347⟩,⟨(R Z3206 u128 128),Z6903,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4358,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,(R Z5156 u106 106),Z1481,Z1481⟩,⟨Z2634,Z6061,Z2634,Z2634⟩,⟨Z3538,Z7038,Z3538,Z3538⟩⟩,⟨⟨Z943,(R Z4565 u106 106),Z943,Z943⟩,⟨Z1720,Z5331,Z1720,Z1720⟩,⟨(R u117 Z2784 117),Z6342,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3730,Z7235,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4001 u14 14) u78 78) u102 102),Z7501,(R u4 Z152 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z5563,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z6640,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z456,(R Z4230 u87 87),Z7746,Z456⟩,⟨Z1377,(R (R Z4875 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2418,Z5793,Z2418,Z2418⟩,⟨Z3319,Z6924,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z716 15),Z4398,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1531,(R Z5213 u87 87),Z1531,Z1531⟩,⟨(R Z2689 u56 56),Z6129,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3577,Z7108,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z986 4),Z4598,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1815 u100 100),Z5417,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2898 120),Z6410,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3784,Z7283,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4028 u14 14) u78 78),Z7542,(R u1 Z182 1)⟩,⟨Z1291,(R (R (R Z4802 u14 14) u78 78) u103 103),Z1291,Z1291⟩,⟨Z2238,(R Z5681 u102 102),Z2238,Z2238⟩,⟨Z3076,Z6721,Z3076,Z3076⟩⟩,⟨⟨(R Z541 u79 79),(R Z4266 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1398,(R Z5058 u87 87),Z1398,Z1398⟩,⟨(R u112 Z2493 112),Z5854,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3378,Z6946,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R Z4482 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R (R Z5250 u87 87) u102 102),Z1571,Z1571⟩,⟨(R u53 Z2726 53),Z6196,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3620,Z7177,Z3620,Z3620⟩⟩,⟨⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1929,(R (R Z5454 u103 103) u106 106),Z1929,Z1929⟩,⟨(R u121 Z2931 121),Z6468,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3809,Z7329,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,Z7392,(R u65 Z29 65)⟩,⟨Z1114,Z4729,Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z5494,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2951 57),Z6540,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z328 u72 72) u79 79) u87 87),(R Z4150 u106 106),Z7643,(R (R (R Z328 u72 72) u79 79) u87 87)⟩,⟨Z1330,(R (R (R (R Z4839 u14 14) u78 78) u102 102) u106 106),Z1330,Z1330⟩,⟨Z2319,(R Z5724 u103 103),Z2319,Z2319⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6810,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4328 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1439 96),Z5107,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2599,Z6014,Z2599,Z2599⟩,⟨Z3493,Z6996,Z3493,Z3493⟩⟩,⟨⟨Z913,(R Z4536 u103 103),Z913,Z913⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5290 u87 87),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u117 Z2751 117),Z6298,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3712,Z7206,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3978 u14 14) u78 78),Z7457,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,(R (R Z4767 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2157,(R Z5536 u103 103),Z2157,Z2157⟩,⟨(R u57 Z3002 57),Z6584,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4194 u87 87),Z7702,(R u1 Z401 1)⟩,⟨Z1359,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1359,Z1359⟩,⟨Z2356,(R Z5760 u106 106),Z2356,Z2356⟩,⟨(R u64 Z3221 64),Z6908,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4364,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1497,Z5185,Z1497,Z1497⟩,⟨Z2646,Z6074,Z2646,Z2646⟩,⟨Z3546,Z7065,Z3546,Z3546⟩⟩,⟨⟨(R Z964 u87 87),(R Z4572 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1736,(R Z5355 u102 102),Z1736,Z1736⟩,⟨(R u53 Z2818 53),Z6362,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3738,Z7245,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4006 u14 14) u78 78) u103 103),Z7508,(R u4 Z156 4)⟩,⟨Z1256,(R (R (R Z4787 u14 14) u78 78) u102 102),Z1256,Z1256⟩,⟨Z2217,Z5586,Z2217,Z2217⟩,⟨(R u121 Z3040 121),Z6678,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z469,(R Z4242 u87 87),Z7788,Z469⟩,⟨Z1385,(R (R Z4881 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u112 Z2428 112),Z5804,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z6929,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z720 15),Z4410,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1539 96),(R Z5220 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u120 Z2693 120),Z6138,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3583,Z7123,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z999 68),Z4613,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5422,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2914 57),Z6418,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3791,Z7296,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4037 u14 14) u78 78),Z7569,(R u65 Z207 65)⟩,⟨Z1300,(R (R Z4807 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2242,(R Z5697 u102 102),Z2242,Z2242⟩,⟨Z3094,Z6749,Z3094,Z3094⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R Z1420 u32 32),(R Z5064 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2507,Z5862,Z2507,Z2507⟩,⟨Z3418,Z6951,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R Z4492 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1583 96),(R (R Z5259 u87 87) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2731 53),Z6206,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,Z7181,Z3642,Z3642⟩⟩,⟨⟨(R u117 Z1058 117),Z4685,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1945 u40 40),(R Z5461 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2935 121),Z6486,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3835,Z7343,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7351,(R u1 Z15 1)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨Z1988,(R Z5472 u106 106),Z1988,Z1988⟩,⟨(R u121 Z2940 121),Z6500,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4046 u14 14) u78 78),Z7588,(R u65 Z218 65)⟩,⟨Z1312,(R (R (R Z4814 u14 14) u78 78) u102 102),Z1312,Z1312⟩,⟨(R u112 Z2274 112),(R (R Z5708 u103 103) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3102,Z6775,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z557 4),Z4296,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1425 96),Z5074,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5914,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3465,Z6967,Z3465,Z3465⟩⟩,⟨⟨Z873,(R Z4508 u102 102),Z873,Z873⟩,⟨(R u96 Z1634 96),(R (R Z5268 u87 87) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u117 Z2738 117),Z6222,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3671,Z7191,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7414,(R u65 Z34 65)⟩,⟨Z1124,(R (R Z4753 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z5507,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),Z6552,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4167,Z7669,(R u4 Z339 4)⟩,⟨Z1338,(R (R (R Z4846 u14 14) u78 78) u102 102),Z1338,Z1338⟩,⟨Z2330,(R Z5731 u103 103),Z2330,Z2330⟩,⟨(R u64 Z3174 64),Z6886,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z595,Z4338,Z595,Z595⟩,⟨Z1458,(R Z5137 u102 102),Z1458,Z1458⟩,⟨Z2608,Z6038,Z2608,Z2608⟩,⟨Z3503,Z7005,Z3503,Z3503⟩⟩,⟨⟨Z924,(R Z4548 u103 103),Z924,Z924⟩,⟨(R u65 Z1692 65),(R Z5311 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2760 53),Z6318,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3721,Z7218,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3986 u14 14) u78 78),Z7479,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z4773 u14 14) u78 78) u87 87) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5548 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z6610,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4212 u87 87) u103 103),Z7724,(R u65 Z424 65)⟩,⟨Z1368,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1368,Z1368⟩,⟨Z2401,(R Z5776 u106 106),Z2401,Z2401⟩,⟨(R Z3259 u128 128),Z6914,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4378 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1507,(R (R Z5198 u87 87) u106 106),Z1507,Z1507⟩,⟨Z2662,Z6090,Z2662,Z2662⟩,⟨Z3563,Z7085,Z3563,Z3563⟩⟩,⟨⟨Z970,(R Z4582 u106 106),Z970,Z970⟩,⟨Z1765,(R Z5376 u106 106),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6372,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3763,Z7260,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4016 u14 14) u78 78),Z7518,(R u68 Z162 68)⟩,⟨(R u121 Z1274 121),(R (R Z4793 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,(R (R Z5664 u102 102) u106 106),Z2228,Z2228⟩,⟨(R u64 Z3058 64),Z6701,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4249 u87 87),Z7810,(R (R Z492 u78 78) u106 106)⟩,⟨Z1390,(R (R Z4893 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u112 Z2481 112),Z5823,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3353,Z6936,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4470 u102 102) u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1564,(R Z5226 u87 87),Z1564,Z1564⟩,⟨(R u120 Z2705 120),Z6162,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3591,Z7145,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1010 68),Z4628,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5429,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2921 57),Z6436,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3799,Z7302,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7363,(R u65 Z22 65)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨(R Z2001 u40 40),Z5478,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2944 121),Z6518,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4126,Z7597,(R Z249 u14 14)⟩,⟨Z1317,(R (R Z4818 u14 14) u78 78),Z1317,Z1317⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z5715 u103 103) u106 106),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6789,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4308,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1430,Z5087,Z1430,Z1430⟩,⟨Z2560,Z5966,Z2560,Z2560⟩,⟨Z3472,Z6979,Z3472,Z3472⟩⟩,⟨⟨Z888,(R Z4512 u102 102),Z888,Z888⟩,⟨(R u96 Z1640 96),(R (R Z5276 u87 87) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 Z2742 117),Z6253,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3683,Z7195,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,Z7440,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1128,Z1128⟩,⟨Z2141,(R Z5523 u102 102),Z2141,Z2141⟩,⟨(R u121 Z2977 121),Z6560,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4182,Z7682,(R u4 Z351 4)⟩,⟨Z1343,(R (R (R Z4850 u14 14) u78 78) u103 103),Z1343,Z1343⟩,⟨Z2344,(R Z5750 u103 103),Z2344,Z2344⟩,⟨Z3202,Z6898,Z3202,Z3202⟩⟩,⟨⟨Z619,Z4348,Z619,Z619⟩,⟨Z1472,(R Z5149 u106 106),Z1472,Z1472⟩,⟨Z2613,Z6052,Z2613,Z2613⟩,⟨Z3530,Z7013,Z3530,Z3530⟩⟩,⟨⟨Z940,(R Z4557 u106 106),Z940,Z940⟩,⟨(R u65 Z1703 65),Z5324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6336,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3726,Z7224,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3992 u14 14) u78 78),Z7492,(R u4 Z149 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2200,Z5557,Z2200,Z2200⟩,⟨(R u121 Z3027 121),Z6623,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4217 u87 87),Z7730,(R u65 Z431 65)⟩,⟨Z1374,(R (R Z4871 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2415,(R Z5782 u106 106),Z2415,Z2415⟩,⟨(R u64 Z3265 64),Z6921,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4388,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1527 96),(R (R Z5210 u87 87) u102 102),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2668,Z6114,Z2668,Z2668⟩,⟨Z3570,Z7099,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z980 4),(R Z4588 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1791,Z5407,Z1791,Z1791⟩,⟨(R u120 Z2892 120),Z6404,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3780,Z7269,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R (R Z4020 u14 14) u78 78),Z7535,(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u121 Z1280 121),(R (R Z4798 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z5675 u102 102),Z2235,Z2235⟩,⟨(R u64 Z3070 64),Z6717,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z523,Z4258,Z7843,Z523⟩,⟨Z1394,(R (R Z4901 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u112 Z2487 112),Z5831,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3373,Z6941,Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R Z4476 u102 102) u106 106),Z758,Z758⟩,⟨Z1568,(R Z5233 u87 87),Z1568,Z1568⟩,⟨(R u53 Z2723 53),Z6184,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1016 68),Z4642,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5446 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2928 57),Z6456,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3805,Z7320,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7388,(R u65 Z26 65)⟩,⟨Z1101,Z4722,Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z5483,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z6536,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),Z4134,Z7633,(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨Z1327,(R (R Z4824 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2313,(R Z5720 u103 103),Z2313,Z2313⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6798,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4316,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1435,Z5094,Z1435,Z1435⟩,⟨Z2582,Z5989,Z2582,Z2582⟩,⟨Z3486,Z6988,Z3486,Z3486⟩⟩,⟨⟨Z903,(R Z4529 u103 103),Z903,Z903⟩,⟨(R u96 Z1649 96),(R Z5286 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2747 117),Z6280,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3707,Z7202,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3938,Z7450,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1139,(R (R Z4763 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2149,(R (R Z5532 u103 103) u106 106),Z2149,Z2149⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z395 1),Z4188,Z7694,(R u1 Z395 1)⟩,⟨Z1353,(R (R (R Z4856 u14 14) u78 78) u103 103),Z1353,Z1353⟩,⟨Z2348,(R Z5755 u106 106),Z2348,Z2348⟩,⟨(R Z3207 u128 128),Z6905,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4360,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1487,Z5160,Z1487,Z1487⟩,⟨Z2635,Z6064,Z2635,Z2635⟩,⟨Z3539,Z7048,Z3539,Z3539⟩⟩,⟨⟨Z945,(R Z4566 u106 106),Z945,Z945⟩,⟨Z1723,Z5332,Z1723,Z1723⟩,⟨(R u117 Z2786 117),Z6350,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3733,Z7238,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4002 u14 14) u78 78) u102 102),Z7502,(R u4 Z153 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z5564,Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6642,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4232 u87 87),Z7760,(R Z461 u14 14)⟩,⟨Z1379,(R (R Z4877 u14 14) u78 78),Z1379,Z1379⟩,⟨(R u15 Z2419 15),Z5794,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z717 15),Z4400,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1533,(R Z5214 u87 87),Z1533,Z1533⟩,⟨Z2690,Z6130,Z2690,Z2690⟩,⟨Z3579,Z7114,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5419 u102 102),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6412,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,⟨Z3786,Z7284,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4029 u14 14) u78 78),Z7544,(R u1 Z186 1)⟩,⟨Z1294,(R (R (R Z4803 u14 14) u78 78) u106 106),Z1294,Z1294⟩,⟨Z2239,(R Z5682 u102 102),Z2239,Z2239⟩,⟨Z3086,Z6727,Z3086,Z3086⟩⟩,⟨⟨Z543,(R Z4270 u103 103),Z543,Z543⟩,⟨(R Z1415 u32 32),(R Z5059 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5855,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3382,Z6948,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z828 1),(R Z4484 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u15 Z1572 15),(R (R Z5252 u87 87) u102 102),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2727 53),Z6197,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3633,Z7178,Z3633,Z3633⟩⟩,⟨⟨(R u53 Z1036 53),Z4676,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1931,(R Z5455 u103 103),Z1931,Z1931⟩,⟨(R u121 Z2932 121),Z6474,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3823,Z7334,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,Z7395,(R u65 Z30 65)⟩,⟨Z1115,Z4730,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z5498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z6541,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),Z4153,Z7648,(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨Z1331,(R (R (R Z4840 u14 14) u78 78) u102 102),Z1331,Z1331⟩,⟨Z2320,(R Z5726 u103 103),Z2320,Z2320⟩,⟨Z3158,Z6836,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),(R Z4329 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1444,Z5112,Z1444,Z1444⟩,⟨Z2601,Z6018,Z2601,Z2601⟩,⟨Z3495,Z6997,Z3495,Z3495⟩⟩,⟨⟨Z914,(R Z4542 u103 103),Z914,Z914⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5291 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u117 Z2752 117),Z6302,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3713,Z7211,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3980 u14 14) u78 78),Z7458,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1154,(R (R (R Z4768 u14 14) u78 78) u87 87),Z1154,Z1154⟩,⟨Z2159,(R Z5539 u103 103),Z2159,Z2159⟩,⟨(R u57 Z3003 57),Z6592,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4196 u87 87),Z7707,(R u65 Z415 65)⟩,⟨Z1363,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1363,Z1363⟩,⟨Z2365,(R Z5762 u106 106),Z2365,Z2365⟩,⟨Z3228,Z6909,Z3228,Z3228⟩⟩,⟨⟨(R Z651 u79 79),Z4366,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1498,Z5186,Z1498,Z1498⟩,⟨Z2649,Z6076,Z2649,Z2649⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩,⟨⟨(R Z966 u87 87),(R Z4577 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5363 u103 103) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u53 Z2819 53),Z6364,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3739,Z7248,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4008 u14 14) u78 78) u103 103),Z7512,(R u4 Z157 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R (R Z5658 u102 102) u103 103),Z2219,Z2219⟩,⟨(R u121 Z3041 121),Z6682,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4244 u87 87),Z7791,(R Z487 u78 78)⟩,⟨Z1386,(R (R Z4882 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u112 Z2430 112),Z5808,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z721 15),Z4414,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1541 96),(R Z5221 u87 87),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2694,Z6140,Z2694,Z2694⟩,⟨Z3585,Z7124,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1002 68),Z4616,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z5423,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2916 57),Z6422,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3792,Z7297,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4038 u14 14) u78 78),Z7574,(R u65 Z208 65)⟩,⟨Z1302,(R (R Z4808 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2245,(R Z5700 u102 102),Z2245,Z2245⟩,⟨Z3098,Z6751,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1421 96),(R Z5065 u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5866,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z6952,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R Z4494 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1586 96),(R (R Z5260 u87 87) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u53 Z2732 53),Z6208,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,Z7183,Z3644,Z3644⟩⟩,⟨⟨(R u117 Z1059 117),Z4686,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1946 u40 40),(R Z5462 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z2936 121),Z6493,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3837,Z7344,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29956 ok29956)
