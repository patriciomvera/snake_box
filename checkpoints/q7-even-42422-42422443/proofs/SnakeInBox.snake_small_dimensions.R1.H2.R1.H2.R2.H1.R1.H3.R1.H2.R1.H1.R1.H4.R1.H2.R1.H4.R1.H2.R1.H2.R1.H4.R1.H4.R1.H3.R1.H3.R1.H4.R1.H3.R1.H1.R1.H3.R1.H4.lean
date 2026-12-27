import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s17359 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298077842039919706156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703087) (lf 7231970434992514236436) (lf 7583703087) (lf 7583703087)) (lf 999920078253801626) (lf 3277145)) (node (node (lf 9887797105876965343236) (lf 9298140896832749518900) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094074925) (lf 990899676335603744) (lf 4094074925) (lf 4094074925)) (lf 57731273498697) (lf 138549069406332)) (node (node (lf 10268893333) (lf 112158642454604) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 8117450199120411656248) (lf 7047028807) (lf 7047028807)) (lf 132507057660081) (lf 1135019265209892940)) (node (node (lf 810742502000967812) (lf 1135039055949430896) (lf 810742502000967812) (lf 810742502000967812)) (lf 8781650092566125265038) (lf 3211543) (lf 131950456062064))) (node (node (node (lf 106501) (lf 1135001672419688492) (lf 106501) (lf 106501)) (node (lf 33538661834773) (lf 8117360108436166410262) (lf 33538661834773) (lf 33538661834773)) (lf 16980353243) (lf 3408231)) (node (node (lf 2214731789) (lf 112158642372662) (lf 2214731789) (lf 2214731789)) (node (lf 4228341815) (lf 7674638258362913259556) (lf 4228341815) (lf 4228341815)) (lf 1941707) (lf 94566456066055)) (node (node (lf 120407194820755) (lf 981897976920883278) (lf 120407194820755) (lf 120407194820755)) (node (lf 5302231115) (lf 8117450202418946539582) (lf 5302231115) (lf 5302231115)) (lf 7852564565) (lf 116555078336517)) (node (node (lf 11879653541) (lf 972854491231813644) (lf 11879653541) (lf 11879653541)) (lf 16174948553) (lf 3457325) (lf 102265185058870))) (node (node (node (lf 335879) (lf 1135020364117164078) (lf 335879) (lf 335879)) (node (lf 34638441930775) (lf 8191210137324945391642) (lf 34638441930775) (lf 34638441930775)) (lf 14966972575) (lf 3391859)) (node (node (lf 5570207763) (lf 131949851967542) (lf 5570207763) (lf 5570207763)) (node (lf 516157) (lf 8117423167627042734118) (lf 516157) (lf 516157)) (lf 7315497005) (lf 1080962874132037639)) (node (node (lf 120958896783508) (lf 1135023662652227668) (lf 120958896783508) (lf 120958896783508)) (lf 51132458688525) (lf 16980476124) (lf 138547525812310)) (node (node (lf 1417261) (lf 8191345237617185357836) (lf 1417261) (lf 1417261)) (lf 102762974708232082422267924) (lf 3440955) (lf 113260301893710))) (node (node (node (lf 1646761) (lf 9297996781644673400884) (lf 1646761) (lf 1646761)) (node (lf 94905178124558541550600218) (lf 990888681219162144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 811043) (lf 3383707)) (node (node (lf 1237015) (lf 981886981804605498) (lf 1237015) (lf 1237015)) (node (lf 55530505150531) (lf 8560145030894435418160) (lf 55530505150531) (lf 55530505150531)) (lf 8523735087) (lf 981886982408585274)) (node (node (lf 2885984291) (lf 1080983764853358682) (lf 2885984291) (lf 2885984291)) (lf 44535523106831) (lf 3383707) (lf 8456536069)) (node (node (lf 8707709976289488486540) (lf 8560181040999756775438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12691760790363645214744) (lf 3457359) (lf 131951999565936)))) (node (node (node (node (lf 1138823) (lf 8855392013067104190508) (lf 1138823) (lf 1138823)) (node (lf 132503030833297) (lf 8191210134026410508308) (lf 132503030833297) (lf 132503030833297)) (lf 51133398294605) (lf 3440987)) (node (node (lf 1171471) (lf 1135006070466199604) (lf 1171471) (lf 1171471)) (node (lf 103916399665325) (lf 990906273405468704) (lf 103916399665325) (lf 103916399665325)) (lf 16175145129) (lf 810742499986800684)) (node (node (lf 14563877013) (lf 1080976068271964236) (lf 14563877013) (lf 14563877013)) (node (lf 7047094345) (lf 7305766440476973973564) (lf 7047094345) (lf 7047094345)) (lf 8892402629997261095088) (lf 112158642372615)) (node (node (lf 92370185240710) (lf 990888681689284656) (lf 92370185240710) (lf 92370185240710)) (lf 62127843418185) (lf 3277083) (lf 138547525828732))) (node (node (node (lf 1155205) (lf 1135001672554086444) (lf 1155205) (lf 1155205)) (node (lf 33538661720085) (lf 8117414151631694954518) (lf 33538661720085) (lf 33538661720085)) (lf 1810637) (lf 3309929)) (node (node (lf 5436088337) (lf 1135023662652096566) (lf 5436088337) (lf 5436088337)) (node (lf 8523341879) (lf 8117414159328276348964) (lf 8523341879) (lf 8523341879)) (lf 1663147) (lf 131950455947310)) (node (node (lf 120409073868939) (lf 1135020364117360718) (lf 120409073868939) (lf 120409073868939)) (node (lf 13893214411) (lf 8191291221909447508030) (lf 13893214411) (lf 13893214411)) (lf 1908921) (lf 1135023663390621780)) (node (node (lf 15637815465) (lf 8560081960708442816524) (lf 15637815465) (lf 15637815465)) (lf 6107603027) (lf 3457327) (lf 1080966175754420282))) (node (node (node (lf 1253511) (lf 138546787303470) (lf 1253511) (lf 1253511)) (node (lf 11437260579666835947542) (lf 891802890870751264) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14967087313) (lf 3539315)) (node (node (lf 10403111059) (lf 918836587021303866) (lf 10403111059) (lf 10403111059)) (node (lf 516129) (lf 7010591507102250238000) (lf 516129) (lf 516129)) (lf 16980484301) (lf 98964502642693)) (node (node (lf 87421577519247) (lf 9298239993616737894484) (lf 87421577519247) (lf 87421577519247)) (lf 51132458639373) (lf 139104060407996) (lf 1080983766396960858)) (node (node (lf 33538124849165) (lf 792711602964267022) (lf 33538124849165) (lf 33538124849165)) (lf 120960776315076) (lf 3350935) (lf 116558836777044))) (node (node (node (lf 1812045835) (lf 918833288486420532) (lf 1812045835) (lf 1812045835)) (node (lf 104466222637226) (lf 855785088431357984) (lf 104466222637226) (lf 104466222637226)) (lf 107598678076773038304280644) (lf 3506559)) (node (node (lf 83573018345606) (lf 1135009369001082938) (lf 83573018345606) (lf 83573018345606)) (node (lf 918844288368394372) (lf 8191246178216592326704) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129856913489) (lf 1135009369605242938)) (node (node (lf 11476967587) (lf 119855223980122) (lf 11476967587) (lf 11476967587)) (lf 100949364644899552838074382) (lf 3293449) (lf 138547391594598)) (node (node (lf 26941189316623) (lf 7969669061156398088212) (lf 26941189316623) (lf 26941189316623)) (lf 1777865) (lf 3260753) (lf 94566456082476)))) (node (node (node (node (lf 1204363) (lf 1135001672419557420) (lf 1204363) (lf 1204363)) (node (lf 131953275011216) (lf 792716001010778134) (lf 131953275011216) (lf 131953275011216)) (lf 14832853205) (lf 3318163)) (node (node (lf 711647915559436422) (lf 1135006070600597556) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 139100906021037) (lf 999920069864292384) (lf 139100906021037) (lf 139100906021037)) (lf 909387) (lf 94564845453317)) (node (node (lf 50031738707979) (lf 112158642585676) (lf 50031738707979) (lf 50031738707979)) (node (lf 14564270279) (lf 8191210156016643063868) (lf 14564270279) (lf 14564270279)) (lf 958563) (lf 113258758062158)) (node (node (lf 7046766631) (lf 6493893502061884063756) (lf 7046766631) (lf 7046766631)) (lf 14027448521) (lf 3293473) (lf 94568604221484))) (node (node (node (lf 122887) (lf 112155286749230) (lf 122887) (lf 122887)) (node (lf 103916265447589) (lf 8117459187627968741398) (lf 103916265447589) (lf 103916265447589)) (lf 16980353229) (lf 3441003)) (node (node (lf 14026940559) (lf 1080983764853276726) (lf 14026940559) (lf 14026940559)) (node (lf 69823216705583) (lf 7010555472807673069606) (lf 69823216705583) (lf 69823216705583)) (lf 8389533805) (lf 8926511150)) (node (node (lf 14832328853) (lf 1135020364251758670) (lf 14832328853) (lf 14832328853)) (node (lf 13893198019) (lf 8560289153779092930622) (lf 13893198019) (lf 13893198019)) (lf 1024123) (lf 116557293273172)) (node (node (lf 3020251171) (lf 7010609501709550452748) (lf 3020251171) (lf 3020251171)) (lf 1744981) (lf 3473717) (lf 954875281792467020))) (node (node (node (lf 1253509) (lf 8456536110) (lf 1253509) (lf 1253509)) (node (lf 3825655833) (lf 891803990382395424) (lf 3825655833) (lf 3825655833)) (lf 122060556402896) (lf 3219847)) (node (node (lf 10182836929063844724740) (lf 8855392020763685584954) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 466993) (lf 7010609521500759752752) (lf 466993) (lf 466993)) (lf 7584211047) (lf 6711328773)) (node (node (lf 122606218043535) (lf 119855223881814) (lf 122606218043535) (lf 122606218043535)) (lf 100344827939107644646129676) (lf 1040497) (lf 119855828156506)) (node (node (lf 90673421238059478307602444) (lf 990869989521358862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 52232775721031) (lf 3260741) (lf 10604232790))) (node (node (node (lf 10403029131) (lf 954862083760619572) (lf 10403029131) (lf 10403029131)) (node (lf 104466155389082) (lf 999900278654697504) (lf 104466155389082) (lf 104466155389082)) (lf 107598678076771388835266596) (lf 8926298119)) (node (node (lf 2214797335) (lf 1135009369135480890) (lf 2214797335) (lf 2214797335)) (node (lf 56630687899719) (lf 8560262124484747264048) (lf 56630687899719) (lf 56630687899719)) (lf 62129454063665) (lf 102263037575175)) (node (node (lf 55528894308389) (lf 138546787434596) (lf 55528894308389) (lf 55528894308389)) (lf 122609573945487) (lf 3244301) (lf 8926511206)) (node (node (lf 61027123585063) (lf 6493992585651732906004) (lf 61027123585063) (lf 61027123585063)) (lf 52232909905947) (lf 3473749) (lf 810742499382820908)))) (node (node (node (node (lf 1597587) (lf 981879285223211052) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 1044917583901622294) (lf 3959857203) (lf 3959857203)) (lf 139103053766869) (lf 3457381)) (node (node (lf 1187857) (lf 1135009369000722486) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 7674593222366639472676) (lf 16980091061) (lf 16980091061)) (lf 1007659) (lf 1135001672419213317)) (node (node (lf 12550627475) (lf 9298113889528636407886) (lf 12550627475) (lf 12550627475)) (node (lf 15638012101) (lf 8117459208518689669180) (lf 15638012101) (lf 15638012101)) (lf 13651140117477859147826) (lf 1135020364117164037)) (node (node (lf 11342766245) (lf 792710503452639244) (lf 11342766245) (lf 11342766245)) (lf 132505178595473) (lf 3260709) (lf 98966650519604))) (node (node (node (lf 1171591) (lf 1135009369000722478) (lf 1171591) (lf 1171591)) (node (lf 103366442524820) (lf 7674638252865355120666) (lf 103366442524820) (lf 103366442524820)) (lf 69825364451407) (lf 3375473)) (node (node (lf 936845489248256140) (lf 138546787418166) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12819316894) (lf 7010609516003201613862) (lf 12819316894) (lf 12819316894)) (lf 7315693645) (lf 981883683873701940)) (node (node (lf 14832607381) (lf 8855419056655101018196) (lf 14832607381) (lf 14832607381)) (node (lf 14698504331) (lf 8560280149878373056580) (lf 14698504331) (lf 14698504331)) (lf 2072701) (lf 131948912230405)) (node (node (lf 3959775243) (lf 7969885229540465754124) (lf 3959775243) (lf 3959775243)) (lf 51132995510293) (lf 3424567) (lf 113260301566030))) (node (node (node (lf 1384593) (lf 138546921832494) (lf 1384593) (lf 1384593)) (node (lf 1531963) (lf 855780690384781344) (lf 1531963) (lf 1531963)) (lf 14765719760) (lf 3441021)) (node (node (lf 12147957909) (lf 1135009369000951866) (lf 12147957909) (lf 12147957909)) (node (lf 97322144410151951708749891) (lf 7231979457584931782704) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 8523735143) (lf 8926511158)) (node (node (lf 999903581552459926) (lf 138546787434582) (lf 999903581552459926) (lf 999903581552459926)) (lf 8707854109071898132620) (lf 3227907) (lf 131950455947364)) (node (node (lf 103915728511117) (lf 8117360104038119899150) (lf 103915728511117) (lf 103915728511117)) (lf 12617996333166656897094) (lf 3490125) (lf 138549069316196))) (node (node (node (lf 11476787339) (lf 1080962874132316212) (lf 11476787339) (lf 11476787339)) (node (lf 8389107771) (lf 990896377800671264) (lf 8389107771) (lf 8389107771)) (lf 13208364209916567371814) (lf 10604306518)) (node (node (lf 3825410069) (lf 9298113888429124780108) (lf 3825410069) (lf 3825410069)) (node (lf 113263121064070) (lf 7010609525898806263864) (lf 113263121064070) (lf 113263121064070)) (lf 132507192074417) (lf 112156897542149)) (node (node (lf 99517413531813) (lf 138546921832548) (lf 99517413531813) (lf 99517413531813)) (lf 8781650092566125297862) (lf 3178773) (lf 1135039056553410672)) (node (node (lf 1450033) (lf 8560081965106489327636) (lf 1450033) (lf 1450033)) (lf 104576584816600607743361050) (lf 3424599) (lf 9297996777246626889772))))) (node (node (node (node (node (lf 1138821) (lf 918828890439909420) (lf 1138821) (lf 1138821)) (node (lf 7583703085) (lf 7969840197942238478356) (lf 7583703085) (lf 7583703085)) (lf 120960977551514) (lf 3342681)) (node (node (lf 13758505101) (lf 981883683269722164) (lf 13758505101) (lf 13758505101)) (node (lf 8389107765) (lf 972886377069330464) (lf 8389107765) (lf 8389107765)) (lf 13282160193960348811304) (lf 10604232709)) (node (node (lf 12416393367) (lf 8855419052257054507084) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 8117459206319666413624) (lf 5973286981) (lf 5973286981)) (lf 132506789224625) (lf 1135019265344110668)) (node (node (lf 810742502202318980) (lf 855780692867924016) (lf 810742502202318980) (lf 810742502202318980)) (lf 8781650092016033906830) (lf 3227927) (lf 138546921832453))) (node (node (node (lf 172037) (lf 94566456541228) (lf 172037) (lf 172037)) (node (lf 29140480991253) (lf 6936804516513626652694) (lf 29140480991253) (lf 29140480991253)) (lf 16980353237) (lf 3424615)) (node (node (lf 3288473613) (lf 1135020364117164086) (lf 3288473613) (lf 3288473613)) (node (lf 4228341807) (lf 8117360116132747804708) (lf 4228341807) (lf 4228341807)) (lf 1941675) (lf 94567060717612)) (node (node (lf 120407194820747) (lf 1080977167783592014) (lf 120407194820747) (lf 120407194820747)) (node (lf 6107537483) (lf 8191237178713918963774) (lf 6107537483) (lf 6107537483)) (lf 7852564533) (lf 1080980466318344197)) (node (node (lf 12416524453) (lf 990868890009731084) (lf 12416524453) (lf 12416524453)) (lf 16174948497) (lf 3522861) (lf 138549069316150))) (node (node (node (lf 79791760605869320014184452) (lf 113258154016814) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772698647) (lf 7969885237237047148570) (lf 31339772698647) (lf 31339772698647)) (lf 122610245034143) (lf 3424627)) (node (node (lf 1812127763) (lf 138546921832502) (lf 1812127763) (lf 1812127763)) (node (lf 4228325425) (lf 8560181054193896308774) (lf 4228325425) (lf 4228325425)) (lf 16980517101) (lf 1080962875676033076)) (node (node (lf 120958896783500) (lf 116556689080404) (lf 120958896783500) (lf 120958896783500)) (lf 51132727140421) (lf 16980476092) (lf 9060728918)) (node (node (lf 26941055131661) (lf 7674512145478718750734) (lf 26941055131661) (lf 26941055131661)) (lf 102762974726246480931749908) (lf 3473723) (lf 981901277603250260))) (node (node (node (lf 7379454317793767374980) (lf 837768495193604148) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 94905178115550791936065562) (lf 999895880608120864) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 59930430971973) (lf 3408255)) (node (node (lf 10256632912558071889926) (lf 1080966172667314234) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55531042086981) (lf 8117450194722365145136) (lf 55531042086981) (lf 55531042086981)) (lf 7449731119) (lf 1080966172666970117)) (node (node (lf 3422855203) (lf 1135026961187111002) (lf 3422855203) (lf 3422855203)) (lf 61029271347279) (lf 3211529) (lf 8926511204)) (node (node (lf 8707709974640019669132) (lf 8560262105793049591822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1549287205854838808) (lf 3490127) (lf 138549069332604)))) (node (node (node (node (lf 1204359) (lf 9298113870836938735660) (lf 1204359) (lf 1204359)) (node (lf 97318323159184) (lf 8560226080294565445652) (lf 97318323159184) (lf 97318323159184)) (lf 68725718605909) (lf 3473755)) (node (node (lf 9961448974183116652550) (lf 98964503052340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685107381) (lf 1044949469739221024) (lf 12685107381) (lf 12685107381)) (lf 893027) (lf 927836090298646572)) (node (node (lf 14564139161) (lf 1135019264605716556) (lf 14564139161) (lf 14564139161)) (node (lf 7047159881) (lf 7674701321951836094524) (lf 7047159881) (lf 7047159881)) (lf 1085498367919390896) (lf 112159246762060)) (node (node (lf 92370185240710) (lf 999895880944042032) (lf 92370185240710) (lf 92370185240710)) (lf 12396716465226540187664) (lf 3178785) (lf 837764099294576684))) (node (node (node (lf 1220741) (lf 1135006070465789998) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337380) (lf 8117423158830949711894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2072797) (lf 3342697)) (node (node (lf 5436219409) (lf 116556688949302) (lf 5436219409) (lf 5436219409)) (node (lf 8523341871) (lf 7674701308757696561188) (lf 8523341871) (lf 8523341871)) (lf 130857723052202) (lf 138546786975749)) (node (node (lf 8043618172539877081226) (lf 113258154213454) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758980291) (lf 8117540274411494113342) (lf 13758980291) (lf 13758980291)) (lf 1777849) (lf 116556688949253)) (node (node (lf 15637881001) (lf 7231952416195958210572) (lf 15637881001) (lf 15637881001)) (lf 6107619411) (lf 3211569) (lf 1135009371282964538))) (node (node (node (lf 1384583) (lf 8456421422) (lf 1384583) (lf 1384583)) (node (lf 1515577) (lf 972867685371379744) (lf 1515577) (lf 1515577)) (lf 14967054545) (lf 3252619)) (node (node (lf 1220629) (lf 8855364999165921312826) (lf 1220629) (lf 1220629)) (node (lf 499769) (lf 7674674293757002055728) (lf 499769) (lf 499769)) (lf 16980484269) (lf 98964973010996)) (node (node (lf 122606218076311) (lf 1080980467258097748) (lf 122606218076311) (lf 122606218076311)) (lf 100344827939109294114947140) (lf 8523604031) (lf 1135026961187028997)) (node (node (lf 90671650296583557193433100) (lf 828740400520101902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 990910679573102740) (lf 3547567) (lf 119857371365462))) (node (node (node (lf 2885787659) (lf 8855364995867386429492) (lf 2885787659) (lf 2885787659)) (node (lf 104466222637210) (lf 891813885987192864) (lf 104466222637210) (lf 104466222637210)) (lf 107598678076773038304280612) (lf 3539327)) (node (node (lf 86871620378758) (lf 102263037935674) (lf 86871620378758) (lf 86871620378758)) (node (lf 954873085387358340) (lf 8560181059691454447664) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129856913457) (lf 1135009369739460666)) (node (node (lf 93469629776035) (lf 9298239996915272777818) (lf 93469629776035) (lf 93469629776035)) (lf 122609573945547) (lf 3326217) (lf 138546787434503)) (node (node (lf 34637904994319) (lf 828743699054985236) (lf 34637904994319) (lf 34637904994319)) (lf 1777817) (lf 3342673) (lf 6862999537914772619308)))) (node (node (node (node (lf 1335435) (lf 94566456410156) (lf 1335435) (lf 1335435)) (node (lf 131953274978448) (lf 828744798566613014) (lf 131953274978448) (lf 131953274978448)) (lf 14832853197) (lf 3514795)) (node (node (lf 7600770206283894702214) (lf 954865381221548086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980091067) (lf 1044956066809085984) (lf 16980091067) (lf 16980091067)) (lf 909355) (lf 1080958476085460997)) (node (node (lf 1270046982567772170) (lf 9298239989218691383372) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15638012103) (lf 8560145037491505184828) (lf 15638012103) (lf 15638012103)) (lf 958547) (lf 981897977524863054)) (node (node (lf 7046766629) (lf 7674485122781442850828) (lf 7046766629) (lf 7046766629)) (lf 132505178595529) (lf 3359011) (lf 138549069316142))) (node (node (node (lf 188423) (lf 138546787041326) (lf 188423) (lf 188423)) (node (lf 103916265447573) (lf 8560181045397803286550) (lf 103916265447573) (lf 103916265447573)) (lf 1826911) (lf 3457387)) (node (node (lf 11879456909) (lf 1135026961187029046) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 8117360117232259432486) (lf 69823216672815) (lf 69823216672815)) (lf 7584194637) (lf 9060728878)) (node (node (lf 12684845197) (lf 1080980466318360660) (lf 12684845197) (lf 12684845197)) (node (lf 14698537163) (lf 8117459212916736180292) (lf 14698537163) (lf 14698537163)) (lf 1040507) (lf 119852807929861)) (node (node (lf 3959791659) (lf 7674701295563557027852) (lf 3959791659) (lf 3959791659)) (lf 51133264076869) (lf 3522869) (lf 981896879556739148))) (node (node (node (lf 1384581) (lf 138546787434542) (lf 1384581) (lf 1384581)) (node (lf 12416622761) (lf 972868784883023904) (lf 12416622761) (lf 12416622761)) (lf 14899970264) (lf 3375485)) (node (node (lf 10182981044251920580612) (lf 9298113878533520130106) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 466977) (lf 7674692308155511570480) (lf 466977) (lf 466977)) (lf 8523751535) (lf 138546787041285)) (node (node (lf 122608365592727) (lf 131948912345174) (lf 122608365592727) (lf 122608365592727)) (lf 114912724033677) (lf 1024113) (lf 6845923333)) (node (node (lf 97318390292645) (lf 7674584203072756809742) (lf 97318390292645) (lf 97318390292645)) (lf 52232775720983) (lf 3375437) (lf 1135026963469008986))) (node (node (node (lf 11476770955) (lf 8855392017465150701620) (lf 11476770955) (lf 11476770955)) (node (lf 1548349) (lf 855787287454646304) (lf 1548349) (lf 1548349)) (lf 61029942616103) (lf 138547525812229)) (node (node (lf 3825410071) (lf 9298086866831360507980) (lf 3825410071) (lf 3825410071)) (node (lf 56630687948871) (lf 8191345257408394657840) (lf 56630687948871) (lf 56630687948871)) (lf 7583965233) (lf 102263642112058)) (node (node (lf 55528894341157) (lf 8456552548) (lf 55528894341157) (lf 55528894341157)) (lf 131405666967695) (lf 3260685) (lf 9060728934)) (node (node (lf 91277957943850287122169894) (lf 6789194534027151147028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 104576584825608357357961290) (lf 3490133) (lf 1135001672419295276)))) (node (node (node (node (lf 1597603) (lf 1080958476085919788) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 6936723451720333836310) (lf 3959873587) (lf 3959873587)) (lf 14832853205) (lf 3506533)) (node (node (lf 1140973581) (lf 102263037575222) (lf 1140973581) (lf 1140973581)) (node (lf 16980091053) (lf 6936768495413189017636) (lf 16980091053) (lf 16980091053)) (lf 614443) (lf 1135001673023848492)) (node (node (lf 14698111123) (lf 954876379156611150) (lf 14698111123) (lf 14698111123)) (node (lf 14564335817) (lf 8560226102284798001212) (lf 14564335817) (lf 14564335817)) (lf 8389566565) (lf 1135020364721520718)) (node (node (lf 11879653543) (lf 882782497342226444) (lf 11879653543) (lf 11879653543)) (lf 14027432137) (lf 3162407) (lf 1080962877219536948))) (node (node (node (lf 1237127) (lf 102263037575214) (lf 1237127) (lf 1237127)) (node (lf 101167217803412) (lf 8117360110635189665818) (lf 101167217803412) (lf 101167217803412)) (lf 69825364418639) (lf 3441009)) (node (node (lf 1204243) (lf 8456536118) (lf 1204243) (lf 1204243)) (node (lf 12819316894) (lf 7231979452087373643814) (lf 12819316894) (lf 12819316894)) (lf 7315693613) (lf 98962892029957)) (node (node (lf 14832607373) (lf 9298140914424935563348) (lf 14832607373) (lf 14832607373)) (node (lf 1679437) (lf 8191345269503022563398) (lf 1679437) (lf 1679437)) (lf 8389566525) (lf 131950455947350)) (node (node (lf 12550774955) (lf 8560181039900245147660) (lf 12550774955) (lf 12550774955)) (lf 102762974726248130400632900) (lf 3473719) (lf 981897979068366926))) (node (node (node (lf 1646737) (lf 1135006070465806388) (lf 1646737) (lf 1646737)) (node (lf 32439015923739) (lf 891809487940616224) (lf 32439015923739) (lf 32439015923739)) (lf 827491) (lf 3473789)) (node (node (lf 14295441557) (lf 102263037804602) (lf 14295441557) (lf 14295441557)) (node (lf 13356277955) (lf 7674701315354766327856) (lf 13356277955) (lf 13356277955)) (lf 7449927759) (lf 9060728886)) (node (node (lf 999903581552459918) (lf 1135039055815114838) (lf 999903581552459918) (lf 999903581552459918)) (lf 8707854107422429315212) (lf 3260675) (lf 138546787418117)) (node (node (lf 6936768500368374268044) (lf 7674674275065304383502) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12617996333166656897046) (lf 3539277) (lf 10604232804))) (node (node (node (lf 13624270987) (lf 1135006070466068532) (lf 13624270987) (lf 13624270987)) (node (lf 33539064504365) (lf 999903577189629984) (lf 33539064504365) (lf 33539064504365)) (lf 13208364209366475784230) (lf 119857371734106)) (node (node (lf 5972893717) (lf 954875279644983372) (lf 5972893717) (lf 5972893717)) (node (lf 113263053914246) (lf 8191210153817619808312) (lf 113263053914246) (lf 113263053914246)) (lf 132507191877809) (lf 112157031759877)) (node (node (lf 6641602578041397330052) (lf 1135039055815114854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8191291231262545068174) (lf 3195157) (lf 131949851967493)) (node (node (lf 3288719405) (lf 7674674278363839266836) (lf 3288719405) (lf 3288719405)) (lf 104576584825607806998102042) (lf 3473751) (lf 837764097147093036))))) (node (node (node (node (node (lf 1204357) (lf 9298086849239174463532) (lf 1204357) (lf 1204357)) (node (lf 91882494582086001678942224) (lf 8117414150532183326740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 122060489179290) (lf 3359067)) (node (node (lf 13758734477) (lf 1080962874132430900) (lf 13758734477) (lf 13758734477)) (node (lf 8389107757) (lf 990900775847247904) (lf 8389107757) (lf 8389107757)) (lf 13282160193960214593576) (lf 10604290174)) (node (node (lf 14563877015) (lf 9298140910026889052236) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 8117504242315940200504) (lf 7047028805) (lf 7047028805)) (lf 1085498367919587536) (lf 112158642372613)) (node (node (lf 56628540203047) (lf 882802292242808880) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3326231) (lf 138547391611004))) (node (node (node (lf 303109) (lf 9298239971626505338924) (lf 303109) (lf 303109)) (node (lf 33538930286613) (lf 8117396137233185439766) (lf 33538930286613) (lf 33538930286613)) (lf 1810645) (lf 3457383)) (node (node (lf 5435957261) (lf 113258154016822) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 7305739405685070168100) (lf 8523341883) (lf 8523341883)) (lf 1958091) (lf 102263641554990)) (node (node (lf 120409073901723) (lf 1135020364117344334) (lf 120409073901723) (lf 120409073901723)) (node (lf 6107553867) (lf 8117459209618201296958) (lf 6107553867) (lf 6107553867)) (lf 7852433461) (lf 1135023662652096517)) (node (node (lf 15637749925) (lf 7231916387398939181068) (lf 15637749925) (lf 15637749925)) (lf 8855378520966094717072) (lf 3408175) (lf 10604232758))) (node (node (node (lf 1106053) (lf 1135023662652096558) (lf 1106053) (lf 1106053)) (node (lf 34638307581975) (lf 8560226083593100328986) (lf 34638307581975) (lf 34638307581975)) (lf 122610177917086) (lf 3473779)) (node (node (lf 10134659219) (lf 8855355991966666555450) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 8560262118987189125158) (lf 516153) (lf 516153)) (lf 16175177933) (lf 1135006070465789957)) (node (node (lf 990895282450497676) (lf 1135023662652244052) (lf 990895282450497676) (lf 990895282450497676)) (lf 44535388872717) (lf 16980345020) (lf 119853613268997)) (node (node (lf 24741897609229) (lf 675618011578810382) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400518164) (lf 3506491) (lf 1080980469405581396))) (node (node (node (lf 1138699) (lf 918833286741590068) (lf 1138699) (lf 1138699)) (node (lf 94905178124557991190806554) (lf 1044931877552914464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 59930430971941) (lf 3441023)) (node (node (lf 10256777027746147745798) (lf 102263037919290) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681115941660810297348) (lf 7969885249331675054128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194319) (lf 1080966174076698682)) (node (node (lf 87650737709102135901454371) (lf 119855223963738) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 100949364644900102929465414) (lf 3227913) (lf 9060728932)) (node (node (lf 8707709976289488437388) (lf 675621310113693716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1549287205720621080) (lf 3211601) (lf 918828887084220460)))) (node (node (node (node (lf 1335431) (lf 954857687458938924) (lf 1335431) (lf 1335431)) (node (lf 131953275011240) (lf 738672804677025814) (lf 131953275011240) (lf 131953275011240)) (lf 68725718605901) (lf 3490139)) (node (node (lf 9961593089371192508422) (lf 9298239976024551850036) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 139100906021045) (lf 990910671452045344) (lf 139100906021045) (lf 139100906021045)) (lf 893003) (lf 94567060389932)) (node (node (lf 1269787) (lf 112158642569292) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 7969849227131725791292) (lf 13490512069) (lf 13490512069)) (lf 1085498367650955440) (lf 954876379760590926)) (node (node (lf 11275657350) (lf 990896378270679102) (lf 11275657350) (lf 11275657350)) (lf 14027448525) (lf 3211553) (lf 1080958479173025836))) (node (node (node (lf 1351813) (lf 98964502642734) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337364) (lf 8191210135125922136086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 139103053717709) (lf 3359083)) (node (node (lf 9731956877) (lf 131948912230454) (lf 9731956877) (lf 9731956877)) (node (lf 34638576148527) (lf 8191210142822503530532) (lf 34638576148527) (lf 34638576148527)) (lf 1941613) (lf 138547391594542)) (node (node (lf 10403094669) (lf 9298239990318203011150) (lf 10403094669) (lf 10403094669)) (node (lf 14698520779) (lf 8191327250706466537534) (lf 14698520779) (lf 14698520779)) (lf 15638143161) (lf 116557159055444)) (node (node (lf 1400875) (lf 7674674273965792755724) (lf 1400875) (lf 1400875)) (lf 6107586627) (lf 3375413) (lf 102265185615930))) (node (node (node (lf 1646727) (lf 1135026961187029038) (lf 1646727) (lf 1646727)) (node (lf 3825655861) (lf 990882084149297184) (lf 3825655861) (lf 3825655861)) (lf 14832836817) (lf 3449251)) (node (node (lf 46732801122323) (lf 9298086856935755857978) (lf 46732801122323) (lf 46732801122323)) (node (lf 499761) (lf 8117396151526836600880) (lf 499761) (lf 499761)) (lf 15906480301) (lf 98964502642695)) (node (node (lf 122606218076303) (lf 1135023662786642004) (lf 122606218076303) (lf 122606218076303)) (lf 100344827885064449117683724) (lf 14093884496544365527102) (lf 1135026961925505114)) (node (node (lf 90673421238059478307651620) (lf 855761998686978062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120960776315028) (lf 3424579) (lf 131951999451222))) (node (node (node (lf 1812062219) (lf 9298086853637220974644) (lf 1812062219) (lf 1812062219)) (node (lf 855787295844155546) (lf 936849882931986464) (lf 855787295844155546) (lf 855787295844155546)) (lf 107598382910851810972958756) (lf 3277185)) (node (node (lf 1253401) (lf 9298239979323086733370) (lf 1253401) (lf 1253401)) (node (lf 954875284611965060) (lf 8191291214212866113584) (lf 954875284611965060) (lf 954875284611965060)) (lf 7584161873) (lf 102263037575173)) (node (node (lf 1351717) (lf 1080983765792981082) (lf 1351717) (lf 1351717)) (lf 114912858300559) (lf 3178765) (lf 138547525812326)) (node (node (lf 25841409253391) (lf 972858889278324756) (lf 25841409253391) (lf 25841409253391)) (lf 1794139) (lf 3375445) (lf 8855247897879028072492)))) (node (node (node (node (lf 1597579) (lf 8855419034664868462636) (lf 1597579) (lf 1597579)) (node (lf 1080961228892078224) (lf 972859988789952534) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16980353243) (lf 3375461)) (node (node (lf 927820697673220230) (lf 981886979388424246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12685058221) (lf 6789149506826970382372) (lf 12685058221) (lf 12685058221)) (lf 811083) (lf 1080958477495304236)) (node (node (lf 12550660251) (lf 1080976069211586636) (lf 12550660251) (lf 12550660251)) (node (lf 14027399365) (lf 7969876248729490063420) (lf 14027399365) (lf 14027399365)) (lf 811091) (lf 113258758176846)) (node (node (lf 7046832169) (lf 8117234002149041668108) (lf 7046832169) (lf 7046832169)) (lf 16174948559) (lf 3195173) (lf 98966650142772))) (node (node (node (lf 319495) (lf 8456159278) (lf 319495) (lf 319495)) (node (lf 846777897163456660) (lf 8560262110191096102934) (lf 846777897163456660) (lf 846777897163456660)) (lf 52232909938767) (lf 3506539)) (node (node (lf 14026940557) (lf 119855223881782) (lf 14026940557) (lf 14026940557)) (node (lf 12819316894) (lf 6936804525309719674918) (lf 12819316894) (lf 12819316894)) (lf 7584194605) (lf 927840488345157684)) (node (node (lf 14832607387) (lf 1135023662652112980) (lf 14832607387) (lf 14832607387)) (node (lf 13893197963) (lf 8191246189211708604484) (lf 13893197963) (lf 13893197963)) (lf 1007707) (lf 119855827861590)) (node (node (lf 3959808043) (lf 8191210129628363997196) (lf 3959808043) (lf 3959808043)) (lf 51133264076821) (lf 3359031) (lf 1135019266887614540))) (node (node (node (lf 1646725) (lf 1135039055815114798) (lf 1646725) (lf 1646725)) (node (lf 12416622745) (lf 828759092217905184) (lf 12416622745) (lf 12416622745)) (lf 14899970256) (lf 3391869)) (node (node (lf 10182981059645284720644) (lf 954865384040333370) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 401441) (lf 8117414165925346115632) (lf 401441) (lf 401441)) (lf 7584211023) (lf 138547391594550)) (node (node (lf 855771350710796430) (lf 138546787418198) (lf 855771350710796430) (lf 855771350710796430)) (lf 8707854109071898132676) (lf 211114689265776) (lf 131948912345093)) (node (node (lf 103915728511147) (lf 7010510423617259749390) (lf 103915728511147) (lf 103915728511147)) (lf 48934106488855) (lf 3440973) (lf 119857371660378))) (node (node (node (lf 13624254603) (lf 9298113875234985246772) (lf 13624254603) (lf 13624254603)) (node (lf 4094124085) (lf 891817184522125344) (lf 4094124085) (lf 4094124085)) (lf 57731273252903) (lf 10604306478)) (node (node (lf 5972893719) (lf 927853681880711244) (lf 5972893719) (lf 5972893719)) (node (lf 927851487757353094) (lf 8560280138883256778800) (lf 927851487757353094) (lf 927851487757353094)) (lf 111225344864161882050265136) (lf 927853682484691020)) (node (node (lf 88253503491431971867082756) (lf 1135039055815114852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 113813078204559) (lf 3326221) (lf 1135039055815114757)) (node (node (lf 91277957943850287122169870) (lf 7674638249566820237332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 104576584825608357357961242) (lf 3539285) (lf 94566456148012)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135001672419672108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 7305658333195195957270) (lf 1482805) (lf 1482805)) (lf 139103053766861) (lf 3539301)) (node (node (lf 2214731791) (lf 1080976068271767606) (lf 2214731791) (lf 2214731791)) (node (lf 1135011022429913260) (lf 7010555471708161441828) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 109412288176133264657432618) (lf 94566456066053)) (node (node (lf 14698111115) (lf 1135020364117229646) (lf 14698111115) (lf 14698111115)) (node (lf 15638077641) (lf 8117540273311982485564) (lf 15638077641) (lf 15638077641)) (lf 8389566549) (lf 1135020364855738446)) (node (node (lf 12416524455) (lf 891789696731185164) (lf 12416524455) (lf 12416524455)) (lf 16174948557) (lf 3375405) (lf 1135006072748081204))) (node (node (node (lf 1368199) (lf 1135019264605519918) (lf 1368199) (lf 1368199)) (node (lf 103366241058964) (lf 8560081968405024210970) (lf 103366241058964) (lf 103366241058964)) (lf 14967070927) (lf 3482023)) (node (node (lf 1543675923) (lf 138546787434550) (lf 1543675923) (lf 1543675923)) (node (lf 1564830) (lf 7305766428382346068006) (lf 1564830) (lf 1564830)) (lf 8389501005) (lf 1080962874132037637)) (node (node (lf 103364428988556) (lf 981901275455766612) (lf 103364428988556) (lf 103364428988556)) (node (lf 44535388921925) (lf 8560280150977884684358) (lf 44535388921925) (lf 44535388921925)) (lf 8389369917) (lf 138546787303429)) (node (node (lf 12550758563) (lf 8560226075896518934540) (lf 12550758563) (lf 12550758563)) (lf 102762089264516544363790356) (lf 3359035) (lf 1080977170870698062))) (node (node (node (lf 1384601) (lf 98964502659124) (lf 1384601) (lf 1384601)) (node (lf 94905178124558541550665770) (lf 936845484885409824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 843875) (lf 3506557)) (node (node (lf 14295670933) (lf 8855419042361449857082) (lf 14295670933) (lf 14295670933)) (node (lf 13624713411) (lf 8117423173124600873008) (lf 13624713411) (lf 13624713411)) (lf 7449927727) (lf 927843786880041018)) (node (node (lf 999903581552427150) (lf 131949851967574) (lf 999903581552427150) (lf 999903581552427150)) (lf 8707854109071898083468) (lf 3416479) (lf 138547391594596)) (node (node (lf 8707709976289488486564) (lf 8117423154432903200782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12617996333166656798742) (lf 3408207) (lf 138549069316198))) (node (node (node (lf 1155085) (lf 98964502921268) (lf 1155085) (lf 1155085)) (node (lf 68723570860085) (lf 936856480001851424) (lf 68723570860085) (lf 68723570860085)) (lf 1908841) (lf 131951999639664)) (node (node (lf 3825475609) (lf 1080976068271849548) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 7305793459875714990136) (lf 4899528773) (lf 4899528773)) (lf 132507057856721) (lf 1080976068271767557)) (node (node (lf 774711505958748292) (lf 131949851967590) (lf 774711505958748292) (lf 774711505958748292)) (lf 8781587041621250719886) (lf 3277077) (lf 131950321844336)) (node (node (lf 62125695688749) (lf 8560117993903508357140) (lf 62125695688749) (lf 62125695688749)) (lf 122060556427466) (lf 3211609) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 1335429) (lf 927836089694666796) (lf 1335429) (lf 1335429)) (node (lf 132503030833321) (lf 8117423157731438084116) (lf 132503030833321) (lf 132503030833321)) (lf 1810525) (lf 3391835)) (node (node (lf 7527046280383705464964) (lf 98964503035956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 68723570810925) (lf 1044943972181000224) (lf 68723570810925) (lf 68723570810925)) (lf 16175145161) (lf 10604306558)) (node (node (lf 12416393365) (lf 981896877409255500) (lf 12416393365) (lf 12416393365)) (node (lf 5973352521) (lf 7231979464182001549372) (lf 5973352521) (lf 5973352521)) (lf 1085498367919587504) (lf 112159112544332)) (node (node (lf 88859811120685952419553286) (lf 972874283179769904) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 62127843434573) (lf 3162395) (lf 138546921832455))) (node (node (node (lf 565253) (lf 1080958477025542188) (lf 565253) (lf 565253)) (node (lf 31339638464533) (lf 7010609507207108591638) (lf 31339638464533) (lf 31339638464533)) (lf 16980353229) (lf 3228009)) (node (node (lf 3288604689) (lf 1080980466318344246) (lf 3288604689) (lf 3288604689)) (node (lf 4228309039) (lf 7010609514903689986084) (lf 4228309039) (lf 4228309039)) (lf 1958059) (lf 131950321729582)) (node (node (lf 120409073868947) (lf 113258154197070) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107521035) (lf 8191246185913173721150) (lf 6107521035) (lf 6107521035)) (lf 1908953) (lf 1135023663256404052)) (node (node (lf 12416589993) (lf 7674638245168773726220) (lf 12416589993) (lf 12416589993)) (lf 5839167571) (lf 3440943) (lf 981886983952089146))) (node (node (node (lf 1187975) (lf 116556688949294) (lf 1187975) (lf 1187975)) (node (lf 11437260579666835947558) (lf 792723697592205344) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14967087321) (lf 3506547)) (node (node (lf 10403094675) (lf 9298077849736501100602) (lf 10403094675) (lf 10403094675)) (node (lf 516145) (lf 6936804530807277813808) (lf 516145) (lf 516145)) (lf 16175177901) (lf 1135006071070359604)) (node (node (lf 120958896734348) (lf 116556689096788) (lf 120958896734348) (lf 120958896734348)) (lf 51132727140365) (lf 139104060407996) (lf 1080983764853276677)) (node (node (lf 26941055082509) (lf 693632410088325134) (lf 26941055082509) (lf 26941055082509)) (lf 119311307415701) (lf 3522875) (lf 1135023664934125652))) (node (node (node (lf 1006739467) (lf 8855355988668131672116) (lf 1006739467) (lf 1006739467)) (node (lf 105016045559963) (lf 846777889042399264) (lf 105016045559963) (lf 105016045559963)) (lf 57731139018789) (lf 3473791)) (node (node (lf 711652314142883974) (lf 1080966172667330618) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7822338331541218279556) (lf 8117459201921619902512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1974385) (lf 1080966174210916410)) (node (node (lf 11208532131) (lf 1135026961187127386) (lf 11208532131) (lf 11208532131)) (lf 100949364644900102929465358) (lf 3260681) (lf 138546787434501)) (node (node (lf 34637904994343) (lf 6789077440436839301140) (lf 34637904994343) (lf 34637904994343)) (lf 1777877) (lf 3244369) (lf 1135001672419229740)))) (node (node (node (node (lf 1597575) (lf 1080958476085805100) (lf 1597575) (lf 1597575)) (node (lf 1080961228892078224) (lf 747680004065984534) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 68725718556749) (lf 3539291)) (node (node (lf 113810124972175) (lf 1080962875072053300) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107373) (lf 1044953867785797664) (lf 12685107373) (lf 12685107373)) (lf 892971) (lf 981879285827190828)) (node (node (lf 50031738707987) (lf 1135019264605732940) (lf 50031738707987) (lf 50031738707987)) (node (lf 14027399367) (lf 8117423179721670639676) (lf 14027399367) (lf 14027399367)) (lf 1085497268139327664) (lf 113255469662213)) (node (node (lf 1384489) (lf 639588115048153100) (lf 1384489) (lf 1384489)) (lf 132505178595533) (lf 3244321) (lf 1135001674701570092))) (node (node (node (lf 1613957) (lf 102258474139694) (lf 1613957) (lf 1613957)) (node (lf 93091568025196665124454420) (lf 7969885235038023893014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16980353237) (lf 3391851)) (node (node (lf 11879456911) (lf 138546787303478) (lf 11879456911) (lf 11879456911)) (node (lf 69823216705591) (lf 7969885242734605287460) (lf 69823216705591) (lf 69823216705591)) (lf 7584194661) (lf 138547525812270)) (node (node (lf 12684845205) (lf 1080977168723214414) (lf 12684845205) (lf 12684845205)) (node (lf 13758980235) (lf 8191345265104976052286) (lf 13758980235) (lf 13758980235)) (lf 15571026104) (lf 116556688949255)) (node (node (lf 3154485291) (lf 8117396131735627300876) (lf 3154485291) (lf 3154485291)) (lf 6107586579) (lf 3424565) (lf 927853684028194892))) (node (node (node (lf 1187973) (lf 119855223881774) (lf 1187973) (lf 1187973)) (node (lf 3825655849) (lf 855775192826560544) (lf 3825655849) (lf 3825655849)) (lf 122060556402896) (lf 3187075)) (node (node (lf 46732801155093) (lf 927843786276061242) (lf 46732801155093) (lf 46732801155093)) (node (lf 499745) (lf 8191183127821809025072) (lf 499745) (lf 499745)) (lf 1957999) (lf 98965107228724)) (node (node (lf 122608365592731) (lf 1135026961187029078) (lf 122608365592731) (lf 122608365592731)) (lf 100344827939109294114947084) (lf 1040509) (lf 119855223881733)) (node (node (lf 90673421238057828838834188) (lf 891790796242812942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 52232775721043) (lf 3490115) (lf 138549069316182))) (node (node (node (lf 9597722763) (lf 927840487741177908) (lf 9597722763) (lf 9597722763)) (node (lf 103366643761306) (lf 990893079265738784) (lf 103366643761306) (lf 103366643761306)) (lf 107598678058756990325784612) (lf 3309953)) (node (node (lf 1677910037) (lf 1080966173606936634) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 8117540266714912718896) (lf 1630279) (lf 1630279)) (lf 7584161841) (lf 102263507894330)) (node (node (lf 55528894275619) (lf 1135026961321525338) (lf 55528894275619) (lf 55528894275619)) (lf 122609573945543) (lf 3195149) (lf 8456552453)) (node (node (lf 34637770711055) (lf 990873288056242196) (lf 34637770711055) (lf 34637770711055)) (lf 52233044189267) (lf 3424597) (lf 9297969755648862617644)))) (node (node (node (node (lf 1335443) (lf 9298140892434703007788) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 990874387567869974) (lf 3691421747) (lf 3691421747)) (lf 1810651) (lf 3424613)) (node (node (lf 927828394321764486) (lf 1080966172666970166) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 139100905971885) (lf 7010510435711887654948) (lf 139100905971885) (lf 139100905971885)) (lf 811051) (lf 1080958477629521964)) (node (node (lf 14698143899) (lf 1135019264740130892) (lf 14698143899) (lf 14698143899)) (node (lf 14564270277) (lf 8117450201319434911804) (lf 14564270277) (lf 14564270277)) (lf 811059) (lf 113258758193230)) (node (node (lf 7046897705) (lf 675616912067182604) (lf 7046897705) (lf 7046897705)) (lf 14027448465) (lf 3227941) (lf 837768497341087796))) (node (node (node (lf 581639) (lf 1080966172666970158) (lf 581639) (lf 581639)) (node (lf 103366442524836) (lf 8560280124589605617686) (lf 103366442524836) (lf 103366442524836)) (lf 69825364451415) (lf 3285391)) (node (node (lf 14027202705) (lf 131948912345142) (lf 14027202705) (lf 14027202705)) (node (lf 1564858) (lf 7010591501604692099110) (lf 1564858) (lf 1564858)) (lf 8389501029) (lf 98965106901044)) (node (node (lf 12684796045) (lf 116556688965716) (lf 12684796045) (lf 12684796045)) (node (lf 14698504387) (lf 8191345268403510935620) (lf 14698504387) (lf 14698504387)) (lf 1007675) (lf 9060515926)) (node (node (lf 3959775267) (lf 8117450174931155845132) (lf 3959775267) (lf 3959775267)) (lf 48933972254741) (lf 3408183) (lf 112160790265932))) (node (node (node (lf 1253521) (lf 131949851967534) (lf 1253521) (lf 1253521)) (node (lf 101716906541208) (lf 846773490995822624) (lf 101716906541208) (lf 101716906541208)) (lf 14899937488) (lf 3416479)) (node (node (lf 12147925139) (lf 1080966172667199546) (lf 12147925139) (lf 12147925139)) (node (lf 4765294659) (lf 8560136023695180660784) (lf 4765294659) (lf 4765294659)) (lf 7584210991) (lf 138547525812278)) (node (node (lf 999886538786652302) (lf 8456536150) (lf 999886538786652302) (lf 999886538786652302)) (lf 8117504253868195217548) (lf 3162371) (lf 131950321729636)) (node (node (lf 97318390243469) (lf 8117315068041846112270) (lf 97318390243469) (lf 97318390243469)) (lf 52232641372183) (lf 3457357) (lf 131951999451236))) (node (node (node (lf 10403045515) (lf 954862085505450036) (lf 10403045515) (lf 10403045515)) (node (lf 4094124077) (lf 936853181466918944) (lf 4094124077) (lf 4094124077)) (lf 13208364209916567371846) (lf 113260301967438)) (node (node (lf 2214797333) (lf 8855392030659290234956) (lf 2214797333) (lf 2214797333)) (node (lf 109964519030918) (lf 8560289146082511536176) (lf 109964519030918) (lf 109964519030918)) (lf 132507192074449) (lf 112155958018053)) (node (node (lf 99517413499043) (lf 131949851967588) (lf 99517413499043) (lf 99517413499043)) (lf 131405532684431) (lf 3162383) (lf 1135039056419192944)) (node (node (lf 91277957943849737030778894) (lf 8117360107336654782484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 104576584825608357357895706) (lf 3408215) (lf 8855274919476792344620)))) (node (node (node (node (lf 1089541) (lf 94566456524844) (lf 1089541) (lf 1089541)) (node (lf 31339638579221) (lf 7969786155846221561878) (lf 31339638579221) (lf 31339638579221)) (lf 14832853197) (lf 3359079)) (node (node (lf 3288473615) (lf 1135019264605519926) (lf 3288473615) (lf 3288473615)) (node (lf 1564735) (lf 7231916400593078714404) (lf 1564735) (lf 1564735)) (lf 1958125) (lf 94566926499884)) (node (node (lf 14698373275) (lf 9298140911126400680014) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 8560280145480326545468) (lf 1663051) (lf 1663051)) (lf 8389566517) (lf 113258758389838)) (node (node (lf 15637749927) (lf 936825693675978764) (lf 15637749927) (lf 15637749927)) (lf 14027432081) (lf 3440941) (lf 98966650732596))) (node (node (node (lf 1630343) (lf 112158642372654) (lf 1630343) (lf 1630343)) (node (lf 34638441930791) (lf 8117423161029972967450) (lf 34638441930791) (lf 34638441930791)) (lf 14967070879) (lf 3359091)) (node (node (lf 1812111379) (lf 1135039055815114806) (lf 1812111379) (lf 1812111379)) (node (lf 12819316894) (lf 7674701309857208188966) (lf 12819316894) (lf 12819316894)) (lf 8389500973) (lf 1080962875541815348)) (node (node (lf 120956615032972) (lf 1080980466318475348) (lf 120956615032972) (lf 120956615032972)) (node (lf 42336231399437) (lf 8560289163674697580624) (lf 42336231399437) (lf 42336231399437)) (lf 114852565098911132447113276) (lf 138547391594582)) (node (node (lf 12550758539) (lf 8560262104693537964044) (lf 12550758539) (lf 12550758539)) (lf 102762974726248130400632852) (lf 3391803) (lf 1135020366399242318))) (node (node (node (lf 1646745) (lf 8855274923874838855732) (lf 1646745) (lf 1646745)) (node (lf 94905178124558541550665754) (lf 972874282441244704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 811075) (lf 3539325)) (node (node (lf 7822230218758660702340) (lf 9298140900131284402234) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1613893) (lf 8191210149419573297200) (lf 1613893) (lf 1613893)) (lf 8523735119) (lf 102263641784378)) (node (node (lf 158331889188880) (lf 138546921832534) (lf 158331889188880) (lf 158331889188880)) (lf 52232238784583) (lf 3514795) (lf 138547525812324)) (node (node (lf 8707655931444491223180) (lf 8191210130727875624974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1777753) (lf 3440975) (lf 1135039058096914544))) (node (node (node (lf 9887652990688889487364) (lf 8855419039062914973748) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860077) (lf 972885277557686304) (lf 68723570860077) (lf 68723570860077)) (lf 62129454243941) (lf 138549069316101)) (node (node (lf 5972959257) (lf 1135019264605601868) (lf 5972959257) (lf 5972959257)) (node (lf 5973286983) (lf 7674728341350577111096) (lf 5973286983) (lf 5973286983)) (lf 132507057856689) (lf 1135019264605519877)) (node (node (lf 810740302977712260) (lf 138546921832550) (lf 810740302977712260) (lf 810740302977712260)) (lf 8781650092566125297806) (lf 3326229) (lf 131949851967495)) (node (node (lf 3288719377) (lf 7010609506107596963860) (lf 3288719377) (lf 3288719377)) (lf 122060556427418) (lf 3227993) (lf 8855355984270085161004))))))
set_option maxRecDepth 524288 in
private def p17359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116c2384763898e1d8a5b3c03b16cd2d062668b88805700ac5b442f5807e0bd217bc03f05ed0bee01f82fa85f300fc17c418d807a06320bec02d02f9025601c809481d300ec07440eb807603aa04bc039012d024601c8090812700e404940878052021a06fc02b01bd039e01d80e682f700b40bd4183805a060a0bfc02d02fd0606016818085d300bc17442e7805e0b9a175c02f05d50bb601782ec958f14c45de4a77805a29da2abc55700012a960488079152b01ec25547e7952a080410187e6952b21540fd88248ca303ec3284a57952a299c1688a56952b0b4c16a8ac68c43051c0a08071010d178e126862102e62a9423a8a9486cf14cc26f83670a9a2d042f14bd3897605cc0e64ab7949e0b4c55b4bbd8a6a14cc4b74b9988b611744b84b4985a629823b1c2090ec52aee16882d514e1214e27084d910a52936540846714992a7622c8a9b87d22f4a54bc3eb08ad29de025800d02fd29d64ef8b2906c22c9a4e6ca75139a0d8453b476389ca0e6428545bd88ba13740c2847883bf00ac01781de8ac315842de46238a3612dc22d85310c2a16b43298471045e0ee429f45a18b62099e31e85a083bf0f9c1e54189864a2d0a003c1df04ce001a022c28b005600b411e40078a9e188c0228053000e0624016802f0db21ac43b18771056e1bbc153845b09ba061455d8a9704f206d42338b99177a11e2311c02b005a188c365426783be153c13346d589ca0e541c04267808a014c003818900a2087412b82670db20adc3588771054e1b52312c1b51691099e0ef862504ce1d8a523c4e5072a142a133c04f00a6082c25b851f0a6200ac014802d0d621a7c14181af03f605cc0e68a471536168c16485cb153a197c133853f080e04fa3b4c3ab086e0fd239fc73f1625178631e85e08e7f119c583462182e618822d3c1730b4d1ba629b81b5055a097236ac185049a2ada312c029005a2f8a311c28b0479188625d845b0a460a0410b824d08d6186611585bf8c3218f42d845bb836609dc5cc45a78a46116c25d81fb035e0a0423581cd08f7185c326859e83bf11ec3b486ad09ba11f43ae845b17ca1b540c284790c42188c31286570c9a18f42df85a70b762fac36386e903be1a6c0fd873e8dd31ab40278029005a014c0fc820b03e606b40da81e305121ba25f5c217049a091a5f4c4a70a152f9e2d485c296bb2d7428c4b3585e62cd25f2c2ab0f09077e014802d03be07940d681bb04e61ba45cc86d497c706ec5f0c28f03c51c6e1ce850488f71e1423d871b17bf13941ca85048e7f06bc0f9447b88f610ec39f447b89be14cc3ae845b0ed21ab4155854d0cce18f43128bdf0daa061423d4bdf8ed20bcc39f4bdd8c4619342ef4bdb8c7a18625ecc44108ad0236018808c8acb192c2b280428bcf0e2c2f3804297af185c326865897ab040c0314bd387d6018a320c6570c8214625e1c54f0e85160e0af8bc30b05194601383b70606034c2fec5fd0af719442bd4bd18a9e1dca5e7c7f104fa1fea181c30307c92f36021807f176a158a5b3c10501cd15be5b3856e97970fac5d64bc9854a0a8c42c45b98c9a16e25e3c5230c87193432185188bff192c2ff4bc58b1615de32785769787192c2c74ba997862ea44a74bc3886e10ec48f4bc1854a0aa444c4bbf8866115a5decb9f0b852eee02185650c96163c0af4bb9855a230a2fdc3d90bf611da5dbc409122d2ed6328856e97670bfc5d8c3e50acf010c2b386008bcf159432585e68b2f192c2cb4baf8ec61d940314bad8746018a5d5c10b00c5183621b83ab07ea183430985c50cd20984249854c975310e448e4ba7885e15225d2c2db079109b608a828f04d9171e2e385cb0c1d17e632685f89747172c2e34ba18b762e7e31e862496eb12745ba85c296e714dc1578b72973b07ec0fa4b9b96b2194a5ccc53705422dca5bcc45d16f12e5e1798476972b0a4c2a14b938986150a5c8c38f06f92e365c6826e8b0f193c2c34b8f8ace010a5c6c4a9080515862b0859c9717131428246338c66127232ac4150a8915762ae8654971306ec147808503c118163308604884f10bc2a242118526109a106c21100b208325c3c45d08f518b62b0862d093918be24e81f30c5e195c2d24b85893a194c330862c8abf157c3064b83810a078a5c0c6570c0d0cbe197832b00392d5e5ab860696a32dec33245d78c7a175a213c42716a12dfe1d4840907e52df62d38b7b8c9a188a5a2cb4509392de6179847a8bf7189431e85fa96ef12743058b758c7a18ca5b9c21b04b92dc61d383d896df10642a04b6d8846150257bc4f309da2bda5b5c6050cc2194a2d4c63d0b512da606280de8acf18dc2b342f585b60bd25b3c6510b192d96015810700c52d8e0dd84aa951700f40ce80628b2b00fc1898062833313bc2798a8a831719442ca4167833200f40b3818a96c300f40cd818c87370e6c0314b5f96be14fc32985610b7a18fc12e84970a312d7e245848f0a3209745aec6430c9a17025adc3e708a510462088b4f887a2d3a091c5d9093a157c31a41218242048c00e4b598cc216f25abc55d0cc52c2e58389b1068a2c2a5a3c45b0a4612ec5a34b5589960a6c2a14b5381ba05025a8c4c90a8d2d3e19983fc969b198c5a5c6570b7d2d2610c825c968f05cc238426d837609b25a2c6570c5d2d0e29a83a908160fca5a0c55f0cd1) (ReplayFast.packedGroup 6 0x117c2b442d988be0b62216c299190102b626d8b9680f302bc03c406f815a01ba186c4c908590bd618682f4865f0cbc08c826e8b8f03ec2fe45b78536151a1fbc43907ed0f862e3826286e32d5c2a6436f834e2eaa172c1a102f50b5e07a82d707aa0f84172430f8c8216dc1234149861e0dbc17c40938292024a0a6c0af012a01e454a40b181620dc40a6809287a30f441f14bf9815e2fe20eec49f094e0772202c0b101290d4e05a8352824f02dc0d48503041d007620281270039320e25e8323081a0d2a640c4310a9118d605786349813103c6044c7f86420d2a63ec7d10f8210d43ea4c6989862db21aec4af06b90b761738bb705ba0de25c7c01905ed0d4e1a980868c03019c04d80808ba3004404a41e5971e18041f141db83b6128c0f243e18ba20f8261dcc6902bd2ede16d830d05cd1a1e052834501011a16078858301c912ae0d5806286e71a1c3428062800b001400580628007000c004806280eb01cc03a84aa86330c64175436d86da0dcc255464784ea0a8c3124297852e30ea1bbcbb712dd0dd61ba83770955052e0a5864683a30f5407241cb8396123c0e84c7b8036005c175805f01bd17f606985fd07c131e60648b6680f301e404a406d80da022a63bc57d01a5078e016802903c531d6034807e80df01bc04a4c73817e1942638c6290b86098a2b3c567060515be050806900fe15bc0af4c6f96b216b25c1c08f06fd184625c82e31705158e308856298db081c0d58506823b148c233822a8237047408d801c98d7159c1f04105820a03a22e8c5d10c0131a62c6857b01a100ae080802a98cf13340f14c65865a104c2004c6389521012630c3ab07f5313e1718c4e98bf068c0c1454389860a342a14c158ed2103460a450f82e6314a286c50f093e143238dc4c50e352e5e22e8b9698bb13b41b24c5b842e164a62cc10301d510b6216854898af0b7c23445ab8342082a102c195014601fc1028bb50b55315610181cc84b7125c12d864098a7218410b851898a32f6c3054c4f88d20d2c626c5d90c35312e0d2818298930c641764c478bc20d92622c1b304b9310e06b823886bb11fc234435786ba12841ab438189fa13dc255437b86f60e02620c2ab05460a9c44d4c2980ba30a261fc213034e06a4297431386260be261ec49f094a0d6261dc4cb0a9130de0568c368b2f165c2b8807e82ff06840bf4c39834605f2430c217049a08aa3f7c86104ee1fba3fcc28104ea1fe261bc06f010d300e2148c02986b0eac1d3893a98672d7431244858ac618442424c3187560e9c49e47eb850a09e414187ea8b0303442bd8580985f13842a64c2d8b5e08b2615c2171821305e28e8c1697c714745f14c1d8972307212fc21904ea097a614c0570425309e19183508523132c14885428493093410b8248984b06ec611c28f04d111ae0b9852308d5308624d8264983f05cc11543f587520fd260ec2e308e1306e15e826b851609aa60cc0dd0471125624a83f29827147c25f8c12982f12f429f4c15897a2f925d0cba1048d304e143853e98231174321463d89c618f2607c3ab075224ca28cc5b30a3130360ce818c981703741e643cb85d20f2a5fac28f17e9098613b81b304c130261d383ba980f0cb420f8402980b06ec1344c03899a02141ac4c018a4a190a5c6c11f17192ffe2f9865c97fb0cb4209811f08052fee17483c8889f10ac227464985c619225fcc07701212fde1cb845697eb06ec1374bf3851609ba5f8c1a704ad2fbe1ec85f90c11294e5f283f688eb294c23a8a8e8c8b12e432246498812192430f4bed8cc62e0430f4be596d614fa5f1c4bf0a7d2f2e2148458977b10ac2a2409380ee024a5c4c3e70a5d2e0e2348b7f87762da62f9861a883b132420e854096bf13242168540954b132421885408ed30eac206866f86460fca330c65b0a7d193e21585408c9b0ea4325c32507e519261dd85ef0c11191e06480e68c8b0b8c234463f896e14fa04bc0af012d18f60d7862886f712941bd461f8646187a31bc53116bd18d601c8aa48bf711742fd463387422f2a306c5370c19189629b86248c5714cc3b44627899a2e0a30fc53516fd098629b826088d3116c23440d18046034223bc45d08ed05d6012817485cb009c172407f804201fa040c0210101039601980e481c700cc071408b8062022a06ac02301a9061e01a818681a7008c069447988ba11e22c9c6610b25059633081648c27198430f45b58cc216d2000c6370001174631b85d08b3318dc2cc45738c6e15ca2f4c6370bd1156632585588b97192c31345b38b9616ca2d1c5cb0b4515a630985688be7184c2f945d98c261762314c63d0c650b6632682d88b5f19342d745ef8c9a17ba30bc64d0c2d17262e4862a8c07172430145eb8b9217aa308c6110c5118c6308866e8aaf193c2ab459b8c9e166a28cc6490a31173e32385188b9b191428c45938c7e146224ec635093915ae318849c85b3173416c45698b9e0b620b2c59302c9010e2b580428ac715a4021455b8ac6010a000c55b000115662ac80008caf0b8c25c852106a201f40f1816d08e1181e33186570c0e0fea12ec53704b9099629b826484bf14dc12f42638a6e098a29fc5310a7d1536299854c87ef14d41fb43fb8a6a0fea1f9c53507e50fd629a83f487f314d41fc446b88b611aa237c45b08dd11b622d846c88e3)) (q (ReplayFast.packedGroup 6 0x2c8a00fcc8b034e007c59480a90a562cb407f830702be16342c7857b0bfe024c504810b01a2087412b810301d9034606a80d1076e02f45918a2d005e2f52085c0ff16520c1c054815f0b1e17fc0498a090b1a15ec02f8257043a035461d83b5148204d45974093825e08cc0ac802b07620f9200fc1a70426322c0d3850302162cb400f8107020603b4504401f9916007c1c983151646024c0e88a08812703fc32883b718e602f41818a41145a17fc049858f199a277a00fcb31061603fc0318b65005e00b400f802914122c8c55689b5076e119c33881930142159a085c5031662069c18d836f16ca00bc016801f005228245918aad136a03dc23383050ce2064c0508bba81d7042c16482d315f60b3c58882d515be069c0ea8a0901ee2fc410e829501d628b405e80d10af616340af80990415075608381d18466095a076c15d145a02f40768057085a30a410584c703b207541ba89b5164e02842c181d082170b241698afb0216040c516805705aa2b7c0d382cf1622082c0e081d9136a17f4520813508a533fe32282e3196133f61ce845899d70f7c1db8cea99f70a042874cf9823e32ea66bcc13050e05cc66b8658984b30946628bf498330a2c60c464b875610d43254cf7886a305267ac299084d33ce191862883bb081c0ee4c55872a3152656c417195930762908c1c8c8b1484322446b897611aa30cc4bb08d605cc30c442f885e122a61ec2e3093116de21680af02b9091e10d82470dd112562158cac891b0adc0ac448b899616da195c3a90816125429f848b091a190c3048b4286330e741ac8357187a0cac18c871a99e309ec4144cef85322ef2676c3a9074e2542091c321024533ae1a5838508ad1ba610d86e899d3045c0ab42db85b60ba2610cb4b1702308205cc08f0171339e272837c98af11f462b441b88360ffa5a9c42516a5308661083fa99cb14dc0d984b50c512fb61ca844108a91656263833309ca0e545238bdf06f2081c2ca4b5797da1532335cce308722d5a19acc3719460cd41bf4491974619ac2e2855f075610dc2a6849107f522162a084c31109335666a85c2871f13941c74ce389be10e42a64ce189be10ec2a6443d872a10f422a484189c2210266fc4a1094a141a420c4df108133761ce850c99b72e7c2de4101820203a25cdc25d173614fa66cc4a10805335e2d7822a985b069c5b24b8b807600e40aa4569985a19620eec1a303ba15a2123c1850b8216e412344958cb2194c321860509290e3e1c78b8a99ab14dc0d98c9f8642327a669c47b17a533462df822e98df08640d9817304c631bc1174655852619522a4c2990a91333e5ac861499030a642a244e3864a138a20fc41f1901333604e815e88870ccc2214ccb89861502221c443080133265ac8a9481cf0404073462f88ba13740c2862e85db312417683150a0931fe0c28b8696c710e43264b5796ae192a216c15d02b201dc04a432f899210b20bbc29503762d8c3138177065d300e18a82ec81c702f407780e28247048c63f464987521922196c32d1805331e22e84db064a18a2662c115057909ae08a826a9987103c20589069943086c28e8cc298cb0494632441388263282642c429052a3212661c3a70c6d0fd620583f4991b102c6464cc185c631fa65cc2e31971138e27186288adf03dc2b74c678752319a65fc28b03c12f165e2815e8b0302fc06840e38b02038a61dc0bf01ee30ea65ec023004e0f0a65dc333087a100265cc3c3184e032c65bc07d027932d629b821b16ba16ea274c2e30a42116c191840909662f6c2eb86290c8a13a41a54cb3876e2a32658cc4d184d173e2f985ce995f10fc0ab4cad822e10fc1ff4cab88ba136c3144c278812309a632c43f18c932a624d8262935b032c1e149ab935a0d0c4d54ca1887e319419b812096fb10fc08b8c6487c30f8464d447983e62df423c4179885202146508178994f10a464244978752135c0da85370966326c0f18517092d031e06380de892f14dc304860f0c862e8c24b8264862f0c5c1734c9b8812326a650c29501b23012633c32507f1078e2048323194105e626684a7187a319c0f181790735076e016802903b52c163d582770f1d26be5828345135d325e2048c96994b017402b820a994702cc0434ca196ee326a64fc4c10c5132760d3820a980b10a4042814685130a246024c6398c609ba187c45d030a0c3a64bc52105c6325c64dc3a91935195e5ed85d70cad326e19183f89933164c30a4c9798a211c264ac31705d5323e0a380b30c4132266478c89104d324e46182a710b1042608480de992311fc4bf4c8f840607ec42b4c8d87520fe2645c03b00720572644c2010fd1321e57789f7076e2b8a449c893054a0a84455489391aa0aa444940e7818a039a642c0850285046e20b833702360ffa19bc33707f932061968085099a0d6a638c2bd056e31b608a8bf487370e7c1cd4c5589ca10f41bf4c458a6e31c25d6c275095e2eb42b08a949813130c265880897ef0a040fd81af17a52eb60b981b318a92eae1c683291805078620b8b8c82ff1334633817f03c1294e191840d14a52e5e1d08bac952b086413d8c448d0b0c5c17642d785fe0b5a1e8c2ff07a1126628e8c088187030c342425b8932096a324c5210c91074607a81d08bfb03c42b74569898e31b2230c44117ed0596230816488bf) (ReplayFast.packedGroup 6 0xdba310c0070c411c9e0038a9c8e37001c54d4633800e18ca383c0071515018e00380628e0303d43d946ef926e203428d828518291b960c2819e8c7f146c31f419f8ce22d44670418d831a30340cf852e8c83116c29182170c811b6606e8c190a560f32195c5310655145e29a85168d9709f447546c789723302085c48f0215035e00b80d6895714d425546bf8a3e335a0c4c51d03111ac60d98bce8d5b09ec46546a78a3e28b234fc2a916f10e4e29083928d3712e467f433b89720cea123c2ad048d186613d86188d2b12e464b404586220112349c41719f10c66262831883c714d40f146198a4631ba274c53509d1144e5828279050a1e2a23bc2c9058a299a1e2c13f008e002414d808686fb127c250837c868b268c544834515010ef630f8c510c890266003809880db027403643418eea132c349420f88ee2f741b241fd88761f2a0f5c1eb03d22b020f3c9d913ae079c4ee41fb9286158442341db8a4609ec0d98bcf0c320b0c593405588fe024a029c3c50a260ef2028ca6d13960d84535404f800e00ec5ea4045971e0412014c51d08162f946464007800e1ac4022869f03f600a2022c04f005207e414a81da805300a402280070dde09e435886d903be1dc2022c045009d00a601480070f09013e003804f0efa00a42a98784809f001c3658029000e1e14014800717d61cb40fe800700a601440278055175e00a462a8c6b0d3d07f6627870683bf06d438d402f8a46307a014c08b005100b60c28670805310ac00386b10efa135c34a8aa50e0e12e40ef802d009e00a401780530a82151426582730d3e083c0d781fd15c626944c2834117ce33bc3654695800e0144027805300aa2eba016c0070e0e0b8c3964007800e10ac2458cef0aa22ef42a0829309861a9c3ab86bf0dca158434a40078a9e1ab42a88777000e131c34d81fb14ea1314380875d055600b40178beb0e4e0b8c54f8ad902e61b1c02282b699630a6c5c94c9187722a8a635c4c7000d05660c2815898c7085c5e34c5d8816147425e8be50c3d3156171840f17ad313e2628006988709cc5de4b9b84362e6a5ebcc1317ae2d1a076c52101d9077e21181de9877088c1e14c39854a2a52610c11d168d2f1e22d8bc694a712f45294c01950232cc4f74a4d949a2a4a5f9c2f316e12dce25f8b7297d710940ef4be788b618b42ce8bd28c2314843084bcf88d609ec6694bcb85c62d1a5cec4c3082a15025c8c679087619da3e1c4b9189d1ece1ea8c6a80db2f1403641ab83562d922c2c3a70785039607285850c060f8a3d8c7b10f661f1c20687c28f67102420787d28f631ed43d9840b0f61016e04d805a905f0aa44174b7985421eb2258c4b1096e25da5b9c1b317352d7659188f119e222423f4c8230fea06143f4405f80be018412b4b319412245216dc52105b52cb63de894c940725dc501888e9653053c1374b2788d6333c54a4b23979e0a1c13f8862962b09d44784b11850609e44314afb84f20a143fd42db896e0b6a56fc52d08b12ab6056892094eb014c027820a948332444bc4a2d843209f41154a098aa6245a502c937123610d449e417d834205f2501c173104d232e10c8523036605cc5e985a104551ef62a9894a8a0f128c2538506811f023c0ae45698ad214fa243c4870912018a194c4e5007e00e41948b9086d71394250836b0a09048619b812107fd106e0d78b9c82b30aa45f541259196056420d87bd12b610ec3ef892d024a110e20b84428f7b047c219841507fd106e32a898082b30564465811f0fc2106c20b8cba88371f3421d87bc82b314c44658433024a153c631885704e6319448a84bd0836252c28e840f0a7e196c612841719f2209c644820d080226240ac892e9197105c4778a03119610ec46b4a039976045c3d4414b8206052a4efcb17140a0edc58e45618c8e15845fb471b89ba1c6a132c4370756124461082650cc626d6249854c91d7086428f8b9a91d32a5431bcb4d19c1145e1d48c008a2b145428885170c6d239e32d8bdb08d51cfe25c851b081a14fa38dc2ad0dd206145f381f28d0f06bc0fd862e8ce3136c5bc43f7864a0fda300c4e1055615322ffc4db05e611742b58b4516f6177462e80ac8b1f04545f940d79886035c61c823c8b1b280c1dc8b148aef116c2bb458b88fa1c6a2c1c2ef06f313941bc457b839e028c0e64577897618f22b3c33318a9158e1ca84568217126c08544e385c60e4c67583ba82470b8c09144ab836a138a0c4c18908162f921f2c39d17950e4e1d482e308120f0a1bac73f154d0dc629984df064218a4333854c81db0c8c20483a909720b8c299845b01d6187c324860b0c122f6c2eb86290bde19141a8834b09b20f0c0c98309014a03ec076433b85c632c460e432d8a66086c5ae8b72862b105c22a4303882e2d3a16dc40f0c8a2f5c29f4213875232e20bbc4cd02ed05e60da885082ef05e40bb41d1885202142668318838b10dc1b8862a82b30c7c31e410b838a0d42076c563090503ae30f8c51183903561ce832c81a30c4417b4099863a12aa049c0930c9e024c26188e70aa223aa049c8e90a9e23aa046c3e708b1022e261864e80b7019c045401f85aa0b2416782d315be2bec58880eb003e016c04c80b3016e02bc4da8b2913be056c033812f141203dc0af858b0b1a15dc5da808d0c021a1c53a833b05b6))) (q (q (ReplayFast.packedGroup 6 0xcc01a40a9815202744e1822713b51bfe07b86fe89e327cc27889fc8e431c843cc4035806e00d450e4031806600c2390c2830fb1066e01e819b00c50b5e23382d6806300c44e240ef81f203dc0778a128b0b00e42c242358342069c11a4719935213b44d346f78dee028405489a68def26640528a5c81371bdc4e4809b13311c3e05080a9013a264a380c4e70419016e078805a8dff03f407889e68dfb29742768a648df727e427689f48df306840d3823a8def028404e89908dc7154c2a887888da70b3452b46bb81ee1aea368c09f0146263a362c0330e011aee07d80ef142903a607880ff13d1032606480e88d5713cc4de42e589e6282a113c21d044e274c0eb82e480cf01a403389c68d330eac5f7864a87eb102c1fa8b6b17c50c7605b8503063a0e922e3c3d5017a171a341c17317a611ec60e467f886e187a339ca7d0692267a327c21904362172320caab1366071c56d45cf883233645b742ad855a0ac44504585815e018a24fc3a70b9e16121cbc3970722018a1c1c4a1093e00e401f83828bb7148429288868b2b09ec2ca45bf805e16fc5a345b38b6613cc2778a448b6728e42768a3c8b3b13bc57641fb90ee20340fd88d48b2b08645938a9508fa170c2e0852f17b616bc1258c208b17226c10b88628a8f16c411744c9954e2be411389fe890f108c5ad446f903e153c2a8881d0116206a12ec21904ea0972236cc470c15015e02b825683b708640ed441189ba31fa1e0c2e316fe30721ccc219178d039607a80e486cf0e14227405b81362f1402d435d856230ba1a0c4d90a99088622d822904423264238429989861412119c399170501d603a808683a30f9c2128c0a839714d46794023804608cc1a0854f05321c143ae81d103950d062a9854f0ef5072e395869d050a072a14cc4bd0b66175430b84870a9e1d82119c023053208ca186c1a304ad0a66656854f0d050a361d184588467153c3a741cb8a3a102c3b88bff17c5008e14c83670046193c26584c30682154434e40239886022c146835d0982008c010802503961c8c3aa8423084e08cc30e85a3039e06cc14986e2846700940138b4708da1af423e852f04660f320e5c021004a080c0e5859f0c2e0c34208435d954a008401286fd1886080c0e5859f0df2185c186428d81162a9414686fd0406310c5528021004a009c0e5859f0c2e0d7437c428d8042009401384c10782102461385d50bb617bc2d187710a4a2ef413981cb039e080c0d986e3051a1af21e0cbbd0042009413983c108de307430e85a30396080c3a386550dc50f0613984c1004200940d981cf0b3e167430b8b59183a16ec3684053855219aa011c3e70046014c045872280a71544395402387be2a9401280270046132429084bb08e2186c2ec85f30782014c1d383a9080e1bdc3998ccb169e1ce4390870e8993022c237c755082315443b04367882211bc3ba83670d321d6c1f38725004a009c29084bb08e22da4264436785321cf41f483eb0ce612bc38c82f905e6151c355858b0e36081c2868cdd070a112c37f8783064210ec155836715d207a40cf458b8746082428645478ce60fac257871907ce1c9439e83a707be11f43728782895f131c3b1800717bd11be14c83e70e4a009c25784c90be22f6c23744af8e4a14843ad446f86ba1d6a208c2990d761e0c2378725095e1a642c5873d0eb612ec369875b08221d2c1d587830a66008401385950cce198c2eb85470c8211f4362838f0dfe0c8c37d8350895f1aec3c182990cfe162a186c4af061919fe208874b0f0613642638bdf08fa1aac155873d086e153433385470da511be39e87830cfe199c5ed846f0b1715443ba435d8a420d72237c025004e13943ad8521183a11bc2c586fe8cff1b4c2cac78309b219cc15485510a9a19fc3ba8433086e11841ca8a970e961654003852f193a143235dc2990e321cf436986bb0f051c860108027064212cc1c3834c8df7101c60546e589b20bcc21d85fa8a8f2e7c2a346bb8bea1aaa348c39517b117d615986e48b6700840138323081a0d422a3c5bd0d551326013802307be0f041d3873c861b0094013847f08d90a663b78767061a1d142108298861b0c34203876f0ece0a662a2876f0ece132414c86ba899313242918752899309cc3b78767004a008c264822f04320a4c04944c98b622f6c3a9876f0ece009c5a3829b0d210c363b78767004a009c011877d01261ddc35d82190f0a1bec3a9852309921c84217830d0d2209cc6688b4689931ddc35d87530a461dbc3b387850df610c4264877d012608640128023075232f42fa85b3045e09cc2a347858eee1aec010802706461e141a885d50c2e1d4c01280270a4611c23c2c4b90ea51df63bb876f0ece1df421781bb0526008401380230f0a1bec0428431132a26dc63d817e8f0b1dbc3b3877d085e1c84010802506761d4a3bec76f0ece0a4c01386910eee1aec3be87210752149465e85f117b62d1c3a9477d8ede1d9c0108027174e0c3425686fb0ea60c8c1a88c4d168d1dde3b78767065e1bec010802519ea1d4c19d87208ee30ea465e476f8a9e1dba3aec3e707c9121e01280270a3611c2071c24301c5001e00384868243001c0904177800e05da2cac0070b29104e00384128237001c08d4757800e323a1cdc00707351cb60038b96803b001c00e436f800e) (ReplayFast.packedGroup 6 0x10cc215842508523094103818d067a153c3db433d857a153c143cc5d05820a1416787e9149d092645589470d0e20320d6c883067a0a1c40c41a5897a147413c81b51735048e20b842b035a048c4b58417085615444b74123885610940d68123129210a448981a513021bfc1244123885606b40d28407085210944d38417158e154415b88f1129a245c3a98859036a0c8c25984d707a624c41c3812287a7216410084d7096611042308457187e0e144c1862d0c99048e0918978834b06b420b842b0f2e06b42158425085206944898949130222fc154824990aa13843e6895a834b101c2158429084a269c0d68417158e15444a6891712be324c461862f08ae0f4c498846104920694292889087a715a43254249870a21641008323075211840d28c3f1122085c32686050b6a164c30f824907a6261a326c4b30ba60d2c17189788c5f10cc220861f126215a630585d7134906b620b81ad0aa6153c4b643978866110432688f4835b109421484070aa606b42a788ef1296245413c851d097a317429f84330cb6115c2eb8385072e320a0d6c553082e10ac56389a7084a10a4203854f122a12f4191894b0a3a0ea446081ad111e0a0c12682170ad214fc62e865b0cb210cc2eb85ef0da60eec1cbc2e312ed06b64608857054e12f419181150b1e2fd40d68c890c5e25f21c8c0c5047106961c8828b0e4a08e411b852f01b206941cb49a788561dba4d2c3870d8f1b1c4bc49a385c61f6a4cfc4d916ad266e13c8ca080ef01dc20247bb81ee1eea4ccc4390f7d265625f84bd100525ee26984d912f51f8625184a70a091dbe3b785510fc1264e0b6823c85b709f416d49918f9e10dc3e947cb8f961f8a4c7c943101a15dc423433d897a14c4095896912ca220c40c884f119605cc5eb863f09ba06bc54c833d17091fbe28f8cf68f4f0a943d347e18fbe153c3f047cb8f7e1f3c3c987a30bea1f723b7c7e30aa61f82387c54f0f95081e10387c88d8b1fbc598436b86d60dea0f7c5230edd074e16a81ee82d3074c0b442138a42084a054c0a90e1d0886291822085ff0bfc3624699886a1a622e3c2ff0b8d0f0629083c0863702dc18d836e84ff09fc5b9482f87ce04223fcc43b086e1c4a3f7c54f105d054e0a98c588eab1fac3fc87ee83af075c2d546bb80de1d52279cb5f17f513be2798b1b09de2b4a198cb2904d1090e2a7893a81eb03d41988a2704862ae2120c4a317d103d61988241047e286a074c0e901e90c16185830514fd163654680e5142d03d635d858d01ea27923d9c2a50f652616302864a80af016402b43cf879e190a499c47d155a25a2475c1730976073a444c217049a1df2188c5f511110bee18882fa9197213c4b481851169226e2a888148c0f0eac30348958592298a438c84f054e22d217dcba505f520be2a8891286b30e742628358903f18fc486481d8556213240dc4e105562d5a24bc55111b9078e24b851103c5048e22d81228f9b10dc5ab47cb8aa225220aec8590aa22152064c15d0192056a3cbc79712dd1ece155882e8f4b0aa444a47a18c2225e23cec53704321494619479996ea16ea3cbc55112d51e2e1d383988f0b33542dd477d830a0a9c5d086708ef70c945bb864a8eef147c529475d85e6083a391c24705a2077a303c3250c0d189610d864285630ac43918624894b022420d41bd85a22d220b5c1bd02d5128625084a50a090dae1b58ce68b1b03a435d89ec876b1d7413c82830f2d05a60b4817c8767277c2c683b3076a280223ac475150501c605a80708eeb147428d851f10e11dc648c877110891c6625f87188ee324d445485f512891dbe22d8537043232645a34767942e2a141ea8a8c8ec7154449943998a6e0e623b0c5510f99188606f86208ebb1eac13a879c8e4b0954392475b8912094c2974755856e055203ac0b500e91d4e42c8bb911e10ab641f82ad11911d3e180830516651d2e00f8a7a841300e401f837a840f153c3e34063840e0824031474795762b3c1698a628e8b1284252850a8e7b13043434739854222d2399c63f096e12ac32d472584a6018a391cb4d06b91c6625b846e8dff23b415788be8df724a449285e31009193e4e281e9141d05de14a81768b1714d466342338c9e162a0fec4e5046503de21c81fc81af0a2c06b40e981ee03a2109c4b904251b4e1da8cea841f136c10745698a3e15a2343c2a70d0d00ce01b80328ce7265c0e38a0c8b3b0c045dd41d995ee167459f409d813a029c4ec40f383b203ca1a2c67306890d1e4d5834706922bfa339c6fb0ce503f607e80f114491b460558ca28bfb1b4c2fe409b8da2026a37ec323005117f62fe8a568df70d1c1a1899a89e713b42798ad68def13b4550432b8a3a0caa368c0a70da11aae04181428d3f0b3c56a45fd859e0b2c52a42e58e3213bc35541eb8df613bc17241e7838e17f20b3cab302ce2a8a080c1eb03ce040456e41ef85920b4c564419983321bf2038c071010d00ce0198a30820307bc55940c5818a04020d4c1a90b0907ae0f581e681df1bfc077431186220be2278c1b3188904ae22d845d12e5001634f87a1054a1e92001c005000604aa198ca2315f2091455a41d981ee03f427840f381ee03f44fd40ab827e07640a040a38156028a077c0ef13ca03cc4f540ab814e1bda051c6f70156028c4cf422786fe0dec19882f6806b)) (q (ReplayFast.packedGroup 6 0x24241f3859484db0aa41558830846710ac2a88ccb1189089e1498b9283a724040e9855111f9074e0d6808b11fd06b62a78900834b045c22140af988202ba0bec1d302fa0b141638a5482fb074c53482d114b105e626a862c82bb05742a7855310ad02be3d981788123154c0228417015e02442148531027a153c4b68915097a0c8c42b897d0d0e31b4413413d8a9e2302057c4170852011409184070aa60f9c1ef80af0a9e23bc4a580d192ba0a844cd40af9182229c456889d116210dc32488b6812314e43b7407989ca089a022c01f088e0fac1f483e7089a0f7c20380450852105c0d28b6100c6024408a807909ca0cd41138585035206842508bdf06f2128c17b858f0032037c09e82730e321dd429f86590bde196c13385310a9e034406b8323070e0ea405783ba81af20fc434890d17ee200a057c2e3064611bc42888bb0d0e25ca03cc11516c20fac1f483e707be14c438c807902ae041406280170022035c0be8ca30eea06b203cc719022a2d84298807900de02bc2c2858f012a06843ba801101be06b609e82730a7e196c32c81ad0a9e03443178c5d07a506b62f787750e3214c42a7812b140a33b41dd80d10c5e0b8c191846f124e18f442840d1835a241a048c23309ca089c05781a90122128400a80d106f108ce29883f50b6903de1798698808b007c22383eb07d20f9c2268429082e069403182b70a4e128407b84e505ba0de41bf833505ee01140578585002a06840488c9d091a04c409a82370fd611dc1ba84c91616219207bc2b707d603dc15b80050e9600ae0158c7c834b007c226818d8a4e1432015c02b0f7503de06485b7015e1744082402b98fa03dc21b87b8803f10ac00f802b0fc610ac20b801f005625bc2148425158e048c203818d0d2224c40d2864b12bd06964bf894d0752230c48b860b0c12175c2f781a511e20454145821312f10696304821b182214844bc418d884a10ac00f802b129a2244292841712de0ea42148917158e048c2038691126206342ea86090c3e10cc22b83850d8d063644888c3185625fa015c01f084a10ac01587c7003e1094215802b1152105c091840712761a4448c8053186a24d2015c01f085606343d1842b003e0634154812309ce10a4203802b075219ac01181a5072a115c21987b516ae124c26c89710ed603b20d2c99911e6267c494402b8056063600f8123082e10a42158407031a22cc34888a309be10e45b1860b0c1e157c5ed8ba30cd2069445e8341053e09ac5e041a5913e216c0d28233053e09b43f98bcb117108ce3e688ae834b22643238832831b101c2158429082e048c00f818d0d220ea4154866b11e624a426c8ba916ad063600f8123082e10a42158905158e1a4448f8321031a31b440b884d0e7a259a0c6c2a912ce237c15b884d031a061452782cf0e4500ae00f841708561f4a00fc123084a101c00f8691057e06942a7802b11aa246c13c88930a2a211c39989428057153c15f802b188205e641a82a1107500ae2148123003e00ac15f82b70a9e0694348840702f2115c1c283a3074210b4119827316221c941c842338466232447a883f121a14543994233897a305c32d85d719060b8c4728851124e14542554179882e10ac5638429080e10cc2248233052a0d3c09584c7064612f430f833d0c1611f428284a7099e195c314817911c908ce1198b110655069621482bf082e109420381a484930a943d2402b857e105c2158ac7084a10a420381a50a9e265401588fb108e0c8c124402b8852101c21584250246007c15f82b7082e06942a789950d222b1c28e802b050e115c1c283a3074210b439280c5047218bc09a8460850f101c2198287055a0b0462e4287850e0d3e46488a113362402015c51d132a1a443f5829d0a7e196c32985d70c0a0e5c22b8385074610b4015862f0646326c1a7810d196d0e5e2198c5d072d06962a7887103490afe00f811517ea0afa287c8b51242213c4b4877d12a10afe15f8123003e1a4420b842b158e10a42a78569120e20644908321116a213c3438968857f007c08a8bf50a9e048c00f8691082e10ac56384250852101c15f850f070a14744ca811508c218be4ca8803121a23d441f8285064a15dc3304461864611843178285182e196c2eb8c8305c62144493812b0c7918be40384351025143e4ca81150d22115c2198461100623d4142818888c3187c62e860b0c1209cc14285d70bde084c23742bf8d22203447d891b050a0c8c4a1873f131e196a00fc417003e0afa0d2c907127a22d447081a5109d0afe2a787d4850f2bec62e401f803e048c20b82870a9e0afc22b8395000a31f43a54287884a10a42038449050e153c21987c90f6e131c191861f18ba0cf4305827308fa1414253865704f2239219ec61f077a182c4b9885119b622ea143c429084a06342a78433057e1f2414387b6803f143c091833d003d0fd62a787c918fa11841fa401f8a9e115c1ca82bd082e109421487c90f6e31f462e801f058229ea2dac54f080e241c49e881912ca0a1462a8c171106196c60d828b17b604c44c98c1c867b0cf4287c417057a06342a7850e8ad312fc25e87fc8a1f21c44658ab7149e0b3c16a8ab915620a3c1458ca517e10fd628e83a9025622844868803050a0fd4287810d183621a2230cc5d050a1e421e9c6ef12850e1e1248846867b) (ReplayFast.packedGroup 6 0x28ac59283d70cf107160cf810d0cf200f400683ab038a19ac2698677072a19f20cfc10d007a00346458117022a0a7c0cf86e10dbe0eac0e2866b09a61b741ca86e6833f322c08b810d033e10ac14f803d001a0a6c104826507560714335821b09a6082c1ca813d0dad067e645829f042a0ab42e2855f007a00fc01c819f0daa0a6c1fb820a833f0ab401e819f09220822156c25100190856645829f042a0a5e01e825f04c21ae434782970537153c3a64215807a00341288209086e18341678a908417153c38e42098a9e1d0201ec0490016003c026803d0e6208242158cef09161b3c06f82eb0eca29dc351817301161a8c023804b0f0208541018a9f192227c2104c00d04120e741054209801a08242248789007a1cc40248047001e012c02682e70e16103c3a1837308821c2c01f871f0ee61d9417982e3166508263c4800d0092011c025804d0dc61e043a182090ea207fc1b94251808e01346658541154a089e1c183a4807b10945ad800d089600343a1803d0ea205ec3c4820904171b8c3c0420987560e141ca839d0e3e1c2c3b98435064a103417984db08da0fca0bdc425001e0134279403d809a01240258047195a0dca006c03d04121b8c023804b085633bc24582150aa21d94006804b02f6154436786a3040605cc13686f705b90826104877904da2ef467786e705361b0c34b87590ac21aa2104c54f0f01067e3a485530e9902a61558674807b00f4054871f04120124023804b009a0bda054c54f007a02a4023803f0072012c128822701161c743b6837d09ca339c28584a904160ab461186ea807b02a40cf803d01161aba01ec227007a09440c2808b0ed9094604586d6807b00fc01e803904a1089e17a82fd0556089c16842fd8d660a9c36d42f58d5e0aac3c442dd8de61b3c35186b10ec90b4635981ed854a1a920cfc0a90a620124023804b009a2f0c5e8845d09b6153c1b9801b0e162e2c25e8117022a1d44379840d0ef606d435940a9833e153c0cf80a90d6607b40da81af0de6309435141ed80361c2c25e83210e861dcc26d845d0a6215ac5bd802d0db5067e054829f01161db43c484db00361c0c3a0832105e610ec0cf8ce10cce17841b4801b0e061e24299876d08ba1abc0f6862909721d7a156c1f9008e012c357820b036a131c282847d055902a614f82f501521c7c38b83410cca198c2f78b8105ba1c7400d86f50e221da438982d1082e1c3422c83df187a1c5216ecc6919960b7438640a98412022c220868105ea00e401f836b08fa339c19983290a9e02a4046c42501190bde220837285eb00fc01c843306f610cc38f8711172210dc0ff871285e31c0c3a6861f0e510b7621884210dea187c38942d1882e0232128c9d5157a0d8455f424f822a11120ffc039007633a205ac0b5010d077e1d3818509ba117410d85370dd2091c0ef85c30b82093c12881ff173e190c2de8b870a420bc4242423b847608da166c89105832c4458a42bf9622224211ac54f1621075e2b384e50c6a291a0d6c12308a1068625e86fc806f12841bc4027806e009c17e8bba82ff03fc1858bba823305fc14781191682021421481a1180a037c63d8357073a30a20d0c429051e06ec3138b410342021460280db07360d5c1e3845882ff0a3c04281bb02fd046608c8bf483131a14601845880bf103c60b4045808a06b43cf4045835a075c205801b10d21b3c43e84bd008a2fb44378435031209cc58882cb059a0b3c08a8a6f14c2050402b805f185906b60eb82350816006c15f81ad0e162434141863f008a2fb4329898511e90afe205851d097a0a0c62e8c170cb619642eb82bf0eca255c67b8927008a2fb215fc5ef08660c8c1d484e2846b006c3db81d7081608d41418c170cb619645ed85ef0fb630741118392846b075c141840b18ba305c32c85ef0a3a14c43ed87d108b60b8c1e7849883af1474298801b198633b44838883097a0a0c29f865b0cb22f6c2f78969182225941718c3b1839066e2a788f882bf153c3da4133897a1dd429f40f5929a0d044a240e385aa321a054c70b0e621d441de8764803710a467e85270035014605981d680370e742508429098a0d5422c83e70036003c64a401b99ba0e74214845907d60fa403184a106b213141aa83e701661c6c0d082eb003600641b7819b08aa0e3c17a82df0a0a133c2538aa509ce041407a841300a2163c35d8133046d0146037843301be03bc071829f056e08d415f8273158e0b745cc82c105a2085c37d80510152057c2c886310aaa1dc42a685250cca190c28b8c35129d0b7638c854f05ba093410b850f05ee201c49385e312550bde0c48325070d0b764378883031221da168c24d058321ec448882b062221b2071c15501c6045409980af0eaa289a11ac433056e0afc139823505821fcc45c883317ee11ec5a342c18e32153c45588a5031222d211ac85b0a9e2172071c155022a04cc057875515f2132455c80e313fd03d60d08445057a2ff460380af025a04cc11a875501ea13243ca42bf97fa11142c7811501be0502156c4dd030a11e2140c01f08a500be1408bf70b4200ba11dc13904750a86062813e850f080c10087e4846708cc136c293177908ce1198cef04da1544045886684db09b40e98551050e2d5415085c1152a022c3ff42a18856332c47b878b12110a1e2178c690ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x200a001c0410812010c29183230f860e1401084e7075218441ef83bd0866000a020c021009a139c59640218086148c0108185097201944a6840d0082061420682830a7e194c5ac880d0f92211c3238c6d11a90196010804d84da2d540fd402180422454021804d122e0fb4022404d922a130c6588b951006076c464404191ce304a010c0430c8a186c2f98393019a1a6c30a8605193601a417184090752148c0c586170cb20ef430883230f860e1418383df0866029401084b908b614d402081131826113c3c3804d0bce162403241138c8a186c2f98393019a1a6c30a8605193601a420483a90a46062c30883230f860c1c052802118ea15c42b685650b0e1dfc3508cb10f0e0b6c08940418086191430d85f30726033434d86150c0a326c03482e308120ea41de86110646148c3e18307014a008425c845b0a6a0104026858902c231d42b885750bd60e2c1b1835f022618b422f81b70ab1058629a845b07520c8c17184b90d360ef4021852308121f0c32286150c36184418385f30c0a326c0348393019a0104026866d0c2e1964609855480cb181464d83230a6a0582026c0a5004217a42b9838b00fe0d8c1af862d08be06c4000404388b614d443488770646102425c85db0752010c219804d0d36191430887c3014a185430d83df060e0e1430285f319360e4c0c58069017e16042bc857d0b0e17a42b9807f00ca0e2c0b0c363022606cc316406589ce000a026c869008610cc43b83a90bb612e420482e306461b24366845b0a6a05842f8860b07260eec0c58c9b019602fc1ef830b021a16042bc857d0afe166430181c50696175430b8c1d032607b427383e307a20f3c16c81630aae05d403281210006070402641ed90d221dc20482e30bb60ea40b085f107760f7c0218433111e07b42b1886e83db21dc0b0860b193617c41c985db031616042bf860305c60ea420483bb0616192c1f141c5870a21dc43482e30bb60ea420481610be20eec1ef8bbf0085058623e887709721024171832317b6175c60e834b184e064c0528309038a01ac085859702c1071643b82e30972175c613832308120d2c052838517b6307402185db0d921b3422d81cb09d2133c1b1888f0716179c14c85e511222ed40c585ed0bde181432c8c8d0a7e072463a418b87521024171839301f60eea021c4b910ee102417183230d921b3430f83bd0c9203ac305860903260c2c2eb85ef0696309c1c980a501f6156c021818b0b92058427485e70b16120a0b0c161021605d20d6c1b304320b8c5e586830b7e18541618cc883570ea40d982190c32098c2e185c517b6157c5a383b907f1067e223801e825320ec0cf8839011604a20cfc54f107504a62a88836803b04a400e419b846624520c2c8fb033608cc47d417b927a090c0bd808b127105ee2a8893c82ef2e7c2d484e509b206bc1598185082216f40fb81f305de11f404481f906fa1422023c0470231000e00181ac8247000c14041198006046200fc003003d048600181228123000c048411b80060c6a08bc00318590376001872480c7000c03140a9800612ba04cc0030131012e00181aa800f000c003404980060482023c00302ed00fe001811a807b000c1cd403b80061cb200ec003003900e6001836e801f000c393400d80061c6a005c0030c6500265b28003800600f4006854f0e8210ac004825080070034023803d001610ec0078003007200ec01f854f087e055414f8ce10cc62e0400481c5073a0bc2004c00d08922a940044047800600e401d8157007d002e01e800d0096002c2a7871d08560942005c03d001a0e54005842b033d002e006838d072a012c00780030092002c054804701be0f140a040a9801a0e540e2404b807a0034224804b072a0e340cf8009801e000c006804900160024677848b01be013605a813e80970034224844b0096000c01e8039007611142a781550e3a0a7c677848b01520852025c003082e32ec33b8039007632ba007c00d03da0e741ca817b084a00f41c280490096153c00783e70e3a1c0c3b680dd0e820c84179843b022e083a007c00f009a0f9c1e541ed82f607160cf803c82f70f9c0bd411788fa095c29740038006101c08b82ad0389011e0068047009a0cbc1138548838b07141058740838b071408a81ec838b045c0e281ff03db082c34041c5807a043400681c50ff2097a08bc10d007a10cc01f8441022e04540f6820904bf097c152854f0e9a098438e425f8a9e1baa0f6c03f022a045c22084330006101c086803d19de122c14b825f055607b212fc25f0e261b8435c88e90d1d097e248825f0dba09863038ce084bf097c1308688852f1cd436f87110d6e1a3439b832509be086413a845b097613c210ac6dd0d6a1a2c2ca87148417153c01e41c5872a067e2a8854f0ef102a6024804700160a4c677848b0422109c310403f807e00f2001c03d0152000c21f803f8aa2153c33e808b0d01000e054800d0892043401e80030cf6110408a87130dc21cd41528637052d000e01e8049008e012c026803f0006153c1368680807f0034054844b0892043401e8441029e045401f8663170218ac1fb8710807f00f401f803b033e1b7436f8767059233820cfc03d007e00ec152854f165628ac592855107aa1cec0458740815300f40cf80a9033e071433d811f082e0aec01f803b165e) (ReplayFast.packedGroup 6 0x26440b08091089a111c20383e907d60f9c1ef801b082e2ea40548163129e25540e9893510220ea422d852105c618441e084b9077611f40b985f10fc221ec2eb858f184e042c46c88af03920cb20b1c40707be10dc61a817b120a258c40b8611078211f40b681730a1a128444081fd007208ea0b0c091089a101c1f583e707be006c4a6891712be105c1d3896f0fc610d449880a912f20304414852105c618441dd847d0bda1f845ac858f118616ec478414592ce25c4324890e823b11640cf845682270b1c44a41118c7213d2087c44d024103e62a88c090a8103ae6248c030a19035e3278a1081a714dc31240cf8e1e2cb2066c5350ef503064bc804312dd02965928b2b1456281c59083b70b8d02163d687db0f221ac43cf406f86da01ba040c12108a501f603e817b081e259a03ec409081a2512035c42516b5007600e840080cb1504265846e801b0034090800e8087000c00d8000804b0b0415f400380060094000804300ca04644774065823201762a988f080872d54001c00108522a94021806500060ea429a820d19120174205898110b229042d3405d954a05cc2ed8aa30302317c0c18c4b002e2b3402e8af501be27dc112821f00d629044c0406b82e6116c2c9862280cb00943fd8827000208442a9882880870094431800104220082014c535064a05e2012c02500060004014804300ca080c035406580060094014806511222a9400040658002000c012802900ca01ae552882880cb00040018025008601365d682c50d59010e0148aa5130100a612c85db096e102c591853f0cb6099c2a9888f104e280c10c81b30d7e09fc16181cc804b000400185db005212dc20582790a7e194c5ac86050cb217bc04284cd08522eac02180cb027e04340128c67043221ba021c40b07520efc1e183df05be114c1ad8433063e2d0a014cb5511220964166800308b62d541d4885917921e72012cca90051008644785531121000e020800311aa07ec43b8001096e1ef40428847036a0a8c36584070631000e000826d00362cb2000c025030a000446a80210006010c455821704da253420684b90646148c141824d0e7e196c32c85d70b5e08ac08e816d06a22cb403e81bb098e2f82012c0810086009420483a9004201945aa897f009a01aa040c3a9004a1024021852305c6000c010806501020f0c14781bb16aa12e4191845b0a6a11fc11080a517b6195c60e84c70446260428b86590e7d0296291845b0cb617340998217118502062f6860500d7326c0868bf480cb00845aa80250002070400180430dda1bc403288f080d31024109404d85c6148c30586090abe2f6c2f7865d183a0f0c1148132804b00840018043009a0094233846316aa245c0268523050614fc32c85af10c22282026c40b00d1009600088c90042010c29180250bde19640358b55009a245a035c4b70522245a012c52316aa245c25b802508e2185c32c804d850614fa012cb55122e12dc1d485230786116c11482230a7e145c32c40018042000c021852307da0004232804d0ca6009447d8b55122e330c13e853e804b013432985ed0ba6000c0008467008605c42328025043200840e085230646020402083a90812309c1c9818b07760d2c0528229061603042ad8bb518ea01fc03583e081832d543c3404d80060004233804302de1194012802103821814026832301821cbc0678041081a09f404087770cde196c0878111075a0332067c0c10e5e010c0018021000201345ac846702de119401282190382148c22d85350b260eb41d783f107de0104191821904fa0204131865b037203362eb855906960d442b880a500fd030602182190a46034a026c52308b623ec10c80ce800303340da883f009a181406681b70372126c24780430432148c069872f0e560104206827d0102196c32c8bdb0b5e11c4117822b05c203e400080c1017e0fe2000c00118ed034e22d80cf8a6a0ea42c940cd8086033c1d4818501a6194c06640d3819e0ea40c284b906461cac39783af075a010c10c80030a46116c29a8b590c5a0104206827d0d9614fc1318659022216bc353822f032e03e406985790b36155c0b28473047e07c40c340cf80860864291845b0a6a164c026c02100861854329804d183a03360208081881a09f4099404d91f60134034cb55122d013610c827d0c450106026894c8043000c021852308b614d401081fb0752010438487051006232425d8173043209ec0d980cd01022f4c2bd819500d2033c28c822e81030ea40404069836609ec0b984bb075215942b88069039e02061cc859e80d301a404040cd89022442034c27b00d20c9c0d54041804207ec1d48043064612e41718409008205cc62a8bcb01d60f0430d843307be17641a5836703de23c2020c02103f6102417184b90646000c02185230d3a1a840668b5d008220a2066c0030116209c23f882280430084066826d122d0336401804311f6102c609865b04ce035a010c04300422034136894d081a304c32d826717ee211a010c0030086008434e86a100ca09b4414406588120b8c25c83230a460a0c020c53f0342196c32c8bdb0bae17bc60e83511906062c0b88069061202945e64021808631540b98bcb0d2a0cec30d861d021a01f42f985a307262fdc0658859052610ac0a240038006010c010804116aa2822020c83f0b4e)) (q (ReplayFast.packedGroup 6 0xf3408e839507420be4280801b09f60bb4004828f028e01440198ccb00121c841678a4c80672aa458f8b1d14522c5c58c83b305ad00c600a811d003e008c27d8501003602ac03a813e80470474091801f002a008c058803102a23162018c009079a006c0188033151a285c05e865101d62a02019c0090096002400d803305aa28ea019c0bf18e600cc51b8af51672029c5db80c307aa2cf2019c30b05aa288457180e5176e0f54573403193de0b544fb40238a0e00540118031023a0e8c1d0801f02460054004814b0206054c383810104e202bc50389dd14f228fc59580fb00d900c600f83cd001200d400f8009006206540c9819102cd00c6004801f0246047400d803101d6052400f809d01d200cc3a7804b01c62ec2025c2d515dd00c60748a8d006229844e8830b013e07945d88767176e300200ac107023a0e8c1d083950132037400f8123002a023c2228107023a0e8c1d080dd002a037c05d8011022e00ec0d1801b01d6031c04c801f0e0e008c09181490a0e03140c78395001202540aa82b704de04dc04d803501920c143b3858c806b2a4c16a8af4802b006c08e83a30742007c083803b0e0e008c09181491996026408b80dd072a0ec400a400980de0234004807d00de0f9c20383a30742045c1e6400980fa01bc01183e7004e101c665801b08b2114c1d183a1072a052406e83cd020e012c0048707002b0f241748015018a00d40c78107061a139c04a80a1026e04bc04d806700fe036c06b8aeb13c228cc4dd805b1585036e4df8af113c628d4562805b83d2016a06bc0ff176501fe5478a8705fe2862033c09b0192036c033899705fe2682033c09b01b6035c033807e81af284417f8a5e80ff026c03f81c70ce60bfc525407f8602081403f80d70ae20bfc2e584750905036e4ce8a4914b6273c5288067038e07a410240c9806a03240bf89b9145e2abc57281e7148503261808bbb01e203fc16a8a1e8143063c0ee83530136050c050811f049d02863aa80af056e2c4c5398b09161a03fc2ce407d80de0f9c2038b89079a122403e80db007501f6046806e80e3140c046406f804e101c665806f129a101c665802700de01c45f687c680e3101c665802700de251403889350036061448c832105e610ec03e847d18920c4c056820f16f60d0c3328afd058a03d203ec4071996009c03789350876006c0c283210a6601f4038894508ba143429783eb07d2018c422880b0c02130431e866680fb01c42038ccb004e01bc49a8945003606141c2839512320c8417984db129a10ec3ae836508fa177c2f0852f0bf22dec33383df0ce203d41ee8245115101c62038ccb004e01bc4a2893500360614038817b186a14d4191807d070a0e8c1d0839501ba24644548875086a0bcc26d83650bbe318c4a0407d804e101c665806f129a009c0378407199622a4038817b128a24d421b82a901ea199c33285b90ee221140ac817710ea202c03bc255015101c60378027080e332c4a6843d0ee101be013801b030a10340bd8cad0a9e1f22013c0e10a4e009c07083b100fa14342258507080e2fb41f5806f0a0e14340508077080e04fc295817d00e2037c008840480e3163c15b406f88960fac00d806f186e01c405a815700220412037c4c700de31c4064407d880e009c0708bed07d20fac00d806300fa112c28084fb00ea0534050c40701920adc08a82a102ad01f62038455080e009c5f6807c804f028407080e7004e0632073c0a101c214ac2fe40a181c20fa41f583b1080e332c00d806301421ec43ab80e7025a328c19c840281cf101c1d887b1171a144c15d8685015e2c1c4d8834901cd0286070802707d60fa403183b1080e332c00d87b1012e159c077811f053a0aec05782f90f96103c05087ae81df009c20185270941025e04b8bf91975023e0838117018e023a070c407023a0e54229807d023a101c00d839519960384073c15f0f6d03862038ccb081e1f2a03ec4071996006c21f807c819b0af40be40a1939a153c29e82d31222228441f8247197e232203ec07d03a6033405088f2819b153c66140a1922e227c41e85f5121d01f61d88409081e01f44a7896f109a247c2fa88b2804f01e41f483eb07ce006c1d183950076112c01380cd00560282066c3eb000e337c03c83fc8143006c1f383eb07d201e41ca803b0896009c66587b115220b545794027831e332c031811b0a0213ec03a82f90d0a033401580a1027e039c3d88a9101fa009a050c18f025e31e407787b1004f2a4459b89c11676028401340cd87fe04bc37c811f0539023e66f840280f3022c01bc09107ce0f7c00d810b082e00dc4b7894d122e19244bc403780360f7c1f383eb07d2101c223844d0122042c20b816102ca0f7c61a807902f6061433786090abe17e433483db07b20384177894501ea03dc14f8919011e001c01b4079986a0f7c0b88063028a242c4828801107a116c25d84e1035e0aac30080cd0cce23cc2d484a500f105161ef8c35028a05bc01b82ef16e217dc2fc88531702199430f881d0a9905161ef868505f205140b1864905c62cd448f416382c6258a0b8c50d08fa05bc0a286e511e62494324891e82df11f403c8145035213642fd87450b0505964a781d3126a19244aa416381ee24920b0c10b01220f9c1ef801b0f6a1f1c3e986490fb1042e0488161082e) (ReplayFast.packedGroup 6 0x2562079c00112bd03c600088f081df00044bf40ed8002256a075c001117d03a6000897481cf000449640e580022152071c00112610386000891681bf00044c040db800220a206cc00111d9035e000891e819300044b740c7800225aa061c001112102fe000887a817b000447940bb8002244a05cc001107902de00087b48163000448240af8002227a055c001118d029e000881081470004402409f80021e3a04dc001104102660008824811700043ec40858002252203fc001126901b600088d280cb000448c405b8002017402d406180021f7a02cc0010fea153c3f9405580021f8a016c00110b2230c016897e80a3116c2918cfa809b044c3a54041849200ee39c88e080530f7c07b4003868a0b4c05c40018002108c1f3845900c2000c191800108462db42568535008200a4032855104da23940d98973025600ec2688798805301041c2802900c2000c191800116da132c256842307ce14d422d8523009a0f2416f826d00aa024c23484d10c2a186c30b862d0bb218ec2a8834d09ea070c3fd404d8052148c22d8041000231a45b684cb0006108c55283e7079a032c256842704e6018410c8487009a01445ed806d049608b42d6853503aa164c02c83ab08821d843e8406d8a5e315c1e440518b6208b412685510fe9013610c852302e602642a340418052000421183e716da132c63480610082209c4bb826d11de25741e483ab013501060148001084631a4020806504da238c2438953054a23a449184410fad0106014800108460f9c5b684cb18d2018429a845b0a46010402683c905be2d1c136861511ae225c1d58c5a809b09b43fb4041805200045b684cb07ce31a40308535054a08642ca880f075610dc5e385c10cca26d412e40298002108c0018b6d099612b42138aa507ce0f346348cef00c209b42438459086600a442f8885111e1fb415281b308b60dc43cd844110d500a61c28551110e1fc4431845b040606cc020847d005221bc220879e80531354014811080831fc4101888717120754445805908fe11040424003800231a45528cef0006219c2a888688007000c0008b6d09962a94634826d0466066c40188c9050e0132001c001154a31a44868551121100060308aa5000633bc0008aa50465000e67780610a72000c203806f08121504136804109961d8c1d580a70aa221cc49f88090732170461c40038856022c03083a919de0fb42a08ccb099601fc04f806d0006176c101826d11ca028c65a8050814708344c4407f8aa233bc030826d0a8a09cc2a084cb199601fc42f88790fda221436086bd036610dc076407f80fe0ea433f860b0c12183c5ed8ba301562f2c1cc80a28157019461c88e2814f1544468408b988601846778539008214d4045842b0aa203e44398c0f114e24fc0b9845b0a46314a030c061014e1f54053806104da1e9c215854504e62a941368b55199632040308551102a21fc4b088dd016202ac1f3817a80c32e74030407f92a6235c0d6880e80c3029c05784150a8a09cc20e823300fe19545aa80b70aa21f143c687d7035a1ea202cc06100b20e9205cc347135e2c0205bc4151902332c2a8879a815f029c20a8545015e2d5420a8c810caa01fc0fd82730fb602dc3fd8863179618742d18bf7025102de0fd8791035a1e7a057caa50f6d029e24a80a704da23844b28cef11062d5440c8561109d029e1368cef014e022c24a842b0a8a09cc5528b55015e05ec1f3889b01630a942a889610b2a21fa057c2a5113615444b0887f015706b45d68902814f022c24a849681472d543fb4031872a0232011c19f0046113400f4023823a01e421280ab0aa2109408784290856105c01180ab01220fa405387e3015e2534676895f122e1e0c3c383df080e00c43a385fd086a04e409d8931014602e4006818f016211f43d040b1833203cc1698bbb07122b2a018c7e30a5a07640cc8435059e24c42778135027204ec01880b90382037414e40af816202bc2fe40b18a5a066416784ef015f0a2c06040ab885602ac04889808157029c087842b085202444a4891300460f7c4ad84370c9225d2053c42b082e029605285510aa625ba052c96d0a9e25aa02ec55100b9028619282f3086a11b4630409f88de010c40c409d8956182a04dc2df03dd02661338bdb08b606cc13d8b4708d62f4c47584eb067e3392028c8bb007622dc2a7808b117100ee2a888ba806f00ec01b824104de33141344037807600dc13787e102d208dc296811c806f00dc01d81150262014415e826902d22b7c11b4051822a00ec3f08098806f08f42a1803b0136014401b845480a3067c0288146813700ec08e4099857a09a201dc03b011f095406c82388077023c3ad803a811f023c04c82bc811f0a24134852b0a4e08dc0478506813311341ce858f022a30940a184a3094e01d2047c0b70b5501fe20c83e7084e0f3409785ce80fb0054297406d92da010c4bb406780ce24b42a8893080cf154c2a7892e80b723bc2a788ec809f209c2a78824809704540a1403393221f8a018c1990b6607ac2b782e48047048422c40018002243200ac529023a0e8c1d08123003e03741ca80150012006c1e68023034e2fc428084fb009e0be417680310066053c0528035822a02ba019c11d0a02007c1e6801b09f60bb41ca83a105f200246528033056a02bc0524033803e))) (q (q (ReplayFast.packedGroup 6 0x2030c4fd0001016e27c800080ab13dc000405189120002027c395000101361d18000808b1434000403782ba00dc010854f0036212c41f8cad0122028c4278bed105a1fbc421403781ee048c0ae8009003602e4656812d075610dc337855f0cd200dc348807917d900de0228036808310ec0204047998605ba021c28b011d000602180cf02c60f9c03780670002058a01cc21b0b99000602180cf009a0144219808d070a00e40278c6d00b6011c258803912ee146c22d895d000214c44be83ab064a0bcc26d80a106ca177412d8b4480a30f9c040404d809a011c00081c1041a00e4298895d19120eac01183e71182302c447805112ed00060b18cad0001013602180390a9e252a022c29f003d010e0b18cad007200042058043008a011c06888ee808f153c01c4045827a00e2021c039027a045401c800117ea153c106803900420ea4205851d0a623224413802313122b545f1828b0ca6316c447404189be0a942a6403981d6037c01c8061022a2fd407680390082031c21b806101ca010c15984e10a9a199c2d481150a66026410681490836008c0448141018a055c22080e7064a15dc0744043856613842a6866704ce0a3c145809902062fdc07440418a6600e412c8061024a10fc63281e101ca02ec147869309c2180404c820d0292039c33381af1316327a01cc039017603b403080df00860364157809b0082040c65680c704ca043402280e7088201ac04281670f9901161578ce309be198c5ab8b4b010a16ec5a982950131010e21b843b018e0694073404184ea0ac4072403981b2037c1578537013601840768b7d018e0eac1328437021a00e43328663169616ec04c8c8502062f1c074403986ba039201bc14d0a9900d660a8c5d126d007e00f8004806700ec0218943008a030200fc2c7058a0b2401a80330aa2153c2a5801f006e067c03c801514e100ce01a82c7058a0b24019800b006f00245378a61002a069c1f483eb0072161405982a102a900ce0b0855302ba0a9c460402b824604bc07982a90146002c05f8bed195a047c0858ce30cca16e40ac80f4804f057c09482ab01e1007e06f82ab01c900160028162801701e400f4005804e002c0048005006200a4048819f00aa105c0b48746800b002403e8079000a0ae453c82d515b9009e01b82730016006c004804100fa0fac03c83e900c60ad4002898d006600ac21e8055016e03f404f8113004e05343c240418a06149c08e4037808e0104023800b00120fac03c83e900c6053c01b4047801600242fe8015006201e41f4850d074603740a88037800a0ae4587400b809a002c0238036809b01f4023c079008e2e34019c3e7003605940198021005500ce02a80b7022e0444019881a808f006c005804700aa02dc0958533009a01f41f383eb00f20fa40b28063013e045c26082ab09c206bc3e68111012e159c013832119c2199c65580fa809b011c095801b016e0154005847d09fe022c07d807102ca191430a86050c2619fc056811103ae009a023c00b04e600ac020c07d006f140c08e402b8036153c3db87d100120f7c1f381650a3a017c1d386590bde268c1dd401d8a4e1162005c00b00620332005c00900fa143466f807908960e540058029033a068c0b582bd009a00ac19b801c806314b400a4029837a29bc16a8acc804f046c2a787c0804300a40138283050a09cc29e85530a9e0b2c29d8041006e0084022887d10ee10941f38031002a222c17d80a510dd00de02380a7006e2fd448a810d12ee01dc0678c0f19361a54171860902da17bc4d6823c80ef109436c40418fe200dc4134029804e09cc0f04027846a074403b8041004e09e429e805b0a9e005401d88cf11b600a40494077808202ac11a827900ee016a020c0910a7a0b3c1658a6e804f02ac13c811902e6153c47280d5082e009c02082e3059e0624540417384f2153c46a411984f2016a055c28504f2153c3fd406f88820202020c8c90a9e02aa01dc0010192029c47082790076220c45a804103a201bc0bd8ca112a1029e000803b1106028e14580368077000406480a31032087401d8119120e12f4141851f001201144a8853f02f6196c1f38031173e24cc03e403b91c200ec0da884e814b0bcc581403b91c20324141803b04ba2e8c32f855312da03244b280090c7d028e052865b04ce028a052c0c90aa602944b640a38146213a052c0c9097e0a0c28f80090a7d028e5fb8964805b03cc01680e28137036410d80ea809310fc024405980b2036c053809b0bea028a000c00101490176000805c8067000401940678002019a027c001009d05c600086c482df00041bb40c180020302010c00100410096000802482bb00040ae4169800226420b3c00112f505960008206819f0004067416380021dba0b0c0011925057e0008bc882a700043b8415180020ed20a7c0010a25053600088408297000461a414980021f9a0a3c001173105160008ac6828700045d4413b80021e1a09cc00112f104d600087828263000444c412f800222ba096c001109904ae00087ce8247000442441218002233208fc0011239046e00087be822f00043c9411380021e8a088c0010fa5043e00088de821700044a741078002259a081c00111190406000894c81ff000446140fd80021eaa07dc0010fb903e6000892881ef000442c40f58002) (ReplayFast.packedGroup 5 0xd2005c07908a90006002800d00360454612800b0002031409f801100fa0474030805500e9004609f801b020a0044293803d016a0112000c00d0016002404f81150002021402680570032005c00e8098803304fc0598028802f11541f3801b006604241988019026e0c5c0014001801a002c037801b013e04546128001186e025409f8011037e01ec417801702390006612800d0016002408a815502ae000403e8015023a049c014400188660a7c612801f04e60034005806f003600cc004809f006e05141f3800109c2153433386630aba04cc0a3802b02a601643e681af193e035a00fc00d0016006c08a804b010e01cc137400d800a154c01183b10aa232b40608551195a00ec0118ced0aa60034023829501e2010c6538bab021a04e4071804908b6148419283fb01fe034c304400d801a008c2a9855101b632b404084b501e6051401d84330882038c192801f01e206cc2ff80ee803f0ec400f400d80460ec42a98551195a003402e801f808e0302006c023195a15442a983b10182154c2a882590086036c13b820307d2003400f870102fa2b4429680dd04622b841cf808309da1902033cbf3020d008e011808f084a11045ad40498286038c07984350075008e04b85510092154c011806701e603bc444855101fd01260e8808e808f31b4006826a8087010c26b80f6808700cc0028cad0192010c08680f101ee06d4259815f008e07440f18100808f043407881b5064612cc06180250432011c6224043800a03dc078803302be010c023c45b0271010e10081b5195a0324191853709662d140e5849d0b4a170c2f8860b0bb207d4323808901860744080861f0866056c006829500d204e2019c03301c2001401080330aa600246568907012201bc0e988f50c96157c32e881e8067153c05781d3000a00cc04d800b00dd00ce0028cad01620eac05e803300a500fe0378004802f022c03e4013802610fc0024013802e0c0c01f8013062a10146748004802f010c20b804908a6005c0824043882e00fc00b8b6708a500f6368813e8067026c00440238aa61544061400d8aa20014011840703a2023c38082b7197e0a2c0218115008e17f43558253007a0032011c55301b6080c38082b700460a2c34f8a60800300cc000403180620002015c02b0001002e0058000813f028c000408189ce0202004c0090001019e27380668137139c0b84015802a000203ec07d000101e603c800081331f84000400d89ce003200dc01b0001025e273815c81271a44000408f89ce033a045c38100010216146800080ef02a40004007800e0002038c3e5000101be5f6800080d70bb4000406389fe)) (q (ReplayFast.packedGroup 4 0x246c008866f0a220274423400f8016153c00f803300320034010805f0cb217bc28e8ced0076002400383df00f20eec171895719ee001403789268017002c007817a80170034004800700f2000400b801f0066006400e800b00da0a94335803f00c9003e00b80090216008c02480d7000e0f7c000810f008219942fc8066800f003403e811d009a001a005c00d0032007400580490c3e157c3348001002e003c09080530261003e00b82a5068203e400b82a519c500261f58003801a0474038804f002a01f4004801300060c740cf80490e8d0026006804f00e2002400a807d063a00a2001c00d0062002400d8051012200cc014805b063a018c046800f00d602cc0014023801a002e027800501261104005401f801a006a00bc01f184a005c01280f101fe030c12680ff01de091c07b401783a204e40808521003e309400b80c90752003407b80ff01e2086c29b8027027604d407780f3061e0b2c0ef4017803e309408080f1001a04e400f80170a4203fc10d8537052a006422d80f3074e127c01c80cb173e08e412a80770059007e00f813901b6116c07f80f30046040429083a7196a03c414581e1000203c2011c1d1003f04e406180ff042e036c126802f01ed00761f6814b075201fa00cc00d0011005e16f82e3083e00ca008c17b140a) (ReplayFast.packedGroup 1 0x20f9c001400180260034004801f0066006400584bd0042153c01d800f126e001c618800100f22354002806f140a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17359 : (runProg 6 (evenMask 217) (s17359,get4 s17359 0) p17359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h112 h114 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u96 := (R u32 Z1606 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17359 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5136,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1191 32),Z7129,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2345 u125 125),Z3729⟩,⟨⟨(R Z250 u14 14),Z5395,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1511 32),(R Z7464 u80 80),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2669,(R Z4116 u15 15)⟩,⟨⟨(R u68 Z574 68),(R (R Z5679 u107 107) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),Z7708,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2901,Z4506⟩,⟨⟨(R Z915 u114 114),(R Z5871 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2028,Z3424,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5185 u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1294,Z7234,Z1294,Z1294⟩,(R u78 Z2384 78),Z3786⟩,⟨⟨(R u4 Z345 4),(R (R Z5453 u91 91) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1554 32),Z7506,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2740 117),(R Z4187 u127 127)⟩,⟨⟨Z638,(R Z5731 u127 127),Z638,Z638⟩,⟨(R u53 Z1874 53),Z7772,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2954 57),(R Z4569 u115 115)⟩,⟨⟨(R u68 Z1008 68),(R Z6788 u80 80),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u112 Z2073 112),Z3531,(R (R Z4952 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5266 u87 87),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1347,Z7367,Z1347,Z1347⟩,(R u112 Z2436 112),Z3835⟩,⟨⟨(R u1 Z396 1),(R (R Z5505 u91 91) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z7601,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,(R u53 Z2763 53),Z4299⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5777 u114 114),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,Z1933,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4616 u107 107)⟩,⟨⟨Z1076,Z6878,Z1076,Z1076⟩,Z2160,Z3593,(R (R Z5011 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5338,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1471,(R Z7430 u80 80),Z1471,Z1471⟩,(R u57 (R u53 Z2525 53) 57),Z3881⟩,⟨⟨Z493,(R Z5565 u127 127),Z493,Z493⟩,⟨Z1718,Z7658,Z1718,Z1718⟩,(R u53 Z2821 53),Z4392⟩,⟨⟨(R u1 Z817 1),(R Z5824 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1984,Z3341,(R (R Z4689 u114 114) u127 127)⟩,⟨⟨Z1126,Z7020,Z1126,Z1126⟩,(R Z2264 u48 48),Z3684,(R (R Z5053 u15 15) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5153,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1224,Z7142,Z1224,Z1224⟩,Z2353,Z3737⟩,⟨⟨Z281,(R Z5410 u115 115),Z281,Z281⟩,⟨Z1531,(R Z7475 u80 80),Z1531,Z1531⟩,(R u124 Z2710 124),Z4128⟩,⟨⟨(R u68 Z587 68),(R Z5694 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1837 4),Z7734,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2908,(R Z4511 u127 127)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6477,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2042,Z3446,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5192 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1305,Z7253,Z1305,Z1305⟩,(R u112 (R u78 Z2389 78) 112),Z3799⟩,⟨⟨(R u4 Z352 4),(R Z5471 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1560 32),Z7527,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2751 117),(R Z4240 u87 87)⟩,⟨⟨Z645,(R Z5745 u115 115),Z645,Z645⟩,⟨(R u117 Z1900 117),Z7784,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u124 (R u123 Z3087 123) 124),Z4584⟩,⟨⟨(R u68 Z1015 68),Z6827,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u57 Z2089 57),Z3540,(R Z4975 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5283 u87 87) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1364 u59 59),(R Z7404 u80 80),(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u112 Z2482 112),Z3841⟩,⟨⟨(R u65 Z424 65),(R Z5531 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z7634,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u117 Z2787 117),(R Z4309 u127 127)⟩,⟨⟨Z742,Z5784,Z742,Z742⟩,Z1942,(R (R Z3209 u122 122) u125 125),Z4636⟩,⟨⟨Z1093,(R Z6934 u80 80),Z1093,Z1093⟩,(R (R Z2183 u105 105) u122 122),Z3613,(R (R Z5020 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5362 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7435 u80 80),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2581,Z3885⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5579 u115 115),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1761 u114 114),Z7670,(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2865,Z4414⟩,⟨⟨(R u65 Z843 65),(R (R Z5831 u115 115) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2003,Z3357,(R Z4702 u115 115)⟩,⟨⟨Z1135,Z7048,Z1135,Z1135⟩,(R u124 (R u112 Z2285 112) 124),Z3692,(R (R Z5072 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5163 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z7190 u80 80),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u112 Z2375 112),Z3756⟩,⟨⟨(R Z328 u87 87),(R Z5417 u127 127),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1535,(R Z7483 u80 80),Z1535,Z1535⟩,(R u53 Z2728 53),(R Z4169 u115 115)⟩,⟨⟨Z619,(R (R Z5701 u115 115) u127 127),Z619,Z619⟩,⟨(R u68 Z1853 68),Z7738,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2916 57),(R Z4520 u107 107)⟩,⟨⟨(R u4 Z980 4),Z6719,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u112 Z2061 112),Z3473,(R (R Z4920 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5210 u87 87) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1325,Z7274,Z1325,Z1325⟩,(R u78 Z2394 78),Z3805⟩,⟨⟨(R u68 Z367 68),(R Z5484 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1568,Z7569,Z1568,Z1568⟩,(R u53 Z2755 53),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨(R u78 Z685 78),(R Z5752 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u117 Z1909 117),Z7794,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4588 u127 127)⟩,⟨⟨(R u53 Z1030 53),Z6839,(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2136,Z3568,(R Z4992 u15 15)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5302 u87 87) u114 114) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1400 32),(R Z7416 u80 80),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u112 (R Z2502 u80 80) 112),Z3868⟩,⟨⟨(R Z461 u14 14),Z5547,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7643,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u53 Z2807 53),(R (R Z4345 u91 91) u114 114)⟩,⟨⟨Z749,(R (R Z5795 u107 107) u127 127),Z749,Z749⟩,Z1949,(R u64 (R u32 Z3273 32) 64),(R Z4648 u127 127)⟩,⟨⟨Z1102,(R Z6942 u80 80),Z1102,Z1102⟩,Z2194,Z3637,(R (R (R Z5028 u15 15) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5376 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7441 u80 80),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2585,(R Z3951 u114 114)⟩,⟨⟨(R u4 Z551 4),(R Z5586 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1773,Z7680,Z1773,Z1773⟩,Z2878,(R Z4419 u127 127)⟩,⟨⟨Z879,(R (R Z5855 u114 114) u115 115),Z879,Z879⟩,Z2012,Z3375,(R (R Z4706 u115 115) u127 127)⟩,⟨⟨Z1147,Z7083,Z1147,Z1147⟩,Z2308,Z3712,(R Z5087 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5171 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R Z7200 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2380,Z3780⟩,⟨⟨Z334,(R Z5429 u91 91),Z334,Z334⟩,⟨(R u78 Z1545 78),Z7495,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2734 53),Z4181⟩,⟨⟨(R u78 Z631 78),Z5715,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1860 68),Z7750,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u57 Z2929 57) u59 59),Z4545⟩,⟨⟨(R u68 Z999 68),(R Z6781 u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2066,Z3493,(R (R Z4946 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5233 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z7337,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2415,Z3826⟩,⟨⟨(R Z384 u80 80),(R (R Z5497 u91 91) u114 114),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z7588,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u53 Z2759 53),Z4284⟩,⟨⟨(R u78 Z697 78),Z5764,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u117 Z1917 117),Z7813,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3158,(R Z4605 u107 107)⟩,⟨⟨(R u53 Z1043 53),Z6864,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2154,Z3575,(R (R Z5003 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5312 u87 87) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1447,(R Z7425 u80 80),Z1447,Z1447⟩,(R (R u112 (R Z2506 u80 80) 112) u128 128),Z3876⟩,⟨⟨(R u78 Z478 78),(R Z5557 u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1680,Z7652,Z1680,Z1680⟩,(R u53 Z2817 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R Z754 u80 80),(R (R Z5809 u107 107) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1974,Z3321,(R Z4680 u114 114)⟩,⟨⟨Z1116,Z6978,Z1116,Z1116⟩,(R Z2210 u59 59),Z3677,(R (R Z5045 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5386 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1504 32),(R Z7457 u80 80),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2635 u59 59),(R (R Z4088 u15 15) u107 107)⟩,⟨⟨(R u4 Z560 4),Z5670,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7688,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z2892,(R Z4489 u114 114)⟩,⟨⟨Z901,(R (R Z5862 u114 114) u127 127),Z901,Z901⟩,Z2024,Z3412,Z4716⟩,⟨⟨Z1182,Z7116,Z1182,Z1182⟩,Z2320,Z3719,Z5113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5137 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1197 32),Z7132,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2346 u105 105) u125 125),Z3732⟩,⟨⟨(R u78 Z269 78),(R Z5396 u127 127),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1513 32),(R Z7469 u80 80),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2691 u60 60),(R (R Z4117 u15 15) u127 127)⟩,⟨⟨(R u68 Z580 68),Z5683,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),Z7714,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2904,Z4508⟩,⟨⟨(R Z916 u114 114),Z6457,(R Z916 u114 114),(R Z916 u114 114)⟩,Z2029,Z3425,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5186 u115 115) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1296,Z7238,Z1296,Z1296⟩,(R u112 Z2386 112),Z3787⟩,⟨⟨(R u4 Z346 4),(R Z5462 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1555 32),Z7508,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u117 Z2741 117),(R Z4188 u127 127)⟩,⟨⟨Z640,(R Z5739 u114 114),Z640,Z640⟩,⟨(R u53 Z1879 53),Z7773,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2955 57),Z4573⟩,⟨⟨(R u68 Z1010 68),(R Z6789 u80 80),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u112 Z2076 112),Z3534,(R (R Z4964 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5267 u87 87) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1349,Z7378,Z1349,Z1349⟩,Z2442,Z3837⟩,⟨⟨(R u1 Z398 1),(R (R Z5508 u91 91) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1611 32),Z7616,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2781 117),Z4300⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5778 u114 114) u127 127),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,Z1935,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨Z1079,Z6895,Z1079,Z1079⟩,Z2161,Z3594,(R Z5013 u15 15)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5339 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1472,(R Z7431 u80 80),Z1472,Z1472⟩,Z2572,Z3882⟩,⟨⟨(R Z514 u15 15),(R Z5573 u114 114),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1729,Z7663,Z1729,Z1729⟩,(R u53 Z2822 53),Z4405⟩,⟨⟨(R u1 Z819 1),(R Z5826 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1985,Z3352,(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z1127,Z7029,Z1127,Z1127⟩,(R (R Z2267 u48 48) u60 60),Z3686,(R (R Z5056 u15 15) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z7161,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2354,Z3738⟩,⟨⟨(R Z302 u15 15),(R (R Z5411 u115 115) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u78 Z1532 78),(R Z7477 u80 80),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2722 53),Z4148⟩,⟨⟨(R u68 Z592 68),(R Z5696 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1838 4),Z7735,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2909 u128 128),(R Z4512 u127 127)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z6481,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,(R Z2055 u48 48),Z3469,(R Z4907 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5206 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1310,Z7261,Z1310,Z1310⟩,(R u112 (R u78 Z2390 78) 112),Z3800⟩,⟨⟨(R u4 Z353 4),(R (R Z5472 u91 91) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1562 32),Z7533,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4245 u87 87)⟩,⟨⟨Z651,(R (R Z5746 u115 115) u127 127),Z651,Z651⟩,⟨(R u117 Z1903 117),Z7787,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u124 (R u123 Z3088 123) 124),(R Z4585 u127 127)⟩,⟨⟨(R u68 Z1016 68),Z6831,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u57 Z2095 57),Z3546,(R Z4977 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5284 u87 87) u107 107) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1394,(R Z7406 u80 80),Z1394,Z1394⟩,(R u112 Z2485 112),Z3854⟩,⟨⟨Z440,Z5538,Z440,Z440⟩,⟨(R u64 (R u32 Z1619 32) 64),Z7637,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u117 Z2788 117),(R Z4310 u127 127)⟩,⟨⟨Z744,(R Z5785 u127 127),Z744,Z744⟩,Z1945,(R u64 Z3221 64),Z4641⟩,⟨⟨Z1097,(R Z6935 u80 80),Z1097,Z1097⟩,(R Z2184 u105 105),Z3620,(R (R Z5021 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5369,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7437 u80 80),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2582,Z3886⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5580 u115 115) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1762 u114 114),Z7671,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2866,Z4416⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5833,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2005,Z3359,(R Z4703 u115 115)⟩,⟨⟨Z1137,(R Z7071 u80 80),Z1137,Z1137⟩,(R u124 (R u112 Z2287 112) 124),Z3696,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5164 u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z7191 u80 80),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u112 Z2376 112),Z3763⟩,⟨⟨Z329,(R Z5421 u91 91),Z329,Z329⟩,⟨(R u78 Z1536 78),(R Z7484 u80 80),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2729 53),Z4173⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5703,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u68 Z1854 68),Z7739,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2917 57),Z4524⟩,⟨⟨(R u4 Z986 4),Z6725,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2062,Z3477,(R (R Z4935 u15 15) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5220 u87 87) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1326,Z7276,Z1326,Z1326⟩,Z2401,Z3806⟩,⟨⟨(R u68 Z372 68),(R Z5486 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1571,Z7574,Z1571,Z1571⟩,(R u53 Z2756 53),(R (R Z4252 u87 87) u127 127)⟩,⟨⟨(R u78 Z686 78),(R Z5757 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u117 Z1911 117),Z7799,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4589 u107 107)⟩,⟨⟨(R u53 Z1032 53),Z6850,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2147,Z3570,(R Z4994 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5305 u87 87) u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u124 Z1435 124),(R Z7418 u80 80),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R (R u112 (R Z2503 u80 80) 112) u128 128),Z3873⟩,⟨⟨(R Z462 u14 14),Z5549,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z7646,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u53 Z2808 53),(R Z4361 u91 91)⟩,⟨⟨Z750,(R (R Z5803 u107 107) u114 114),Z750,Z750⟩,Z1963,(R u64 (R u32 Z3279 32) 64),(R (R Z4673 u114 114) u115 115)⟩,⟨⟨Z1103,Z6953,Z1103,Z1103⟩,Z2196,Z3671,(R Z5034 u15 15)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5378,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1500,(R Z7444 u80 80),Z1500,Z1500⟩,Z2620,Z3966⟩,⟨⟨(R u4 Z554 4),Z5661,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1782,Z7682,Z1782,Z1782⟩,(R u64 Z2879 64),(R Z4420 u127 127)⟩,⟨⟨Z882,(R (R (R Z5856 u114 114) u115 115) u127 127),Z882,Z882⟩,Z2013,Z3376,(R (R Z4708 u115 115) u127 127)⟩,⟨⟨Z1151,Z7107,Z1151,Z1151⟩,Z2316,Z3713,(R Z5100 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5179 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),Z7217,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u78 Z2381 78),Z3782⟩,⟨⟨(R u4 Z335 4),(R (R Z5430 u91 91) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u78 Z1546 78),Z7502,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2735 53),Z4182⟩,⟨⟨(R u78 Z632 78),(R Z5716 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1862 68),Z7757,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2951 57),Z4546⟩,⟨⟨(R u68 Z1002 68),(R Z6785 u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u112 Z2067 112),Z3498,(R Z4948 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5234 u87 87) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z7339,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2418,Z3828⟩,⟨⟨Z387,(R (R (R Z5498 u91 91) u114 114) u127 127),Z387,Z387⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z7597,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u53 Z2760 53),(R Z4293 u115 115)⟩,⟨⟨(R u78 Z698 78),Z5766,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1924,Z7827,Z1924,Z1924⟩,(R u64 Z3171 64),(R Z4608 u107 107)⟩,⟨⟨(R u117 Z1058 117),Z6867,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2157,Z3577,(R Z5004 u15 15)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5325 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1464,(R Z7427 u80 80),Z1464,Z1464⟩,(R u57 (R u53 Z2512 53) 57),Z3877⟩,⟨⟨(R u78 Z479 78),(R (R Z5558 u107 107) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1689 65),Z7654,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2818 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R Z755 u80 80),(R Z5812 u107 107),(R Z755 u80 80),(R Z755 u80 80)⟩,Z1975,Z3323,(R Z4685 u114 114)⟩,⟨⟨Z1123,Z6986,Z1123,Z1123⟩,(R Z2212 u59 59),Z3679,(R (R (R Z5046 u15 15) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5388 u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1505,(R Z7458 u80 80),Z1505,Z1505⟩,(R Z2639 u59 59),(R Z4092 u15 15)⟩,⟨⟨(R u4 Z561 4),(R Z5671 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7702,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2895,(R Z4493 u115 115)⟩,⟨⟨Z911,(R Z5864 u115 115),Z911,Z911⟩,Z2025,Z3413,(R Z4717 u127 127)⟩,⟨⟨(R u32 Z1184 32),Z7122,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2321,Z3721,(R Z5114 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z7133,Z1205,Z1205⟩,(R (R Z2347 u105 105) u125 125),Z3733⟩,⟨⟨(R u78 Z274 78),(R Z5404 u114 114),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1515 32),(R Z7470 u80 80),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2692 u60 60),(R (R Z4118 u15 15) u127 127)⟩,⟨⟨(R u68 Z581 68),Z5685,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),Z7719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2906 u128 128),(R Z4509 u127 127)⟩,⟨⟨Z935,Z6463,Z935,Z935⟩,Z2030,Z3430,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5188,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1300,Z7244,Z1300,Z1300⟩,(R u112 (R u78 Z2387 78) 112),Z3789⟩,⟨⟨(R u4 Z347 4),(R (R Z5463 u91 91) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1557 32),Z7515,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u117 Z2744 117),(R Z4200 u87 87)⟩,⟨⟨Z641,(R Z5741 u114 114),Z641,Z641⟩,⟨(R u53 Z1885 53),Z7778,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2956 57),Z4581⟩,⟨⟨(R u68 Z1012 68),Z6821,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2079,Z3538,(R (R (R Z4965 u15 15) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5275 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1358,Z7386,Z1358,Z1358⟩,(R (R Z2453 u107 107) u127 127),Z3839⟩,⟨⟨(R u65 Z415 65),Z5528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z7625,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u117 Z2782 117),Z4305⟩,⟨⟨(R u78 Z703 78),(R Z5781 u115 115),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1937,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4629 u115 115)⟩,⟨⟨Z1082,(R Z6902 u80 80),Z1082,Z1082⟩,Z2162,Z3595,(R Z5017 u15 15)⟩⟩,⟨⟨⟨Z175,(R Z5357 u114 114),Z175,Z175⟩,⟨Z1473,(R Z7432 u80 80),Z1473,Z1473⟩,Z2573,Z3883⟩,⟨⟨(R Z515 u15 15),(R (R Z5576 u114 114) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1736,Z7668,Z1736,Z1736⟩,(R u117 Z2835 117),Z4406⟩,⟨⟨Z833,(R (R Z5827 u114 114) u127 127),Z833,Z833⟩,Z1998,Z3353,(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z1128,(R Z7038 u80 80),Z1128,Z1128⟩,(R (R Z2268 u48 48) u60 60),Z3690,(R Z5061 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5156 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z7188 u80 80),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2356,Z3739⟩,⟨⟨(R Z303 u15 15),Z5413,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1533,(R Z7479 u80 80),Z1533,Z1533⟩,(R u53 Z2724 53),(R Z4156 u107 107)⟩,⟨⟨Z599,(R (R Z5697 u114 114) u127 127),Z599,Z599⟩,⟨(R u68 Z1848 68),Z7736,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2910 u128 128),Z4516⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),Z6585,(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,(R u112 Z2058 112),Z3470,(R Z4917 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5207 u87 87) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1311,Z7262,Z1311,Z1311⟩,Z2391,Z3801⟩,⟨⟨(R u68 Z361 68),(R (R Z5477 u91 91) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1564,Z7536,Z1564,Z1564⟩,Z2753,(R Z4246 u87 87)⟩,⟨⟨(R u78 Z683 78),Z5748,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 Z1905 117),Z7788,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u124 Z3098 124),(R Z4586 u127 127)⟩,⟨⟨Z1023,Z6833,Z1023,Z1023⟩,(R u57 Z2100 57),Z3563,(R (R Z4978 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5290 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1395 32),(R Z7407 u80 80),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u112 Z2491 112),Z3861⟩,⟨⟨Z450,Z5540,Z450,Z450⟩,⟨(R u64 (R u32 Z1621 32) 64),Z7639,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u117 Z2789 117),(R Z4311 u127 127)⟩,⟨⟨Z746,(R Z5788 u127 127),Z746,Z746⟩,Z1947,(R Z3237 u59 59),Z4644⟩,⟨⟨Z1098,(R Z6937 u80 80),Z1098,Z1098⟩,(R (R Z2185 u105 105) u122 122),Z3625,(R (R Z5025 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5371,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1497 u125 125),(R Z7438 u80 80),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2583,Z3890⟩,⟨⟨Z546,Z5582,Z546,Z546⟩,⟨(R Z1764 u114 114),Z7675,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u64 Z2876 64),(R Z4417 u127 127)⟩,⟨⟨Z864,(R Z5834 u127 127),Z864,Z864⟩,Z2007,Z3372,(R Z4704 u115 115)⟩,⟨⟨Z1141,(R Z7077 u80 80),Z1141,Z1141⟩,Z2295,Z3707,Z5084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1234 u96 96),(R Z7197 u80 80),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u112 Z2377 112),Z3775⟩,⟨⟨(R Z330 u87 87),(R Z5423 u91 91),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u78 Z1543 78),Z7490,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2731 53),Z4174⟩,⟨⟨(R u78 Z628 78),(R Z5704 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u68 Z1857 68),Z7743,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2926 57),(R Z4532 u114 114)⟩,⟨⟨(R u4 Z989 4),Z6744,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u112 Z2064 112),Z3489,(R (R Z4937 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1335 u89 89),Z7285,(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2412,Z3808⟩,⟨⟨(R u68 Z373 68),(R (R Z5487 u91 91) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z7578,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,(R u53 Z2757 53),Z4272⟩,⟨⟨(R u78 Z688 78),(R Z5759 u107 107),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u117 Z1913 117),Z7800,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4592 u107 107)⟩,⟨⟨(R u53 Z1038 53),Z6853,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2149,Z3572,(R Z5000 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5308 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u124 Z1436 124),(R Z7423 u80 80),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R (R u112 (R Z2504 u80 80) 112) u128 128),Z3874⟩,⟨⟨(R Z466 u14 14),(R Z5550 u127 127),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7648,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u53 Z2809 53),(R Z4362 u91 91)⟩,⟨⟨(R Z752 u80 80),(R (R Z5805 u107 107) u114 114),(R Z752 u80 80),(R Z752 u80 80)⟩,Z1971,(R u64 (R (R Z3285 u48 48) u60 60) 64),(R Z4677 u114 114)⟩,⟨⟨Z1104,Z6962,Z1104,Z1104⟩,Z2198,Z3674,(R (R Z5035 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5380,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1501 32),(R Z7454 u80 80),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2623,(R (R Z4056 u15 15) u87 87)⟩,⟨⟨(R u4 Z555 4),(R Z5662 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1814 u115 115),Z7683,(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z2882,Z4472⟩,⟨⟨Z885,(R Z5858 u114 114),Z885,Z885⟩,Z2016,Z3380,Z4713⟩,⟨⟨Z1153,Z7112,Z1153,Z1153⟩,Z2318,Z3715,(R (R Z5101 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5181 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1288,Z7220,Z1288,Z1288⟩,Z2382,Z3783⟩,⟨⟨(R u4 Z339 4),(R Z5450 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1548 u96 96),Z7503,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2736 53),(R Z4185 u127 127)⟩,⟨⟨(R u78 Z634 78),(R Z5723 u107 107),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1863 68),Z7759,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2952 57),Z4548⟩,⟨⟨(R u68 Z1004 68),(R Z6786 u80 80),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 Z2070 112),Z3527,(R Z4950 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5256 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1339 u89 89) u122 122),Z7341,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u112 Z2429 112),Z3830⟩,⟨⟨(R u1 Z389 1),(R (R Z5501 u91 91) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z7598,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,(R u53 Z2761 53),Z4297⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5767 u127 127),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1925,Z7828,Z1925,Z1925⟩,(R u64 Z3174 64),(R Z4613 u107 107)⟩,⟨⟨(R u117 Z1067 117),Z6872,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2158,Z3589,(R Z5008 u15 15)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5326 u91 91) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1469,(R Z7428 u80 80),Z1469,Z1469⟩,(R u57 (R u53 Z2518 53) 57),Z3878⟩,⟨⟨(R u78 Z485 78),Z5562,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u65 Z1692 65),Z7656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2819 53),Z4380⟩,⟨⟨(R Z756 u80 80),(R (R Z5813 u107 107) u127 127),(R Z756 u80 80),(R Z756 u80 80)⟩,Z1976,Z3331,(R Z4686 u114 114)⟩,⟨⟨Z1124,Z7005,Z1124,Z1124⟩,(R Z2214 u59 59),Z3682,(R (R Z5049 u15 15) u115 115)⟩⟩,⟨⟨⟨Z228,(R (R Z5389 u107 107) u127 127),Z228,Z228⟩,⟨Z1507,(R Z7462 u80 80),Z1507,Z1507⟩,Z2666,(R Z4108 u15 15)⟩,⟨⟨(R u4 Z563 4),(R Z5676 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),Z7705,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2897,Z4497⟩,⟨⟨(R Z913 u114 114),(R (R Z5865 u115 115) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2026,Z3417,(R Z4718 u127 127)⟩,⟨⟨Z1186,Z7126,Z1186,Z1186⟩,(R (R Z2342 u105 105) u125 125),Z3726,Z5130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5147 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1221,Z7141,Z1221,Z1221⟩,Z2348,Z3735⟩,⟨⟨Z277,(R (R Z5407 u114 114) u127 127),Z277,Z277⟩,⟨Z1518,(R Z7472 u80 80),Z1518,Z1518⟩,(R u124 Z2709 124),(R (R Z4120 u15 15) u127 127)⟩,⟨⟨(R u68 Z586 68),(R Z5686 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1836 4),Z7733,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2907 u128 128),(R Z4510 u127 127)⟩,⟨⟨Z942,Z6473,Z942,Z942⟩,Z2033,Z3441,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5189 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1302,Z7248,Z1302,Z1302⟩,(R u112 Z2388 112),Z3795⟩,⟨⟨(R u4 Z351 4),(R Z5469 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1558 32),Z7522,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u117 Z2745 117),(R Z4238 u87 87)⟩,⟨⟨Z644,(R (R Z5742 u114 114) u127 127),Z644,Z644⟩,⟨(R u53 Z1891 53),Z7779,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u124 (R u123 Z3086 123) 124),Z4582⟩,⟨⟨(R u68 Z1013 68),Z6823,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 Z2086 57),Z3539,(R Z4971 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5276 u87 87) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1363 u59 59),(R Z7399 u80 80),(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u112 Z2481 112),Z3840⟩,⟨⟨(R u65 Z418 65),Z5530,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7633,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u117 Z2783 117),Z4306⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5782 u115 115) u127 127),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,Z1939,(R (R Z3208 u125 125) u128 128),Z4633⟩,⟨⟨Z1088,(R Z6917 u80 80),Z1088,Z1088⟩,Z2177,Z3596,(R Z5019 u15 15)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5359,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1476,(R Z7434 u80 80),Z1476,Z1476⟩,Z2576,Z3884⟩,⟨⟨(R Z540 u91 91),(R Z5577 u115 115),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1760,Z7669,Z1760,Z1760⟩,Z2859,Z4408⟩,⟨⟨(R u65 Z840 65),(R Z5830 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2001,Z3355,(R Z4701 u115 115)⟩,⟨⟨Z1134,Z7042,Z1134,Z1134⟩,(R u124 (R u112 Z2280 112) 124),Z3691,(R Z5071 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5161 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1231 u87 87),(R Z7189 u80 80),(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2365,Z3741⟩,⟨⟨Z316,(R Z5414 u127 127),Z316,Z316⟩,⟨(R u78 Z1534 78),(R Z7481 u80 80),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2725 53),Z4160⟩,⟨⟨Z618,(R Z5700 u115 115),Z618,Z618⟩,⟨(R u68 Z1851 68),Z7737,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2911 u128 128),(R Z4517 u107 107)⟩,⟨⟨Z970,(R Z6716 u80 80),Z970,Z970⟩,Z2059,Z3471,(R Z4919 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5208 u87 87) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1313,Z7273,Z1313,Z1313⟩,(R u78 Z2393 78),Z3803⟩,⟨⟨(R u68 Z366 68),(R (R Z5479 u91 91) u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1566,Z7547,Z1566,Z1566⟩,(R u53 Z2754 53),(R Z4248 u87 87)⟩,⟨⟨(R u78 Z684 78),(R Z5749 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u117 Z1907 117),Z7791,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4587 u127 127)⟩,⟨⟨(R u53 Z1027 53),Z6835,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u57 Z2102 57),Z3566,(R Z4991 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5291 u87 87) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1399 32),(R Z7414 u80 80),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R (R u112 Z2501 112) u128 128),Z3866⟩,⟨⟨Z456,(R Z5541 u127 127),Z456,Z456⟩,⟨(R u64 (R u32 Z1622 32) 64),Z7640,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,Z2806,(R Z4312 u127 127)⟩,⟨⟨Z747,(R Z5794 u107 107),Z747,Z747⟩,Z1948,(R u64 (R u32 Z3268 32) 64),(R Z4645 u127 127)⟩,⟨⟨Z1101,(R Z6939 u80 80),Z1101,Z1101⟩,Z2190,Z3629,(R (R Z5027 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5372 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7440 u80 80),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2584,Z3891⟩,⟨⟨(R u4 Z548 4),(R Z5583 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,Z7678,Z1765,Z1765⟩,(R u64 Z2877 64),(R Z4418 u127 127)⟩,⟨⟨Z873,(R Z5837 u127 127),Z873,Z873⟩,Z2008,Z3373,(R (R Z4705 u115 115) u127 127)⟩,⟨⟨Z1146,(R Z7078 u80 80),Z1146,Z1146⟩,Z2296,Z3710,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5170,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z7198 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u112 (R u78 Z2378 78) 112),Z3778⟩,⟨⟨(R Z332 u87 87),(R Z5427 u91 91),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1544,Z7492,Z1544,Z1544⟩,(R u53 Z2732 53),Z4176⟩,⟨⟨(R u78 Z629 78),(R Z5707 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u68 Z1859 68),Z7744,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2927 57),(R Z4536 u115 115)⟩,⟨⟨(R u4 Z990 4),(R Z6749 u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u112 Z2065 112),Z3491,(R Z4938 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5231 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7288,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2413,Z3823⟩,⟨⟨(R u68 Z379 68),(R (R Z5495 u91 91) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),Z7579,(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,(R u53 Z2758 53),(R Z4280 u107 107)⟩,⟨⟨(R u78 Z695 78),(R (R Z5760 u107 107) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u117 Z1914 117),Z7812,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R u53 Z1041 53),Z6859,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2151,Z3574,(R (R Z5001 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5309 u87 87) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7424 u80 80),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R u112 (R Z2505 u80 80) 112) u128 128),Z3875⟩,⟨⟨(R u78 Z472 78),(R Z5555 u107 107),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u1 Z1663 1),Z7650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2810 53),(R Z4364 u91 91)⟩,⟨⟨(R Z753 u80 80),(R (R (R Z5806 u107 107) u114 114) u127 127),(R Z753 u80 80),(R Z753 u80 80)⟩,Z1972,Z3317,(R Z4678 u114 114)⟩,⟨⟨Z1114,Z6967,Z1114,Z1114⟩,Z2207,Z3675,(R (R Z5043 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5381 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1502 32),(R Z7455 u80 80),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2634 u59 59),(R Z4080 u15 15)⟩,⟨⟨(R u4 Z557 4),Z5668,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1815 u107 107) u115 115),Z7685,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z2891,(R Z4477 u107 107)⟩,⟨⟨Z895,(R (R Z5859 u114 114) u127 127),Z895,Z895⟩,Z2022,Z3382,Z4714⟩,⟨⟨Z1155,Z7114,Z1155,Z1155⟩,Z2319,Z3718,Z5111⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5182 u114 114) u127 127),Z35,Z35⟩,⟨Z1291,Z7233,Z1291,Z1291⟩,(R u78 Z2383 78),Z3784⟩,⟨⟨(R u4 Z340 4),(R Z5452 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1553,Z7504,Z1553,Z1553⟩,(R u117 Z2737 117),(R Z4186 u127 127)⟩,⟨⟨(R u78 Z635 78),Z5730,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1871,Z7764,Z1871,Z1871⟩,(R u57 Z2953 57),(R Z4552 u127 127)⟩,⟨⟨(R u68 Z1006 68),(R Z6787 u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u112 Z2071 112),Z3530,(R (R Z4951 u15 15) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5257 u87 87) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1346,Z7366,Z1346,Z1346⟩,(R u112 Z2431 112),Z3833⟩,⟨⟨(R u1 Z392 1),(R Z5504 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z7599,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,(R u53 Z2762 53),Z4298⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5775 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1931,Z7840,Z1931,Z1931⟩,Z3183,(R Z4614 u107 107)⟩,⟨⟨(R u117 Z1069 117),Z6876,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2159,Z3591,(R Z5010 u15 15)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5336,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1470,(R Z7429 u80 80),Z1470,Z1470⟩,(R u57 (R u53 Z2524 53) 57),Z3879⟩,⟨⟨Z490,Z5564,Z490,Z490⟩,⟨Z1712,Z7657,Z1712,Z1712⟩,(R u53 Z2820 53),(R Z4388 u107 107)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5816 u107 107) u127 127),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,Z1982,Z3337,(R Z4688 u114 114)⟩,⟨⟨Z1125,Z7006,Z1125,Z1125⟩,Z2242,Z3683,(R Z5052 u15 15)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5393,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1509,(R Z7463 u80 80),Z1509,Z1509⟩,Z2667,(R Z4113 u15 15)⟩,⟨⟨(R u4 Z564 4),(R Z5678 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1827 4),Z7706,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2898,Z4505⟩,⟨⟨(R Z914 u114 114),(R (R Z5868 u115 115) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2027,Z3420,(R Z4719 u127 127)⟩,⟨⟨(R u32 Z1190 32),Z7128,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R (R Z2344 u105 105) u125 125),Z3727,Z5134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17359 ok17359)
