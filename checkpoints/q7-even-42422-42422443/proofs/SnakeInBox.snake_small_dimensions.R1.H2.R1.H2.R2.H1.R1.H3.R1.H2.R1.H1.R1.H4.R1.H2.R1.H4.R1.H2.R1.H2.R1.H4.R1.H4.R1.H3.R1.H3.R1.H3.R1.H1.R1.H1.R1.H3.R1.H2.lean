import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136904835801273) (lf 693631314737446924) (lf 90117)) (node (lf 34636696870935) (lf 11543830572) (lf 7010555469509138186272) (lf 34636696870935)) (node (lf 1405189058262794264) (lf 125356003328046) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 104576584825608357357895706) (lf 9371927891819419615318) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1646745) (lf 3195149) (lf 7305586271203111387150) (lf 1646745)) (node (lf 11611185315) (lf 139647037456496) (lf 972878680890736696) (lf 11611185315)) (node (lf 1144019321196298414) (lf 9150566945342316298294) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690051161) (lf 1022399588314824718) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 11879456909) (lf 3522871) (lf 6789122476433113088020) (lf 11879456909)) (node (lf 26941055082509) (lf 1144034160575987740) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777865) (lf 125358150811726) (lf 1777865) (lf 1777865)) (node (lf 136904835916005) (lf 1022408385615937568) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14563877015) (lf 3457381) (lf 792716004097916950) (lf 14563877015)) (node (lf 97318524526737) (lf 8412724190796216795166) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 9371927886321861476428) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 1022425979815510078) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597573) (lf 8389369917) (lf 6789194529629104635916) (lf 1597573)) (node (lf 88521357582479) (lf 1089620) (lf 846764697184600096) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 1135002771931168814) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 8486529214475047567450) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7453250302387237781643) (lf 3162391) (lf 7969714093854136991758) (lf 7453250302387237781643)) (node (lf 127005338443943) (lf 12214255644) (lf 990899676470018116) (lf 127005338443943)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1044959917650018318) (lf 1859683) (lf 1859683))) (node (node (lf 14161191059) (lf 3547567) (lf 8117360107336654782484) (lf 14161191059)) (node (lf 130304812884133) (lf 8264925058224903012382) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504331) (lf 123159664394326) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 1022418281489170468) (lf 909411) (lf 909411))) (node (node (lf 85232590957989897477251090) (lf 3539313) (lf 6936696432321592819738) (lf 85232590957989897477251090)) (node (lf 12282388643) (lf 102266124582956) (lf 12282388643) (lf 12282388643)) (node (lf 102762089264516544363790356) (lf 9150548944137946316878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974947) (lf 1022438076188426328) (lf 974947) (lf 974947)))) (node (node (node (lf 1220741) (lf 140204511707326) (lf 8560136003903971360780) (lf 1220741)) (node (lf 53328528793629) (lf 16912539772) (lf 972865486751203360) (lf 53328528793629)) (node (lf 68723570860061) (lf 1144009971320356910) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 9298194966416557129828) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 918828891648401540) (lf 3178785) (lf 8560172033800502018062) (lf 918828891648401540)) (node (lf 3825541157) (lf 17046683676) (lf 3825541157) (lf 3825541157)) (node (lf 56630687883331) (lf 1144016568389894202) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 1130531059751780372) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 84022336846697872777953286) (lf 3490125) (lf 8117450179329202356244) (lf 84022336846697872777953286)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 15033303136) (lf 15906480269) (lf 15906480269)) (node (lf 1859787) (lf 1022438072832983078) (lf 1859787) (lf 1859787))) (node (node (lf 33537319477275) (lf 3506557) (lf 8117360110635189665818) (lf 33537319477275)) (node (lf 1098981675520901284) (lf 9150503889449974857772) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 118761685926086) (lf 9298276019115222040654) (lf 118761685926086) (lf 118761685926086)) (node (lf 1126034062429536434) (lf 8559928838321111941132) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 598033) (lf 3162371) (lf 5682263785514463297550) (lf 598033)) (node (lf 123156108083344) (lf 1008923973335646294) (lf 8117396151526836600880) (lf 123156108083344)) (node (lf 69823216672815) (lf 126456051843126) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689936415) (lf 1022405085738827788) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 7600770206283894702214) (lf 3457325) (lf 8117243013746342936596) (lf 7600770206283894702214)) (node (lf 3154485291) (lf 123151745450012) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489772093574) (lf 9372080998813587701818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071984270166999238) (lf 1022407285701640218) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7896026205551489900678) (lf 3277145) (lf 693636812295585814) (lf 7896026205551489900678)) (node (lf 131404458745999) (lf 927828392173748254) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 138555109113976) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315497005) (lf 1130531061630828592) (lf 7315497005) (lf 7315497005))) (node (node (lf 51131384569877) (lf 229383) (lf 1044919782925385754) (lf 51131384569877)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 1144037459110920276) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 6493929530858903093260) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 90119) (lf 1121530463204868280) (lf 6789122472035066576908) (lf 90119)) (node (lf 52231030431771) (lf 12214902838) (lf 8117360113933724549152) (lf 52231030431771)) (node (lf 136901614297257) (lf 138550143057966) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439131) (lf 9371954913417183887446) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1006739467) (lf 3162383) (lf 8559964868217642598414) (lf 1006739467)) (node (lf 15369314469) (lf 963857187447488540) (lf 8117459208518689669180) (lf 15369314469)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1022407284896333838) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1450129) (lf 3277113) (lf 8117288049742616723476) (lf 1450129)) (node (lf 90673421238059478307651596) (lf 1035953265466703900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 138552290541646) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899561) (lf 1130506871300915232) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12416458905) (lf 3424615) (lf 846759199626461206) (lf 12416458905)) (node (lf 97318457409680) (lf 9150611968144450551838) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 1144026463994773580) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 124807321206846) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1204363) (lf 1139548161054703836) (lf 7305703363693911605260) (lf 1204363)) (node (lf 105014032031895) (lf 15033475168) (lf 7969849211738563002400) (lf 105014032031895)) (node (lf 103916399648923) (lf 9298122879135705120814) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 1144034160576168026) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 42334217805837) (lf 3293463) (lf 8117315068041846112270) (lf 42334217805837)) (node (lf 127005875364007) (lf 1144016568389681180) (lf 1044943972181196870) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 136351925076026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 792714904921833492) (lf 1876195) (lf 1876195))) (node (node (lf 12013756563) (lf 3293509) (lf 8117396136133673811988) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 7896026205547059920926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052438445024641036) (lf 136353804124246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 811051) (lf 1022425978070679588) (lf 811051) (lf 811051))) (node (node (lf 102815008776331) (lf 3473779) (lf 7969714100451206758426) (lf 102815008776331)) (node (lf 12685090995) (lf 11543412780) (lf 12685090995) (lf 12685090995)) (node (lf 1761367) (lf 981897975981359182) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 124809334472796) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 8523849849) (lf 855760901323079692) (lf 188423)) (node (lf 87046200935750735069642768) (lf 1144026464598868044) (lf 8117360116132747804708) (lf 87046200935750735069642768)) (node (lf 16980091067) (lf 102266795671606) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295962) (lf 9298276031209849946212) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 81604190059559036492267526) (lf 3178789) (lf 972855591146553358) (lf 81604190059559036492267526)) (node (lf 7046897705) (lf 112157702848540) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1022408384944848918) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 84023517546408279781031942) (lf 3490127) (lf 8560181044298291658772) (lf 84023517546408279781031942)) (node (lf 105015240155307) (lf 126454441230366) (lf 105015240155307) (lf 105015240155307)) (node (lf 43435743043599) (lf 126459138850916) (lf 43435743043599) (lf 43435743043599)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147))) (node (node (lf 51129237069845) (lf 3408255) (lf 8117414153830718210074) (lf 51129237069845)) (node (lf 1098981675520786580) (lf 1144008871808499756) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 118211594469526) (lf 117655261069396) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389566565) (lf 6124985642184786214924) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1187975) (lf 3326211) (lf 6789068429939049660430) (lf 1187975)) (node (lf 11476967587) (lf 117656804786262) (lf 855780692532379696) (lf 11476967587)) (node (lf 11732696719070832541726) (lf 139650191573046) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 52232909938719) (lf 1022418279878557708) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1187857) (lf 3440943) (lf 6051225691885624573972) (lf 1187857)) (node (lf 11611234467) (lf 136347495596060) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 119860458373196) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022420479841370138) (lf 1908841) (lf 1908841))) (node (node (lf 2214797335) (lf 3440987) (lf 6936696430122569564182) (lf 2214797335)) (node (lf 8781505959783715651726) (lf 86868935475230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893214353) (lf 927853680941187148) (lf 13893214353) (lf 13893214353)) (node (lf 16980484301) (lf 1022425979412856888) (lf 16980484301) (lf 16980484301))) (node (node (lf 1302559) (lf 117653515763717) (lf 7010501426313609642016) (lf 1302559)) (node (lf 100617327796375) (lf 102266258800686) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930329) (lf 1144039658134208596) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 7305586270103599759372) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 8117288045344570212364) (lf 548875)) (node (lf 52231030431759) (lf 1035927978913873974) (lf 7010591498306157215776) (lf 52231030431759)) (node (lf 1116994424628641944) (lf 927837186387722286) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1126020867820175514) (lf 9298194958719975735382) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 10403029131) (lf 3293455) (lf 8117261024846317568014) (lf 10403029131)) (node (lf 56628540203047) (lf 1116979577059786780) (lf 8560172060188781084734) (lf 56628540203047)) (node (lf 14161584323) (lf 1144014369366868022) (lf 14161584323) (lf 14161584323)) (node (lf 6510321697) (lf 1022418280012775438) (lf 6510321697) (lf 6510321697))) (node (node (lf 3422724115) (lf 3391803) (lf 6494001592850987663380) (lf 3422724115)) (node (lf 95119232770189) (lf 1135033558256893980) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 15033172052) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 1022425977802244128) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269787) (lf 3359083) (lf 8117459187627968741398) (lf 1269787)) (node (lf 3959873587) (lf 9298275992726942973982) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 113257214541902) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 1022438074846249028) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1597587) (lf 9335178535360133824700) (lf 8560081960708442816524) (lf 1597587)) (node (lf 720663361889681550) (lf 15436128358) (lf 7305793446681575456800) (lf 720663361889681550)) (node (lf 9224227824150620029098) (lf 9371927869829187059758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 8486529217773582450784) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 81000834017453136398098436) (lf 3244315) (lf 7969786151448175050766) (lf 81000834017453136398098436)) (node (lf 8486322024707362447494) (lf 14362001436) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 918844288368394372) (lf 9371864826031473524794) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1022420479438716948) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3227975) (lf 7231970434992514236436) (lf 46731190542357)) (node (lf 8707709976289488437388) (lf 837756397747126302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980293) (lf 125358956118106) (lf 13758980293) (lf 13758980293)) (node (lf 1941731) (lf 1044959919126413348) (lf 1941731) (lf 1941731))) (node (node (lf 120409073868939) (lf 3473785) (lf 7969732114849716273178) (lf 120409073868939)) (node (lf 12685090981) (lf 125355869110316) (lf 12685090981) (lf 12685090981)) (node (lf 52232641372183) (lf 1008919573745631310) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 138004279394398) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1237127) (lf 8523817057) (lf 8117459182130410602508) (lf 1237127)) (node (lf 10625756950164750401552) (lf 1144027564110495822) (lf 1044925280483524644) (lf 10625756950164750401552)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 9372063008604333998182) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 96216999387275) (lf 3309861) (lf 5682272796012252938260) (lf 96216999387275)) (node (lf 15637749927) (lf 963883575726948380) (lf 15637749927) (lf 15637749927)) (node (lf 127007486189767) (lf 9371927876426256826426) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1022425977131155478) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 3473749) (lf 8560280123490093989908) (lf 118209782161559)) (node (lf 105015240155279) (lf 139648580960286) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879339945998) (lf 139653278580836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389533805) (lf 1130512369932877872) (lf 8389533805) (lf 8389533805))) (node (node (lf 18143888187405) (lf 3539327) (lf 8560172040397571784730) (lf 18143888187405)) (node (lf 31339772698647) (lf 9371927868729675431980) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 1026940568519524436) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 7010429357724455305228) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1187973) (lf 3547567) (lf 5682272792713718054926) (lf 1187973)) (node (lf 12013887651) (lf 123154228707424) (lf 8560172052492199690288) (lf 12013887651)) (node (lf 105015911243935) (lf 8043708257722201391158) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364418639) (lf 1022425976460066828) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731789) (lf 3178801) (lf 7010456383720266088468) (lf 2214731789)) (node (lf 12550791339) (lf 117655261069340) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 13691125836) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 1022424877887946778) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410069) (lf 3277151) (lf 7969714098252183502870) (lf 3825410069)) (node (lf 26941189365777) (lf 963857189192777758) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101173905) (lf 1117004865827668044) (lf 15101173905) (lf 15101173905)) (node (lf 1957999) (lf 124806918553656) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165851) (lf 927828393717252126) (lf 6789149504627947126816) (lf 52229017165851)) (node (lf 855785096552431766) (lf 9297996778346138517550) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1117012018962432152) (lf 138546787516500) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147497) (lf 5903651734897633214476) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056411) (lf 8117306059743079727116) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 12483354682) (lf 8560118000500578123808) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665770) (lf 9371873826633658515502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 9372062999808240975958) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 11476787339) (lf 3227925) (lf 6789122473134578204686) (lf 11476787339)) (node (lf 88859811120685952419553286) (lf 1116987273641295900) (lf 972881979425620030) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 113262180548666) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 1022425976594284558) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5570224147) (lf 3522875) (lf 6936768486617095995412) (lf 5570224147)) (node (lf 103915728511117) (lf 94568603549726) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 16643981396) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 124805307940896) (lf 893027) (lf 893027))) (node (node (lf 50031738740763) (lf 3506539) (lf 1044917583902130198) (lf 50031738740763)) (node (lf 1532083) (lf 819749695819005996) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 8043744299713359953998) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161841) (lf 1022435875957178438) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 172037) (lf 8523735103) (lf 7010609501709550452748) (lf 172037)) (node (lf 855771350710796430) (lf 917511) (lf 8117459193125526880288) (lf 855771350710796430)) (node (lf 9224227823600260169882) (lf 9371954891426951331886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 1135030259722092640) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 774698310208405636) (lf 3359007) (lf 7010609502809062080526) (lf 774698310208405636)) (node (lf 3288670247) (lf 15435874332) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 9298086856935755857978) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022438071625023508) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182981046451145187332) (lf 3375437) (lf 7231979442191768993812) (lf 10182981046451145187332)) (node (lf 34637904994319) (lf 9371783745845017919518) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 138553095848026) (lf 15906480325) (lf 15906480325)) (node (lf 1958115) (lf 1022421580158320678) (lf 1958115) (lf 1958115))) (node (node (lf 981886983952621706) (lf 3391869) (lf 6936768489915630878746) (lf 981886983952621706)) (node (lf 16443187349) (lf 138550008840236) (lf 16443187349) (lf 16443187349)) (node (lf 119311441748167) (lf 9150611994532729618510) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 5903597691702104670220) (lf 2056371) (lf 2056371)))) (node (node (node (lf 598023) (lf 8389533793) (lf 990868890144440332) (lf 598023)) (node (lf 1008894837821472912) (lf 139646903238740) (lf 8117423167627042734118) (lf 1008894837821472912)) (node (lf 34638576082975) (lf 12214501430) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001999) (lf 1022395190134030348) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 113810124955787) (lf 3260711) (lf 6936651393026784149524) (lf 113810124955787)) (node (lf 12416589993) (lf 1135020364117164060) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 9371972912422530613306) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 124804636852246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118209782210711) (lf 3473751) (lf 7010456384819777716246) (lf 118209782210711)) (node (lf 105015105904783) (lf 927828390294700062) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714439) (lf 139653412798566) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 96763667791920) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521677) (lf 86870478536732) (lf 8117540254620284813338) (lf 51129505521677)) (node (lf 93696104730989123407855654) (lf 9150620983040286703660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 1144034160575987796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007269) (lf 666609716973174796) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1253521) (lf 3227913) (lf 6789077437138304417806) (lf 1253521)) (node (lf 10773096719422698307588) (lf 1035953267681312868) (lf 990888681353740336) (lf 10773096719422698307588)) (node (lf 140200551833775) (lf 1144014369366638646) (lf 140200551833775) (lf 140200551833775)) (node (lf 105784551419033653416149022) (lf 124803965763596) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 10805715087) (lf 3309873) (lf 693635712783958036) (lf 10805715087)) (node (lf 6862972516324592599178) (lf 1035947767908483100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 13825114190) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 124804905287706) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5973155865) (lf 3514795) (lf 7010501420816051503126) (lf 5973155865)) (node (lf 11215841098488869093392) (lf 981871587702292510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159128408208) (lf 963882477960216652) (lf 123159128408208) (lf 123159128408208)) (node (lf 7584210991) (lf 1022438074309378108) (lf 7584210991) (lf 7584210991))) (node (node (lf 34636831121423) (lf 1134993976576671774) (lf 747685505382268960) (lf 34636831121423)) (node (lf 1405154423445192728) (lf 11677630510) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52233044189211) (lf 8265123247394833252438) (lf 52233044189211) (lf 52233044189211)) (node (lf 66527500640313) (lf 7010456379322219577356) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 155653) (lf 136905574121688) (lf 8559982881516640485388) (lf 155653)) (node (lf 52228882915351) (lf 11678031918) (lf 7231916398394055458848) (lf 52228882915351)) (node (lf 12416639145) (lf 126455514972206) (lf 12416639145) (lf 12416639145)) (node (lf 104576584816600607743361050) (lf 8412724221582542372950) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1646761) (lf 3244301) (lf 7969669057857863204878) (lf 1646761)) (node (lf 15369281699) (lf 837756396002066460) (lf 990893079400251448) (lf 15369281699)) (node (lf 1144019321196298398) (lf 8412724203990356328502) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510338141) (lf 1022401787338113038) (lf 6510338141) (lf 6510338141))) (node (node (lf 1187981) (lf 3178809) (lf 6936696429023057936404) (lf 1187981)) (node (lf 33538393350157) (lf 1117015860944044060) (lf 33538393350157) (lf 33538393350157)) (node (lf 1908937) (lf 126457662455886) (lf 1908937) (lf 1908937)) (node (lf 136904835915977) (lf 1022413883174158368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805780629) (lf 3506533) (lf 828744801116946454) (lf 10805780629)) (node (lf 797232803100295312) (lf 1008893185466564638) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 9371954907919625748556) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 1022435875420307518) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 6936768482219049484300) (lf 1138823)) (node (lf 105014166282391) (lf 1106004) (lf 8560136014899087638560) (lf 105014166282391)) (node (lf 105016045559987) (lf 1144009971320127534) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605909) (lf 1026940569324912730) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1155085) (lf 3211543) (lf 8117288046444081840142) (lf 1155085)) (node (lf 100617059360931) (lf 1116992771199516700) (lf 1044942872669569092) (lf 100617059360931)) (node (lf 55530505183301) (lf 125356808634426) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491))) (node (node (lf 10403111059) (lf 3195205) (lf 792714904586289172) (lf 10403111059)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 125358687682646) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 1022420480512458788) (lf 909387) (lf 909387))) (node (node (lf 85232590957989897477251082) (lf 3359091) (lf 7010483408616565243930) (lf 85232590957989897477251082)) (node (lf 12282388627) (lf 9371783753541599313964) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 9298122896727891165262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 124809066037336) (lf 974931) (lf 974931)))) (node (node (node (lf 1351813) (lf 17114808510) (lf 7231979437793722482700) (lf 1351813)) (node (lf 53328528793625) (lf 17046741118) (lf 990879885260718112) (lf 53328528793625)) (node (lf 68723570745373) (lf 9298276001523035996206) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766861) (lf 9371981942711529554020) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1171471) (lf 3211553) (lf 8117459183229922230286) (lf 1171471)) (node (lf 7046766629) (lf 112155823800348) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 8043744288718243676218) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 1022401787874983958) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 84023517438318590189256710) (lf 3408207) (lf 882786897133862932) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169870) (lf 119857371365406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 136354475212896) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 1130524463889874982) (lf 1859755) (lf 1859755))) (node (node (lf 51129505521691) (lf 3539325) (lf 792718203121172506) (lf 51129505521691)) (node (lf 1098981675520901268) (lf 927836088755142700) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 118761685926038) (lf 9372062995410194464846) (lf 118761685926038) (lf 118761685926038)) (node (lf 2007157) (lf 5534689831825006821388) (lf 2007157) (lf 2007157)))) (node (node (node (lf 598041) (lf 3195139) (lf 5903624714399380570126) (lf 598041)) (node (lf 1335331) (lf 1026938371845161046) (lf 8560118009296671146032) (lf 1335331)) (node (lf 69823216672799) (lf 12214730806) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 1022407284762116108) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7600842263877932630150) (lf 3506477) (lf 675621314274443284) (lf 7600842263877932630150)) (node (lf 3959791659) (lf 125351037141020) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 113263388508236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999206) (lf 1022408385213284378) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7896026205551422750854) (lf 3342681) (lf 8559982887014198624278) (lf 7896026205551422750854)) (node (lf 7010555477762724118670) (lf 9371873817837565493278) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 139654620758136) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484325) (lf 1022420481854636088) (lf 16980484325) (lf 16980484325))) (node (node (lf 51131384569869) (lf 1105948) (lf 6125057710773940551712) (lf 51131384569869)) (node (lf 105015777091735) (lf 8486322024702932336686) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 1035953265466703956) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 6936651388628737638412) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 155655) (lf 136904768684216) (lf 6936696424625011425292) (lf 155655)) (node (lf 34636696838159) (lf 12214919222) (lf 792721501656055840) (lf 34636696838159)) (node (lf 136901614297241) (lf 139649654702126) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 1026938370301657174) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1812045835) (lf 3211535) (lf 5903651735997144842254) (lf 1812045835)) (node (lf 15369347237) (lf 981871586225405980) (lf 990895278423507004) (lf 15369347237)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 6510338081) (lf 1022408384407977998) (lf 6510338081) (lf 6510338081))) (node (node (lf 1204243) (lf 3309881) (lf 720657310548230164) (lf 1204243)) (node (lf 90673421238057828838834188) (lf 125351842578460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 139651802185806) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425608) (lf 1022421579755667488) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14563942553) (lf 3457383) (lf 8117423158830949711894) (lf 14563942553)) (node (lf 97318457376912) (lf 9150620975343705309214) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 9298276018015710412876) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1044959920871243838) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 7969786150348663422988) (lf 1335435)) (node (lf 105014032031887) (lf 15033491552) (lf 8117423164328507850784) (lf 105014032031887)) (node (lf 103916399583387) (lf 9371909855430677545006) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 9298276025712291807322) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 80999653353768227677749252) (lf 3326231) (lf 747675609777618958) (lf 80999653353768227677749252)) (node (lf 6715398561535624495238) (lf 13690830876) (lf 990910671586295896) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 14161240211) (lf 3342661) (lf 828743701605318676) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 8264961087021922041886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153036) (lf 138552827412566) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 614443) (lf 1022438072698765348) (lf 614443) (lf 614443))) (node (node (lf 120407194820747) (lf 3506547) (lf 8117288053041151606810) (lf 120407194820747)) (node (lf 12416606373) (lf 117659287601196) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 9150566958536455831630) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 138003474006108) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 8523849841) (lf 8117450174931155845132) (lf 319495)) (node (lf 10625756950164884652056) (lf 113258623828046) (lf 8117396144929766834212) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 837769591886659638) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 9372063007504822370404) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 81605370651179753903570950) (lf 3195173) (lf 990869989656068110) (lf 81605370651179753903570950)) (node (lf 11342766245) (lf 1117004865827602460) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 9371909862027747311674) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 1022413882503069718) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 118207768879251) (lf 3375445) (lf 8117540251321749930004) (lf 118207768879251)) (node (lf 97318524510351) (lf 10604118046) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 15301738596) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 1022421580829409328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537051025421) (lf 3441023) (lf 8117423161029972967450) (lf 33537051025421)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1117010363385823316) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 6493920523659648335884) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253511) (lf 3416479) (lf 8117234003248553295886) (lf 1253511)) (node (lf 12013838499) (lf 1117010364392734806) (lf 8560145030894435418160) (lf 12013838499)) (node (lf 105015911309487) (lf 918834387058524214) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 1022420478901846028) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1140973581) (lf 3457327) (lf 6493947549655459119124) (lf 1140973581)) (node (lf 12550774955) (lf 138546787287068) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 123158993305676) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1130506870898262042) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3825410071) (lf 3473755) (lf 7010483406417541988374) (lf 3825410071)) (node (lf 8781505959783715618958) (lf 8043744273325080887326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101190345) (lf 9371873843126332932172) (lf 15101190345) (lf 15101190345)) (node (lf 16980484269) (lf 1022435875017654328) (lf 16980484269) (lf 16980484269))) (node (node (lf 18144022454295) (lf 125353386082332) (lf 8117306070738196004896) (lf 18144022454295)) (node (lf 855785096552530086) (lf 8264979110216524578862) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117015867454570696) (lf 1117019159478976596) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 8117243009348296425484) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 720652912501719052) (lf 286739)) (node (lf 86441664369572614550798358) (lf 100064618741814) (lf 7969822190140798730272) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 7896134300734210031662) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1135024762163953750) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11476770955) (lf 3326223) (lf 693632414249074702) (lf 11476770955)) (node (lf 88858040197222780681601030) (lf 1134993975837704220) (lf 891817186132803646) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 9298276005921082507318) (lf 13624729795) (lf 13624729795)) (node (lf 6510288929) (lf 1022420479036063758) (lf 6510288929) (lf 6510288929))) (node (node (lf 5570207763) (lf 3440955) (lf 8117315071340380995604) (lf 5570207763)) (node (lf 103915460059277) (lf 136347495825436) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 15301640276) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 1022435873407041568) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 32437673631771) (lf 3391851) (lf 8117540252421261557782) (lf 32437673631771)) (node (lf 3691405347) (lf 95669054717996) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 1117005965339295822) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144045712428351662) (lf 124807723860036) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1597603) (lf 2089087) (lf 6936804511016068513804) (lf 1597603)) (node (lf 855771900802187414) (lf 15436144742) (lf 8117450185926272122912) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 1008901981559586862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555702301) (lf 1026943867859796064) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 95117487743115) (lf 3277083) (lf 792711606051405838) (lf 95117487743115)) (node (lf 8486322024707295297670) (lf 14630469660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 927843783457488954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022421578950361108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182728842672787832836) (lf 3260743) (lf 8117414150532183326740) (lf 10182728842672787832836)) (node (lf 1433647) (lf 8264979101420431556638) (lf 1433647) (lf 1433647)) (node (lf 14832738507) (lf 126458467762266) (lf 14832738507) (lf 14832738507)) (node (lf 2056429) (lf 1022413883576811558) (lf 2056429) (lf 2056429))) (node (node (lf 837756402512576650) (lf 3187075) (lf 8117306067439661121562) (lf 837756402512576650)) (node (lf 12685090965) (lf 126455380754476) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038939215151174) (lf 9298167932724164952142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 5460875833932270125068) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1368199) (lf 8523751521) (lf 8560181039900245147660) (lf 1368199)) (node (lf 123705863954585) (lf 117656804573268) (lf 6789194543922755797030) (lf 123705863954585)) (node (lf 34638576148527) (lf 9297996782744185028662) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 1135043453861691504) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 96217938927759) (lf 3162407) (lf 5903633724897170210836) (lf 96217938927759)) (node (lf 11879653541) (lf 981897974504865820) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 9298167921729048674362) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 100615985488019) (lf 3490133) (lf 1044916484390502420) (lf 100615985488019)) (node (lf 131404458762415) (lf 7600977379558972555294) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 15435956326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 1022435874480783408) (lf 7584194637) (lf 7584194637))) (node (node (lf 33537319477269) (lf 3277185) (lf 8117459189826991996954) (lf 33537319477269)) (node (lf 34638307680279) (lf 1008900882047959084) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 119854284357716) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1253509) (lf 3383707) (lf 5903633721598635327502) (lf 1253509)) (node (lf 8338730055520019054755) (lf 123154362925152) (lf 891809489551409200) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 9371873831031705026614) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232641437727) (lf 1022438071088152588) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 3288473613) (lf 3211569) (lf 7305604288900155785236) (lf 3288473613)) (node (lf 11745452171) (lf 1135024762163740700) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 136353133035596) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 1022425977399590938) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5972893717) (lf 3318163) (lf 8117288050842128351254) (lf 5972893717)) (node (lf 62125695688749) (lf 9371909846634584522782) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159128408264) (lf 1135019264605585484) (lf 123159128408264) (lf 123159128408264)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 18144022421519) (lf 963857190736281630) (lf 7010510433512864399392) (lf 18144022421519)) (node (lf 855784546461073558) (lf 9371783754641110941742) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9150593986187843141784) (lf 139646433362004) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 6493947545257412608012) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1138821) (lf 2056379) (lf 6494001588452941152268) (lf 1138821)) (node (lf 88521357615255) (lf 13691297868) (lf 7010609512704666730528) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 963865983540953134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 1008926170815397978) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 13624270987) (lf 3277077) (lf 6936696425724523053070) (lf 13624270987)) (node (lf 96218610196643) (lf 11677319196) (lf 990896377935134782) (lf 96218610196643)) (node (lf 1613893) (lf 12482936890) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 1022435872199081998) (lf 15101304993) (lf 15101304993))) (node (node (lf 10134659219) (lf 3309885) (lf 7010555462912068419604) (lf 10134659219)) (node (lf 130304812916909) (lf 9150359766565317345310) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698537163) (lf 16912449620) (lf 14698537163) (lf 14698537163)) (node (lf 1007725) (lf 137999447474208) (lf 1007725) (lf 1007725))) (node (node (lf 50031738707979) (lf 3539307) (lf 6051252716781923729434) (lf 50031738707979)) (node (lf 1466531) (lf 7896026213243641315372) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 8265105228598277226574) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992432) (lf 1022438074980466758) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 303109) (lf 8523604031) (lf 7231970430594467725324) (lf 303109)) (node (lf 1318945) (lf 1106032) (lf 891800693458386976) (lf 1318945)) (node (lf 1548349) (lf 9371972905825460846638) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1144037459111051360) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 918813498284261508) (lf 3408159) (lf 846754801579950094) (lf 918813498284261508)) (node (lf 3825541159) (lf 917532) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 9371873833230728282170) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 1130524462681915412) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83572884127876) (lf 3391821) (lf 7969849205141493235732) (lf 83572884127876)) (node (lf 61027123601455) (lf 112160789856286) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758931085) (lf 139652607492186) (lf 13758931085) (lf 13758931085)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 3416479) (lf 7010555466210603302938) (lf 981886983751221386)) (node (lf 12684927125) (lf 139649520484396) (lf 12684927125) (lf 12684927125)) (node (lf 119311441748119) (lf 9371972923417646891086) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 6493893502061884063756) (lf 1859795) (lf 1859795)))) (node (node (node (lf 598021) (lf 8121098337) (lf 8560280119092047478796) (lf 598021)) (node (lf 123156108132504) (lf 139647037456468) (lf 855775194974240806) (lf 123156108132504)) (node (lf 69823216705583) (lf 117659958689846) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1022398488668962828) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 113811198697611) (lf 3309863) (lf 7231799298206673846292) (lf 113811198697611)) (node (lf 15637815465) (lf 1144027563506122780) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 1135009369001164858) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 1044959918186889238) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6715326495144419672198) (lf 3490135) (lf 7231817313704694988822) (lf 6715326495144419672198)) (node (lf 105015105872015) (lf 7896134291938117009438) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893165199) (lf 16643981424) (lf 13893165199) (lf 13893165199)) (node (lf 7315693613) (lf 124806381682736) (lf 7315693613) (lf 7315693613))) (node (node (lf 51131384602653) (lf 102263507337244) (lf 972862188216320026) (lf 51131384602653)) (node (lf 93696104730988573316399126) (lf 1144008871808729132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297584074776) (lf 1026943867054456916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1384593) (lf 3260681) (lf 6936651389728249266190) (lf 1384593)) (node (lf 88255274378863047984037892) (lf 126452897808486) (lf 1044931877553291312) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 8043744286519220420662) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664186910) (lf 137998105296908) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 11879456911) (lf 3408183) (lf 8559982885914686996500) (lf 11879456911)) (node (lf 1417261) (lf 119854284357660) (lf 1417261) (lf 1417261)) (node (lf 1646789) (lf 117661569302606) (lf 1646789) (lf 1646789)) (node (lf 62129454227497) (lf 137999044821018) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268893333) (lf 3375461) (lf 6789149499130388987926) (lf 10268893333)) (node (lf 11216124826914795094032) (lf 9150566932148176764958) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159128375440) (lf 981896876469731404) (lf 123159128375440) (lf 123159128375440)) (node (lf 8523735143) (lf 1130524465366270012) (lf 8523735143) (lf 8523735143))) (node (node (lf 52229017165839) (lf 1144001175697211422) (lf 8560036935707285307424) (lf 52229017165839)) (node (lf 1405189058262908952) (lf 117659421818926) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 52232909840411) (lf 981902374027870294) (lf 52232909840411) (lf 52232909840411)) (node (lf 113643491687329514818043960) (lf 7305604284502109274124) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))) (node (node (node (node (node (lf 286725) (lf 136905574121656) (lf 6125039685380314759180) (lf 286725)) (node (lf 34636696870927) (lf 11678048302) (lf 7305703374689027883040) (lf 34636696870927)) (node (lf 12416639129) (lf 11677859886) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825607806998102042) (lf 1008923971792142422) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 7379454317793767374980) (lf 3260685) (lf 8117243010447808053262) (lf 7379454317793767374980)) (node (lf 11611218085) (lf 10603446300) (lf 8117423179721670639676) (lf 11611218085)) (node (lf 1144019321196232862) (lf 9298167919530025418806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690051105) (lf 1130488178395004942) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 11879587985) (lf 3211577) (lf 7010483405318030360596) (lf 11879587985)) (node (lf 33538124849165) (lf 1135030259721961500) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 13825343566) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1130500274231050272) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12416393365) (lf 3359079) (lf 7010609507207108591638) (lf 12416393365)) (node (lf 97318457409704) (lf 9371954882630858309662) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107619411) (lf 1035940071998275660) (lf 6107619411) (lf 6107619411)) (node (lf 7449731119) (lf 1022438074443595838) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1204359) (lf 139104664395965) (lf 7010555458514021908492) (lf 1204359)) (node (lf 105014166282383) (lf 14362386518) (lf 7231979448788838760480) (lf 105014166282383)) (node (lf 105016045559979) (lf 8265105211006091182126) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398294557) (lf 9150621008329054142554) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 24740957921293) (lf 3227927) (lf 720654012013346830) (lf 24740957921293)) (node (lf 127005338427555) (lf 12482723868) (lf 8117540278809540624454) (lf 127005338427555)) (node (lf 55531042054213) (lf 126456320278586) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875))) (node (node (lf 12013723795) (lf 3227973) (lf 8560081965106489327636) (lf 12013723795)) (node (lf 130304812884109) (lf 100066161770526) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 126458199326806) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 1022421580024102948) (lf 909355) (lf 909355))) (node (node (lf 102815008776339) (lf 3391859) (lf 7231844337501482516506) (lf 102815008776339)) (node (lf 12550824099) (lf 112161729380396) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 9371909873022863589454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 1044959922616074328) (lf 974899) (lf 974899)))) (node (node (node (lf 1613957) (lf 140204511707326) (lf 7969849200743446724620) (lf 1613957)) (node (lf 53328528793617) (lf 17046757502) (lf 8560280130087163756576) (lf 53328528793617)) (node (lf 1423171021246398492) (lf 9372062977818008420398) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 139103322218701) (lf 1135032458745348196) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 25840603766799) (lf 3244321) (lf 891790797853736974) (lf 25840603766799)) (node (lf 3825606697) (lf 963882476215304220) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 8265105217603160948794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 1022405086409916438) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 84023517546404981246148614) (lf 3440975) (lf 8560172037099036901396) (lf 84023517546404981246148614)) (node (lf 91277957943850287122137102) (lf 123155906297886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 138553498501216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 124805710594086) (lf 2056395) (lf 2056395))) (node (node (lf 15944730714125) (lf 3359103) (lf 8117396139432208695322) (lf 15944730714125)) (node (lf 1098979476094877844) (lf 9371873825534146887724) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 972895731106496662) (lf 981902372551442516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131109) (lf 5682263784414951669772) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598057) (lf 3260675) (lf 6124985643284297842702) (lf 598057)) (node (lf 2617548835) (lf 1035945571099918422) (lf 7305766433879904206896) (lf 2617548835)) (node (lf 69823216607263) (lf 136351656640566) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909938767) (lf 1022408384273760268) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7600842271574581174406) (lf 3522861) (lf 8559964871516177481748) (lf 7600842271574581174406)) (node (lf 3959808043) (lf 126450682986524) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 13690896460) (lf 1646665) (lf 1646665)) (node (lf 1044962122311188646) (lf 1022413882771505178) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1253401) (lf 3359067) (lf 6493974572352735019030) (lf 1253401)) (node (lf 8781505959783715651750) (lf 963857187447930910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893214409) (lf 139654889193596) (lf 13893214409) (lf 13893214409)) (node (lf 15906676941) (lf 1022421581366280248) (lf 15906676941) (lf 15906676941))) (node (node (lf 85837127663781805736280076) (lf 112159246352412) (lf 6493992592248802672672) (lf 85837127663781805736280076)) (node (lf 101717107859607) (lf 819750797209681966) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043033) (lf 125351842578516) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 7010438364923710062604) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 7010483400919983849484) (lf 155659)) (node (lf 52228882882575) (lf 100064618512438) (lf 8560081971703559094304) (lf 52228882882575)) (node (lf 16711622825) (lf 918829989012013102) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241098) (lf 9150611998930776129622) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 1812062219) (lf 3244303) (lf 7010456380421731205134) (lf 1812062219)) (node (lf 8412490009117514285188) (lf 1008893184392282140) (lf 8560280145480326545468) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1035927977370370102) (lf 13356277955) (lf 13356277955)) (node (lf 6510321753) (lf 1022413881966198798) (lf 6510321753) (lf 6510321753))) (node (node (lf 1543675923) (lf 3326265) (lf 8560009907512451268628) (lf 1543675923)) (node (lf 103915728511147) (lf 1117018059967332380) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 14362001492) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 1130507970812559392) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14564139161) (lf 3506535) (lf 855766398881218582) (lf 14564139161)) (node (lf 97318323159184) (lf 1134993975838375966) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 981897974504915022) (lf 14698569923) (lf 14698569923)) (node (lf 17114718415) (lf 1022425980218163268) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1597579) (lf 1139548161054572732) (lf 8117360102938608271372) (lf 1597579)) (node (lf 105014031999119) (lf 15301910628) (lf 855771896439357472) (lf 105014031999119)) (node (lf 105015911276699) (lf 8265123225404600696878) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555767885) (lf 9372063002007264231514) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 81000833945388945089052676) (lf 3162395) (lf 7231916388498450808846) (lf 81000833945388945089052676)) (node (lf 8486285992611741450374) (lf 13825064988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 792714906532446228) (lf 1859779) (lf 1859779))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 8560117993903508357140) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 8412535039611866890270) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 139652339056726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 1130524463755657252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073901723) (lf 3252619) (lf 720660609083113498) (lf 120409073901723)) (node (lf 12416606357) (lf 119858310889516) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 9298140911126400680014) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 1044959922884509788) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 581639) (lf 8523849825) (lf 882782499087351820) (lf 581639)) (node (lf 10625756950164884652048) (lf 963883579015348302) (lf 8117423166527531106340) (lf 10625756950164884652048)) (node (lf 16980091053) (lf 8264979114614571089974) (lf 16980091053) (lf 16980091053)) (node (lf 138553297944780) (lf 1135033558256975974) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 81605370723237347941498886) (lf 3227941) (lf 8560280120191559106574) (lf 81605370723237347941498886)) (node (lf 11879653543) (lf 1135019264605519900) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 8265123232001670463546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 1022420479572934678) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 100615985504407) (lf 3391829) (lf 972858889681436692) (lf 100615985504407)) (node (lf 105015240155303) (lf 136350046027806) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879339946054) (lf 136354743648356) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941613) (lf 1022424879364341808) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069837) (lf 3473791) (lf 855768597904474138) (lf 51129237069837)) (node (lf 34638441930791) (lf 963864885774172204) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 1144031961552699476) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 6789068428839538032652) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1384583) (lf 3482023) (lf 666610816484802574) (lf 1384583)) (node (lf 11476983971) (lf 1135024762902249558) (lf 7305793455477668479024) (lf 11476983971)) (node (lf 105015911309471) (lf 927841584434233398) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909873183) (lf 1022421578413490188) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 2214731791) (lf 3506479) (lf 6789095454835348815892) (lf 2214731791)) (node (lf 11611234443) (lf 981902372551442460) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 125358016593996) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1022421579353014298) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5972893719) (lf 3490139) (lf 7231844335302459260950) (lf 5972893719)) (node (lf 8781505959233624260750) (lf 8265105202209998159902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101190289) (lf 981896874993287244) (lf 15101190289) (lf 15101190289)) (node (lf 15906480301) (lf 1022438074040942648) (lf 15906480301) (lf 15906480301))) (node (node (lf 18144022454287) (lf 10604290078) (lf 8560027928508030550048) (lf 18144022454287)) (node (lf 855785096552530070) (lf 837765195719196718) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1008925627905540248) (lf 1144040757645852756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 675616916227932172) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548883) (lf 2072827) (lf 8560009903114404757516) (lf 548883)) (node (lf 86441664369572614550798350) (lf 1135007170716205110) (lf 8117396142730743578656) (lf 86441664369572614550798350)) (node (lf 34638710399003) (lf 8265069182209072152622) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020317460381850) (lf 1144031961552912470) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 13624254603) (lf 3178773) (lf 6125039686479826386958) (lf 13624254603)) (node (lf 88859811084653856798556166) (lf 1144001175226662940) (lf 8560181067388035842110) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 9372080996614564446262) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 1022421578547707918) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1812127763) (lf 3473723) (lf 747678908312502292) (lf 1812127763)) (node (lf 103915728511141) (lf 1135043453861691420) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 15435874388) (lf 14698520779) (lf 14698520779)) (node (lf 1117020815994978472) (lf 1022438072430329888) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 50029859676187) (lf 3441003) (lf 972859989193064470) (lf 50029859676187)) (node (lf 3691405331) (lf 9371729710346070769708) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076869) (lf 1135020364117213262) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584210993) (lf 1044959921273897028) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 7158066364012550996100) (lf 8523800639) (lf 8117396131735627300876) (lf 7158066364012550996100)) (node (lf 855771900802187406) (lf 917509) (lf 882793494203629600) (lf 855771900802187406)) (node (lf 9224227824150619963546) (lf 9150593962542034059310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 1035951067114553440) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 112711552835723) (lf 3490077) (lf 8560081961807954444302) (lf 112711552835723)) (node (lf 1384489) (lf 15033171996) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 8043708259921224646714) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1022424877485293588) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980732527781374738436) (lf 3293511) (lf 846758100114833428) (lf 83418980732527781374738436)) (node (lf 34637904994343) (lf 837756399626174494) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980237) (lf 14630649946) (lf 13758980237) (lf 13758980237)) (node (lf 1941707) (lf 1022418281623388198) (lf 1941707) (lf 1941707))) (node (node (lf 981871590588432522) (lf 3219847) (lf 8117315074638915878938) (lf 981871590588432522)) (node (lf 12416491669) (lf 11543642156) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151126) (lf 9371954909019137376334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 5534662810227242549260) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1630343) (lf 8389599345) (lf 8117540246923703418892) (lf 1630343)) (node (lf 123705863954577) (lf 119855693643860) (lf 8560081975002093977638) (lf 123705863954577)) (node (lf 34638576148511) (lf 112162400469046) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701915) (lf 1144052852273938544) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 113810124972175) (lf 3211559) (lf 6493929535256949604372) (lf 113810124972175)) (node (lf 12416524453) (lf 1008919572671741980) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 9371954898024021098554) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1022438071759241238) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118208171532435) (lf 3408215) (lf 5903651740395191353366) (lf 118208171532435)) (node (lf 131403519221903) (lf 918821192918990878) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198023) (lf 136354877866086) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 1022438073504071728) (lf 7584194605) (lf 7584194605))) (node (node (lf 51129505521685) (lf 3309953) (lf 891797394923503642) (lf 51129505521685)) (node (lf 34638307581975) (lf 9371954890327439704108) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1117012562409111636) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 7969660049559096819724) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1384581) (lf 3178761) (lf 6124994650483552600078) (lf 1384581)) (node (lf 1351717) (lf 1144037459715145824) (lf 8560181059691454447664) (lf 1351717)) (node (lf 140200551866527) (lf 100063075008566) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418591) (lf 1130524462145044492) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 3288604689) (lf 3244337) (lf 7969687075554907602964) (lf 3288604689)) (node (lf 12550758563) (lf 1144031961552699420) (lf 12550758563) (lf 12550758563)) (node (lf 1646791) (lf 138552156323916) (lf 1646791) (lf 1646791)) (node (lf 62129454243881) (lf 1022438072027676698) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3825475609) (lf 3342687) (lf 720658410059857942) (lf 3825475609)) (node (lf 62125695688745) (lf 8265123216608507674654) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008919579920498832) (lf 1144026463994544204) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523751535) (lf 1022421581634715708) (lf 8523751535) (lf 8523751535))) (node (node (lf 34636831121431) (lf 86870344990750) (lf 7969741125347505913888) (lf 34636831121431)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 1135043453861691476) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 6789095450437302304780) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 8117315066942334484492) (lf 1204357)) (node (lf 88521357615247) (lf 13691314252) (lf 7231970441589584003104) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 1008901980485746734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 9298167939321234718810) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11476885643) (lf 3293461) (lf 7010483402019495477262) (lf 11476885643)) (node (lf 127004935774371) (lf 1008901980485435420) (lf 8560280146579838173246) (lf 127004935774371)) (node (lf 42336097181763) (lf 117660227125306) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101272225) (lf 124804099981326) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403094675) (lf 3309887) (lf 7231916391796985692180) (lf 10403094675)) (node (lf 130304007577741) (lf 95668115193886) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 17046683732) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 1044959918857977888) (lf 893003) (lf 893003))) (node (node (lf 85231410240267290920763402) (lf 3285391) (lf 6493974574551758274586) (lf 85231410240267290920763402)) (node (lf 1466515) (lf 8264961094718503436332) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 8412679181188222074958) (lf 64327135043605) (lf 64327135043605)) (node (lf 958563) (lf 124807858077766) (lf 958563) (lf 958563)))) (node (node (node (lf 565253) (lf 115457101795695841518534718) (lf 8117414146134136815628) (lf 565253)) (node (lf 18144022470681) (lf 16644087928) (lf 8560181050895361425440) (lf 18144022470681)) (node (lf 33539064438813) (lf 1035923579323858990) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718491165) (lf 9298276029010826690656) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7527046280383705464964) (lf 3490079) (lf 8117423154432903200782) (lf 7527046280383705464964)) (node (lf 7046766631) (lf 16643981340) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 963872580610719802) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 124804502634516) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1237015) (lf 3440973) (lf 8117423157731438084116) (lf 1237015)) (node (lf 34637770711055) (lf 113260301500446) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906611405) (lf 125359358771296) (lf 15906611405) (lf 15906611405)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091))) (node (node (lf 18143888236565) (lf 3441021) (lf 7305703371390492999706) (lf 18143888236565)) (node (lf 16443023509) (lf 918828887621337132) (lf 16443023509) (lf 16443023509)) (node (lf 119311441649815) (lf 9371981930616901648462) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 8117206980551277395980) (lf 1859763) (lf 1859763)))) (node (node (node (lf 204817) (lf 1729451534465302640) (lf 1044912086343991308) (lf 204817)) (node (lf 123156108132496) (lf 981902375571374166) (lf 8117540261217354580006) (lf 123156108132496)) (node (lf 69823216705567) (lf 119858981978166) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001951) (lf 1022399588180606988) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 113811198828687) (lf 3375405) (lf 7305586274501646270484) (lf 113811198828687)) (node (lf 15637881001) (lf 117653516222492) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 1144016568390123578) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1022405086678351898) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7895918115861830975622) (lf 3178841) (lf 7305604289999667413014) (lf 7895918115861830975622)) (node (lf 131404458746023) (lf 8043708244528061857822) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040714383) (lf 16912449648) (lf 16040714383) (lf 16040714383)) (node (lf 8389501005) (lf 138000521216048) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537050976269) (lf 229381) (lf 990876586725834778) (lf 33537050976269)) (node (lf 105015777091763) (lf 100067235512366) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 123152819290196) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1646737) (lf 3326217) (lf 7010438366023221690382) (lf 1646737)) (node (lf 10773348921001831055364) (lf 138547525812336) (lf 8117423177522647384120) (lf 10773348921001831055364)) (node (lf 140200551768223) (lf 8486466144289054965814) (lf 140200551768223) (lf 140200551768223)) (node (lf 105785658228184424395685918) (lf 1044959917515800588) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1187983) (lf 3424567) (lf 6125039689778361270292) (lf 1187983)) (node (lf 33538124898341) (lf 1117012562409111580) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564270277) (lf 119860592590926) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 1044959918455324698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805780631) (lf 3391845) (lf 7010555464011580047382) (lf 10805780631)) (node (lf 11216124826914660876304) (lf 9298140884738121613342) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123158994157712) (lf 9150566957436944203852) (lf 123158994157712) (lf 123158994157712)) (node (lf 7449927759) (lf 1044959920737026108) (lf 7449927759) (lf 7449927759))) (node (node (lf 52231030448159) (lf 1144001175831429150) (lf 6789194540624220913696) (lf 52231030448159)) (node (lf 11511308765289750265880) (lf 119858445107246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961290) (lf 9150566962934502342742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238745) (lf 7969687071156861091852) (lf 136905641238745) (lf 136905641238745)))))) (node (node (node (node (node (lf 548869) (lf 136905573990584) (lf 6493974566855176880140) (lf 548869)) (node (lf 52228882915343) (lf 95666572230702) (lf 7969786161343779700768) (lf 52228882915343)) (node (lf 16711622839) (lf 136351119769646) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 9298167937122211463254) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1138699) (lf 3293453) (lf 675618015739559950) (lf 1138699)) (node (lf 125905692598437) (lf 927828389891653660) (lf 855787289602146364) (lf 125905692598437)) (node (lf 1144019320927797406) (lf 9371954895824997842998) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338137) (lf 1130491476929937422) (lf 6510338137) (lf 6510338137))) (node (node (lf 1319057) (lf 3227961) (lf 7969714097152671875092) (lf 1319057)) (node (lf 59926403915789) (lf 1144037459110920220) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 136353267253326) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1022420480244023328) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14563877013) (lf 3408231) (lf 8117414151631694954518) (lf 14563877013)) (node (lf 797232803100295312) (lf 8486529181489698734110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 1135019264605814860) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 1130524465500487742) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597575) (lf 139104127525053) (lf 7231916387398939181068) (lf 1597575)) (node (lf 87421577519247) (lf 14630821978) (lf 7305766425083811184672) (lf 87421577519247)) (node (lf 105016045559963) (lf 963865985285799982) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 1135026961187209306) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 42333143965709) (lf 3277079) (lf 8560009904213916385294) (lf 42333143965709)) (node (lf 127005875298467) (lf 1008908577555300380) (lf 990900775981645894) (lf 127005875298467)) (node (lf 55531042086981) (lf 12483166266) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022408384810631188) (lf 811043) (lf 811043))) (node (node (lf 14161207443) (lf 3260741) (lf 6936804515414115024916) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 819741999237611550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153092) (lf 14362214486) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 811083) (lf 1022424878559035428) (lf 811083) (lf 811083))) (node (node (lf 120407194820755) (lf 3424627) (lf 7305631313796454940698) (lf 120407194820755)) (node (lf 12550824083) (lf 113261241024556) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 8265123242996786741326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 120952923603036) (lf 811091) (lf 811091)))) (node (node (node (lf 122887) (lf 140204511707326) (lf 8117423153333391573004) (lf 122887)) (node (lf 10625473221738958618640) (lf 112159112200268) (lf 1044923081460269088) (lf 10625473221738958618640)) (node (lf 12685107373) (lf 9372080992216517935150) (lf 12685107373) (lf 12685107373)) (node (lf 123160135155916) (lf 1144039658134306916) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 43433863667727) (lf 3277089) (lf 8560181040999756775438) (lf 43433863667727)) (node (lf 7046832169) (lf 981896874993221660) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 963872582355566650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1022407285433204758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 84023517546408279848181766) (lf 3457359) (lf 8117459186528457113620) (lf 84023517546408279848181766)) (node (lf 91277957943849737030778894) (lf 125354929586206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363))) (node (node (lf 33537051025429) (lf 3383707) (lf 7010609509406131847194) (lf 33537051025429)) (node (lf 1098981675118133396) (lf 981879282807242796) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 118761685827734) (lf 1026938369496236116) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121131093) (lf 5903624713299868942348) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 79791760605869320014184452) (lf 3293443) (lf 6493920524759159963662) (lf 79791760605869320014184452)) (node (lf 11208532131) (lf 117656670568534) (lf 8117423173124600873008) (lf 11208532131)) (node (lf 11732412989545260630046) (lf 138550679928886) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451415) (lf 1022413881831981068) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7600842271574514024582) (lf 3408175) (lf 5903651739295679725588) (lf 7600842271574514024582)) (node (lf 11745468587) (lf 7516880924) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 117661435084876) (lf 4899528773) (lf 4899528773)) (node (lf 1071983720075411622) (lf 1022418280818081818) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1677910037) (lf 3391835) (lf 6789122477532624715798) (lf 1677910037)) (node (lf 8781442908838841073806) (lf 1008893184392724510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101190349) (lf 8043708269816829296716) (lf 15101190349) (lf 15101190349)) (node (lf 15906676909) (lf 1022424879901212728) (lf 15906676909) (lf 15906676909))) (node (node (lf 85837127663780156267462668) (lf 9060384796) (lf 6789140497428692369440) (lf 85837127663780156267462668)) (node (lf 105015642841239) (lf 9297978763947629002798) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1117018059967332436) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800631) (lf 7231799293808627335180) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 286731) (lf 1040507) (lf 7969714092754625363980) (lf 286731)) (node (lf 52231030431767) (lf 1008906381149601846) (lf 6936804522011184791584) (lf 52231030431767)) (node (lf 16711622809) (lf 9371864819434403758126) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820241050) (lf 1035945569556414550) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 9597722763) (lf 3260687) (lf 7231817309306648477710) (lf 9597722763)) (node (lf 1368103) (lf 1035914782559158300) (lf 8117450202418946539582) (lf 1368103)) (node (lf 13624713411) (lf 9150620988537844842550) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 1130500273023090702) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1812111379) (lf 3359035) (lf 6493992585651732906004) (lf 1812111379)) (node (lf 103915460059301) (lf 1117019159478976540) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214667) (lf 14630469716) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 1022424878290599968) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7969822190145161576596) (lf 3539303) (lf 8117450180428713984022) (lf 7969822190145161576596)) (node (lf 1466419) (lf 1144001175227334686) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1035941170838667342) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 1022435875822960708) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1335443) (lf 1139548160517701820) (lf 792710506539778060) (lf 1335443)) (node (lf 7010483411371519295630) (lf 15301927012) (lf 8560145022098342395936) (lf 7010483411371519295630)) (node (lf 105015911211163) (lf 9150566940944269787182) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 9372081016405773746266) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 81000834017446539126980612) (lf 3195163) (lf 7305703364793423233038) (lf 81000834017446539126980612)) (node (lf 8486322021408760414342) (lf 688156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311491) (lf 9150503897146556252218) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 1130500273425743892) (lf 1859747) (lf 1859747))) (node (node (lf 1220629) (lf 3211591) (lf 7010609506107596963860) (lf 1220629)) (node (lf 8707709974640019669132) (lf 102265185058846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601103884) (lf 123159932829786) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958125) (lf 124805576376356) (lf 1958125) (lf 1958125))) (node (node (lf 120409073868947) (lf 3449251) (lf 8560009910810986151962) (lf 120409073868947)) (node (lf 12685041829) (lf 123156845821996) (lf 12685041829) (lf 12685041829)) (node (lf 48934106488855) (lf 9371927887421373104206) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 127558583386206) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1171591) (lf 8523817073) (lf 8560172032700990390284) (lf 1171591)) (node (lf 10625756950164884619280) (lf 113258758275150) (lf 990882084283973668) (lf 10625756950164884619280)) (node (lf 138551150198956) (lf 837769593765707830) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553499295948) (lf 9298276032309361573990) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 87420906365067) (lf 3260709) (lf 1044913185855619086) (lf 87420906365067)) (node (lf 12416524455) (lf 113255335444508) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 1022424877619511318) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 118208171548823) (lf 3424597) (lf 990873288190951444) (lf 118208171548823)) (node (lf 97318524477583) (lf 138549069316126) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 138553766936676) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661))) (node (node (lf 51131384569883) (lf 3506559) (lf 8117450182627737239578) (lf 51131384569883)) (node (lf 34638441930775) (lf 981879284283686956) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1008926169741606996) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 6936642381429482881036) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1646727) (lf 3514795) (lf 8559955861018387841038) (lf 1646727)) (node (lf 12013854883) (lf 1144031962157006934) (lf 882802290296651824) (lf 12013854883)) (node (lf 140200551866551) (lf 7896134305132256542774) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 1022424876948422668) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288473615) (lf 3522863) (lf 6936669407425293664276) (lf 3288473615)) (node (lf 11745452195) (lf 1008923970718318620) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 126457528238156) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 1130507970409906202) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214797333) (lf 3539291) (lf 7305631311597431685142) (lf 2214797333)) (node (lf 1450033) (lf 8412679154799943008286) (lf 1450033) (lf 1450033)) (node (lf 15101173961) (lf 112157702914124) (lf 15101173961) (lf 15101173961)) (node (lf 1135037413527748780) (lf 1130524465097834552) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 34636831121435) (lf 10604306462) (lf 6494001599448057430048) (lf 34636831121435)) (node (lf 828762948696850582) (lf 9150422825756193669166) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1117015867454570648) (lf 136347495825492) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 8559964867118130970636) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548899) (lf 2089211) (lf 6493992581253686394892) (lf 548899)) (node (lf 86441664369572614550765582) (lf 12483338298) (lf 828750298675085344) (lf 86441664369572614550765582)) (node (lf 33539064487979) (lf 8486430111093989425198) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525))) (node (node (lf 10403045515) (lf 3195157) (lf 6493974567954688507918) (lf 10403045515)) (node (lf 88859811120682653817520134) (lf 11543085084) (lf 8117540274411494113342) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 112162668904506) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 1022424877082640398) (lf 15101305049) (lf 15101305049))) (node (node (lf 3422740499) (lf 3506491) (lf 6789194534027151147028) (lf 3422740499)) (node (lf 97318390243469) (lf 1144052852273938460) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 917588) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1130524463487221792) (lf 909421) (lf 909421))) (node (node (lf 50031738724379) (lf 3457387) (lf 990874387702579222) (lf 50031738724379)) (node (lf 1499315) (lf 100067101294636) (lf 1499315) (lf 1499315)) (node (lf 51133264076821) (lf 1144027563506171982) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584194609) (lf 1130531062973005892) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 106501) (lf 8523735135) (lf 828739303558807564) (lf 106501)) (node (lf 855771900802154638) (lf 1089648) (lf 8560172043696106668064) (lf 855771900802154638)) (node (lf 9224218816401005428890) (lf 9298167915131978907694) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718556749) (lf 9298194964217533874272) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 112711552868493) (lf 3522845) (lf 828740403070435342) (lf 112711552868493)) (node (lf 2751782949) (lf 15301640220) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 927843785336537146) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022425976996937748) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 8560136008302017871892) (lf 10182981044251920580612)) (node (lf 26941189316623) (lf 9150422816960100646942) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738501) (lf 136354072559706) (lf 14832738501) (lf 14832738501)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675))) (node (node (lf 981886983952621714) (lf 3375485) (lf 747682206847385626) (lf 981886983952621714)) (node (lf 16443187365) (lf 136350985551916) (lf 16443187365) (lf 16443187365)) (node (lf 103367511432038389123694614) (lf 1026933972255146062) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 5682236762817187397644) (lf 2056403) (lf 2056403)))) (node (node (node (lf 139271) (lf 8389599329) (lf 972854491634925580) (lf 139271)) (node (lf 88521290481808) (lf 9060614228) (lf 8560118003799113007142) (lf 88521290481808)) (node (lf 69823216705591) (lf 113261912113206) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034719) (lf 124807724097604) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 96217938911371) (lf 3227943) (lf 6789077440436839301140) (lf 96217938911371)) (node (lf 15637749925) (lf 113257214492700) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 8486529196882861523002) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1130524462816133142) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118209782145171) (lf 3424599) (lf 6493947550754970746902) (lf 118209782145171)) (node (lf 96218744414351) (lf 9150503881753393463326) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197967) (lf 138553901154406) (lf 13893197967) (lf 13893197967)) (node (lf 8389501029) (lf 1130524464560963632) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477261) (lf 3342721) (lf 8560181047596826542106) (lf 33537319477261)) (node (lf 65424633159703) (lf 1026915280557473836) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 1135026961187029076) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072821) (lf 8117234002149041668108) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1646725) (lf 3211529) (lf 6493929531958414721038) (lf 1646725)) (node (lf 55528357437477) (lf 1035953267547095140) (lf 972874282844225584) (lf 55528357437477)) (node (lf 105015642808479) (lf 1116992771199762486) (lf 105015642808479) (lf 105015642808479)) (node (lf 69825364353055) (lf 76972458491916) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 9731956877) (lf 3260721) (lf 8117261028144852451348) (lf 9731956877)) (node (lf 12550758539) (lf 1008926169741606940) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 139651667968076) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 1130524463084568602) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5972959257) (lf 3408225) (lf 8560009908611962896406) (lf 5972959257)) (node (lf 62125695672361) (lf 8412697169198452523038) (lf 62125695672361) (lf 62125695672361)) (node (lf 113263389507728) (lf 8265105227498765598796) (lf 113263389507728) (lf 113263389507728)) (node (lf 7584211023) (lf 1022424880169648188) (lf 7584211023) (lf 7584211023))) (node (node (lf 52229017165847) (lf 86870479208478) (lf 8117315077937450762272) (lf 52229017165847)) (node (lf 66524279136297) (lf 113261375242286) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 1144050653250650196) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 6936669403027247153164) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1335429) (lf 8389500989) (lf 747674510265991180) (lf 1335429)) (node (lf 105014166282395) (lf 13825515598) (lf 8117414157129253093408) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 1116988373153251374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555816989) (lf 9371954915616207143002) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 13624369291) (lf 3326229) (lf 7231844330904412749838) (lf 13624369291)) (node (lf 100617059377319) (lf 1116988373152940060) (lf 891820484667686980) (lf 100617059377319)) (node (lf 55530236715075) (lf 119859250413626) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709823844512) (lf 137998239514638) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 12013707411) (lf 3350935) (lf 7305703368091958116372) (lf 12013707411)) (node (lf 103915460010125) (lf 7600842271570151194654) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 119861129461846) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 1022408385884373028) (lf 892971) (lf 892971))) (node (node (lf 85232590831888008332066826) (lf 3482023) (lf 6789122479731647971354) (lf 85232590831888008332066826)) (node (lf 12550856883) (lf 8486322023603420708908) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 963883577471844430) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 1130531063107223622) (lf 958547) (lf 958547)))) (node (node (node (lf 1155205) (lf 17114808558) (lf 846753702068322316) (lf 1155205)) (node (lf 18144022470673) (lf 16912523388) (lf 8117540257918819696672) (lf 18144022470673)) (node (lf 68723570860077) (lf 1116988373153480750) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977997) (lf 9150621013826612281444) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 918828891447050372) (lf 3522847) (lf 855762000834707470) (lf 918828891447050372)) (node (lf 3288670245) (lf 16912449564) (lf 3288670245) (lf 3288670245)) (node (lf 56630687899719) (lf 1116994970223018042) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644005) (lf 1044959918052671508) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 47832447049751) (lf 3457357) (lf 855765299369590804) (lf 47832447049751)) (node (lf 91276186993368266130636814) (lf 10603888670) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832738445) (lf 126458870415456) (lf 14832738445) (lf 14832738445)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 18143888236557) (lf 3473789) (lf 7969786158045244817434) (lf 18143888236557)) (node (lf 846777896962130068) (lf 918828889500385324) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 118211661586583) (lf 1144027563506401358) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 639588119208902668) (lf 1728691) (lf 1728691)))) (node (node (node (lf 335889) (lf 1729451534465302624) (lf 5534689832924518449166) (lf 335889)) (node (lf 1008894837821472912) (lf 1008923970718318597) (lf 972868785286086694) (lf 1008894837821472912)) (node (lf 34638307647519) (lf 123157516910646) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701903) (lf 1022401787203895308) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 6420178585566483398790) (lf 3391789) (lf 7969669061156398088212) (lf 6420178585566483398790)) (node (lf 8560118009301034123428) (lf 119852807913500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1130491477735243802) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7896026202252887867526) (lf 3227993) (lf 8117261029244364079126) (lf 7896026202252887867526)) (node (lf 131403384938639) (lf 8265069173412979130398) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 17046683760) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 1044959919931719728) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237020685) (lf 1089564) (lf 8560280126788628873242) (lf 51129237020685)) (node (lf 101717107957911) (lf 819750795330633774) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 1135030259721961556) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 5903633720499123699724) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1384601) (lf 3178765) (lf 7231799294908138962958) (lf 1384601)) (node (lf 10773348923201055662084) (lf 139646903238768) (lf 855785090578890808) (lf 10773348923201055662084)) (node (lf 860289795624386718) (lf 9371909859828724056118) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 1022398488803180558) (lf 1843297) (lf 1843297))) (node (node (lf 10805715085) (lf 3473719) (lf 6493974571253223391252) (lf 10805715085)) (node (lf 24741897609229) (lf 1135026961187029020) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 123159127523406) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 1022407286104293408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12416393367) (lf 3424613) (lf 8117360108436166410262) (lf 12416393367)) (node (lf 97318524526761) (lf 9371927861033094037534) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 9298140910026889052236) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1022424880303865918) (lf 7449927727) (lf 7449927727))) (node (node (lf 17044242358287) (lf 11543814188) (lf 6936768493214165762080) (lf 17044242358287)) (node (lf 11511308765289750265880) (lf 123156980039726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 9298140915524447191126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 8117261023746805940236) (lf 136905641107641) (lf 136905641107641)))))))
set_option maxRecDepth 524288 in
private def p38756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x500ea0186510ca619546d25403a80636d43328e08a807199c3358d9aa803369c3388df8a7ff380432c8daea7fb196c32f8d98a7f7351c69786671a414fe60c0815aa6870dec1ff890711e922069a1888091fb26bc47e49a7935e269c3d653f7935a257a9fac8c1111326cc44453f3935a23129edd3f327b637fa9f9c6670ce236b29f8ccab08ae319a9f7c98b122932562298c94a6cb1fa42d993650da94fb64da8880a7d705641f753e9820a02129f3c45708b62f9a9f2c50110054f8e0838084a7c322044da88a29b3b199c3358d9ca7bf252c2d148fba59223ea466c9ad11994f7607e808492db063404241b98fca199c2c285ff12da25e448b89cf083a1c9441e41b7837200a40db53db8cd6368a9eccfab10763e1a9ebc2e3087e10729eac41d279618129e9c587092a136a9e8c3f307d6048c0bf815ca79f0afc13c53cd90220e440cc92d50bfe4f2e48c892112dd210640b878710814ece3f693b2a793041412f4957935e255a9e3c7770e5a264c2a6494992f22522982c813032e18a498253c5924224629e1c8ff1317267c4c5535f8e5a4d7c48a535b9026115c9ad53c190260e4422a8418a77f4bb44db53bd8e661cbc23d8846a77704242be93b981060e329d7c81b275d4d9e3529366a76f03ec07053b58e821eec30953b3827e0f6a9d8c4c30da94ebe21887b310554eb60e181d521e14eae05484a70a594ad627f8084a55f206c9578437256a0e941d39384915b26cc45653a9918e21ee43d8066a55f206c3a482f505ee4aba483c9ad120d264e4c989bb1285242e4b9890aa74f16142da487390e623724cbc9970e594e96320882d0f6218329c0c81b0f7e0e941d393810c2926e62c6803490d721ac4dc48ef873e23ba9ccd39912ad4e8e40d84730f1e211a4b2c9c712c94ba640d81b10a424ba49d0c81b05ee06c421b535d89b20972422c12302c517be40d839f26b917ae2f580810bdd0e2640d8844870b0e2403d8384908b11d4422539f903611d4421539d903606b4960539b82b20fca14dc29b06d94e664d789caa72f147428c80348db31a9436c53958d561e2426c86e6a72711e4420539185a20b2c364538f8d561abc156499190e62644396538d8e5a0d044c989bb11cd4e2e411872d136e271c4c85389928225e4471486f90de25b29c3c9bb12cd4e162909380a707027c0d793818a3e00d29bfc5170a2600d22bcc57912cd4df601881b4a6f71bac36b5379a6d6272a9bbc6ad0d5e00d249fc99f127d4b6e32292daa6eb1d542839373815214aa9b8c5830c4217f2488c0dd05e211c41b448ef82b20fb2436c6a512222454435886d11ce261c4cb834711de1b629b7c7bf0b9123be2a4872c90e321c4477536d8dae23a6474936b935e26229b4c2e106e60d0295fd2bf0e594d9e26186d8a6cb262c4cf8958a6c70cbc080838aa69b20f49a68340a6c31cb44b5935f933e265a9aec46d08614b8e971883ca6b70e4420c5359868e1cac2a8535785ca0e4421053558bfa4d4e295935192ca271c49c534f92ca271c4db48eb933e23aa9a6c8eb133e27329a5c2ab0f160aba9a4c05305561e2c004534787fe019c484887b933a21ea1e4c48d09b90efe1df87b307914d160828260817300fc18c80b8a68726d446141a38b0e183a0d0c1a3001a068208fc121023e1f029a0c39908614cfe1cb83eca67b1efc2e0533ba67647f4164920ca6770b141639218a67301040c28084a6471b7c27c9322a66f099c146533585ae1c42999d22709d648ba998c7650e1d48c6918923d09ce48da918c4eb09de48c28fdc5110e95478e8f191fb056e47b28f1c2bd0586478a991c05326454cbe02982cf01094cb623f878f09054cae16283f8a653206498780bb264f0b9c3b685150e954c9603e807b00d24c8e157803309bd4c860c48256a63f015427c8084a63b0c641c6531b8d564c6640b87c0a62f0c7c987531588221f4c1e35313a61e02ec3b68328a623109c0d9530f807e02e2465c9b511950026165805304ce0aba000c0110012000403384c510ea24b64d9892ca61b15bc042530b922226ec45d5309901a243c48b887310de26dc4b685ff0c021e7c38e8822a60f11640638214a607204c2848197260621cc4878965260b107c3d58602a60724e42955301902a1d8c3ea882aa5ff203c3f3846310794bf62818084a5f74be441189b710e6243c4d184190e521eb297cc7190e3e1eb420c92f7934e26bc48952cf90324b3a97ac80f08ba4b64965883ca5e701e42f6499992821cb44378998a5e31e442b152ef834e06ac01a52c38b0e206496186150a3e1372976c9c7121d15e643589c88ae715cc03e8578a5d7056411c52e98f7e1852956d2ad0c294b9e2698034a5cb03741b452c78ec24b1a971d2cb08394b863b48646a5bf05642e152dd87320f1a363c6a90d8d4b6e3b4882ea5b3203c22e8193087a0b8c20e52d789fa200a96ac19908414b4e09f8212a5a320642c392cf8a361832966c81925854b2e4e492c993762442963c0a906154b1627f8712a587146c960c5870c294afe4dd8992a57b0e4420f52bb9022160c31185fca573123427987d109694ade4088199083927164e389c4a56b184c3df8436a56702a40f252b18c5a167a957c613255b16342c7803484bb1aac3c582a90dcd096e12d807904b91c3603c807f07191c2e38580830e19) (ReplayFast.packedGroup 6 0x26764089370932f0244988498582024c7220ec81308391ad635186b4826700e409946d58d4a1b5213dc03b04f509f601d827c84f300ec13c44ab807a12aa254c03d095112b601e84ac815f00dc05740ab806e02aa056c037015902c601b80b0828b01240a241438092050a0a4c0490291051e0248146828301240a04137807204da064c0470191033602380cc8197011c065429580960a5214bc04b052d0a4e0258292827300e409c427f807609fa14cc04b053104d601c813492fb204c95e44c7809a131a264c04d0991131602684c4899b013426644cb809a132a36bc6a50dad237e4dd88de927726ec49d494d937625324bcc9bb12f921f64e3887c9267271c4c248b9938e22e2432c99d10c9249e4ce892691b3267446c48cf933a233a442c99d110923de4ce88f6911f26744474931933a24ca492c9ad1249235e4d688d6914b26b44524899935a2262490c9ad12612406490890091cb248447248bf924222fa45bc921116d256e4bc895a92a725e44a9494192f2250245ec979117922d64bc88b492ff267c4cb494f935e253a4bac9af12fd247e48f89749257247c4954963923e258a4b9c91f13ad24de48f8936923b25cc48e491b92e6246a47cc97311f1236e4b988da91a325cc468499b92e62752431c9b510c5248e4da8922915f26d4457486193662182469c9b311a51eb64d587ac932b26a43d6487d93461eb2396c99b0e5921de4ca872c80cf21f4033487590ee019a434c87500cd0066434801890cb219400c486790ce0062431c86300314b8e22d8783101e065c17292e29233246449089d110794dee3b986a526f55236337845d0332106c3d5880f083a1cac3d28725107a259e4e489bb12ce181220cc8130831108640984208837204c20d441f9026107a411c80d104520f6407883c8c0320443004605902218122fec8110bf917fe40885fe8c07204430146b78d461ada35cc6a30d7151e602a9478a8eb013ca3a4d7f8d5a35fa9fcc05127f14ede02793b6a7a701549e9534985964d229a5c053269502e608080b8a7231aa49c843c980aa0f22488c791122121160288844a5b7205496d52c190324b020d1c81903454d0640d9340a66f0b2c99b532385a24c8a98bc091262d0aae02982aa855b014c15642af80a60aba159c0530565137e02a84de89c7015427144dd80aa137226dc05509b5138602a84e09087205c421483f902e20fa423c817108d0ac602982b0851b010c146461190321842307c8190c1d10e640d84388c2b206430a460d90321832309c8190c2520b640a882c817f00fc05f40bb807e02ea139c6af04e5126635684988277010409d40e3809e038a073c04f01cd1b9e35586e682bb01440ae415f80a2057a0b1c05102c50586028816081cb013c07240df809e037a070c04f01c102f601f80bc818300fc060415b80a2056a364c6a90d911b3635486cc8dcb1aac37246e38d561b8a370c6ab0dc112ce02284b28963011425844b7808a12da25ac045096912e602284b88863206c2184433903610ca21ac81b086910de40d84368d971aa436546cf8d521b3a418c815106120be40a882e905720544154829902a20a2a3dc04f28f54ed640c93b4a71f014c9c752b9808a4ae24c9c9930e5921864308018a91730141488d52a913037c04c809b0e95521e6ae8c0906e62ee2a42c4df0d5a12543e054838e860bdc17a87c1290316242c58034a8ff1d0c3a080a126ed51f63bd86d6a8f703f42ab9474a8f3155424984dca8ef1ebc401547581360382a39c04f00a60d9a6d1c6751b4551c61cf846d27355196a32946f80aa171aa36c5070aa11026205840882a30544a2e546b8b8651a63d88806a8cf053c2f29466a8cb171ca3285c2a8cf171c2e184f528cb125426e5463a08e44f40e8922aa82b147406c80a0a39f062c1304d7f89ee13f424c4d738bce5052566d1cf159a35cc3128d7ea8c306f40e88ffea8bf06040bf8806a8bb17942e3440988120212a2dcd57098634aaa2cd45903aa07647ec5459a29e074482c5457a01a44140ef922aa8ab014402983f2a13f427c8b681ff2349514e8d5917303fe428aa28c023004a06d28e7d1cf0c7218a46eb51cf95d6188457f5141a282473c0e2904aa89f2d3c6a28241157d5136205814d07d9243e352877f0fd60a4436b487390e6243aa25c7b10b76201a470c99f11c1512628692baa88f071476e544589863e72a21c04100861f4c96e5441a33a43fc0e29006a87f0c343a5543d8b0a199c2ff4947933e251a89cc041007e0114821d139244a0744821543ba872402c0e291a0a87306f40e88ff69d673acc73681d11e1550de10e9320a8631f4ca18543590260b942298418a86723ac48a52f7a5ee1eb2a18c04100860e5ca18536d8efe1fac148936d068950c620383c4a85f0d2c1a88438a85b01c403a8382a857177c4014989931226bc4a24981933e2602a14c4631891509e463824ea84b1dec36a4879935a21e40335423963a116c597542192fe26bc4de541f82fe0212a0ec34d0559506e2de823692bf05dc34984ed12bd50660bb895ea82f2574450c9b3114150562f48084a827130c6775411931625aa4afc5db12be26b4a07c8c5049d4fa60c493e8934b26ec4d287aca81b09249f9d3f31149502e19a8bdc912f26d444b5409918a0942a03c04f00aa158aa02c10d0285)) (q (ReplayFast.packedGroup 6 0x1af425a5619811e03dc07056178f7a0fbab0ac1030175584e28d8614ac230b54146560f83e605a4aff8115111a22940a152b5808a4ad2b06c87b00ce229c49b8145002a1312b05c6c10971582624080dd0905581e2c385c2ac0b199c97156038b0a16046eb560187224beaaffc08d019557f62cb8134abf70f8c0b055f98b0a16046ec55f78cfa247c45555f5a902170aaf9c12d00694f3e27993ceabe3099413c55ef862e0a32af6c35101f60e0aaf5c84d1ab956d640d95b4886b0bac21a55adab5a3572ae5c39f2b9557a607f80c0abcf05f40b055e581f20392af1c1332bc3225c45155df8f121d2aaeec0910369576e13a92c6abb303dc06055d78fae11241cc882b0e6e10daaeac39f07d9574e161887aaae31f2cab855d1888653163e594c4ab171d64ac555cf910a226aae6c0790715572e23595c985e210e2296c5090a59571e3c18c32ab8b04ac2c8802d0369570e3e78802ab831dac225882aab7f0aa41f955bd82460572a60c407298156ee17292b6ab731dac41555b790a2356aadac39f0f8154462e59510ab671f4cace55b19092356aad7c27509361b3aad6c84d1a814d363c1934cab571e2426c86e0ab531cac21055a78f4a20f2a60c397298156963eb882aa57b1e3c95e55a38f9e201aad0c7dd134d567e22c82e525a956762038806ab371c7c4115599872e101c1e0559785ce0da2acac2e70e95564e2fb8648ab23130c2a9558f832a56362c185feab17129c35c558985160f1aac3c39929064d02ac2c2d30715560e21487c0ab03031c682557f90ae356aabec2411575558e1c884552ac555ee47a9579920e1002a65c7d9299554263e89508aaef1c9c2fe4c3d8f0630f2abac197037155ce3c092feaa3f1f44a8f55718eba208aab7c5cf0b6955b62e7859eaad71d74a635569827e130c2db5567971e21345c1556582f6056aab1c96f10de4f144e792d50e4a4bfaab0c28b0d911c863f3896910de269c4e7872125fd557e3f5955d8522243c9e1d3c307b1556e35287eb134d55661cc843299bb115466e53d18f0a4f429e0c2e3087e4f021a1c0c70f0a0d0aaabc87d136d4ea69d48246aaab21e44465553810601fc2fa546d818e1e14a365503aa0616d2a76c72929d955463a4832caa9f04fc3f693a6aa9b143406387850aa1552e1c8841aaa930b3c158554780f601fc12c554580f215f2aa1c193083555061cc83c2aa7f109c0db53838f820e949c1553da32a07cc864432186421d2aa9dc17d02b553ce2c094f2aa730a2ca9bc7670d9d54d603c85f4aa671124418553185c61072a97c7910e9554b62138482aa570e643e05529886e0bc4243552785d64d02a92c2810651548e0c48084a9331454a4c55218c5218020f2c8b503c9547e3808802aa3b1f04a8dc491096154663c3883ea7334e642da5517894e1d644b5951593021ad2a89c8030dc2172c25d85b2aa231ba440155098e025422a87c86f0bfd542637086e50e5e1e2c9c89509055554363c586e0aa1703f41b4550984ce1b22a83c48d09b52546253859f0a4e24fc4a8550583265292a81c95b0f5954063e285850b9e53aaa7fc645297153f62f387031005034617980d106d153ee9e5948ca9f30b4415554f784de0aaaa7ac4a91256019aa79c5cf0b6553c63b187d5105153be178836ca9db21bc3d654bb8ec652eaa75c4a728f953a604b80dea9cf1f3ca4994e58a0a201a9c5c5072715538ea6e8802a9c305fc0ad54dfa87200c426e54dd85ba1c3aa6dc2dd0e2553662868585130e26349c3894912b618142a981ff0b6d535e9c392baa9ab16cc4ab8968a9a70bc421854d188ba2464a4647fb8dda1feaa67c09701cd5336376941d8eb25072a3ec62128fa2672a65c28b078153264e493871339531e9a78822a98b1d7c41152b1894e17342c087cd2561530e431888aa9831f4c1e154bf828a52f64508868a9771f54363542580fe17944059425100d52e63b48828a96f025c07054b58e6a20a2a59c123036526d63f489cd1396262c4ab89b50b661ba42e5880aa9631e3c41f54af8f1e211a959c241256552b635a94ab8b3e254c4c154a98ed2190c41454a585ca5292a53c51b0c821832a52c44110464efc20e54a381fa0392a4ac50d292a4aeaa50c94712d5527e3b4882aa93b1da4417549b8b0a189c28485fca93318fc30654978e7a20faa4ac96b128e15429c5c80d05ca11049c554938f9e2012a48c2db0e1d523e2c194898a1a17f2a3ec59f28cf253c4b4546189ba00c40ad543d8246056aa1cc5c70b82162c0ad542f8b0e1832a12c7d10e1d507625386b4a80b1d5c41153e985ca10829ebc78d107d25164a289570b654f5607d80e4a7a30b844bf53cf891a137a9e6d2bf130d4f1e0ba9346933b14244ce486d8f0a21b2981c62926054ec640993d4a74b141c9e3534d901e4d329aac81126a94bee40692faa727013ca44537180d6519a9b2c6a526c94c162849304a6db11549e65329a8aa4f420dcc81303714ab640c92aca62700fc99452f9807e4c4a38dc71b25f14da6352936ca6af1fa49d8531d90324e92961c05525854b5640992d4a6231a94a3e52bd902e4e4a4ebc1d528c1275640d942e938f074ca1c49bb809250124dac6a5284926ce029941c935f0b649f449ad901e50f24d5c81327ad26a601d93ce93471de49b4429b85de0a6a4cfc45326ad) (q (ReplayFast.packedGroup 6 0x15a4900836b09660cdc3808c250ba230d2442c4e9244e13c491786db09ca13b4912848d108e1b7c8f986d1245a011402a806100ca136c2bd80fd0206042484e836b201a48040448337182a30e433b866b16420324616823502aa22340d5803511ae098c14a44a189ca128491484e909da489c912848d096a128491484ed244a139403c84e9244e376c9e7857d0a6e48ac2bd855b09b248b484e8681110a45ac11b820d0b5a2db2442c4a1245213a491384f1245e4f3c36f91f309da489436091e904ca1ac427280791bb615f429b922b0a7605ec882945711094f3ea838ddb094248a4276922509d2489c24684e5279e48b4258853b0a6e48ac34085c302f64414a2b859715c1573e90887f71a85541e250922909da48942749227091a1394258950722d6376c250922909da4894274922709e248bc03c807f09ca14dc91595cf030a15ec2ad922d213a08dc2d68681041a2db426c94252c55573e250922909da489429b922b2a0e45ac6ed84e9244e01e42729105021a165cae7909d0ab615eaa83c7bf1bb6128491484ed244a13a491384f1245e01e403084e502fe05ec2df8127279e541c36f85470ab60fac84e816303d258e42be561d812202ea6edc4a1245213b491284e9244e1234278922f00ca139425884b50ace1ac436084dd23d21b4436f91f304ca376c882817b030a45ac90883d1052e2354465827c9bb7128491484e9244e13c491784e509da489424684dd0dbe47cc1328537245614ec80681df110b165c031806504fa221409c4b6791a62322442c8d111391286b148187220a060403c84e5110a12845b3857c894312840c3818122d658a4b1d9105031a484403f84e50ace1a5c2f4960b245648b4389922509ce166c913855b0dbe427411b91f307e208341e88b268943587c4428187030245acb14963b0a8e5874882810d031a484403c807f00ca13948f484a11bb6159c34b85e924561c4c42096410b364894258802d0912123405e922705f609fc46480332c7d59066e58dcd109e3722b0fc885030e06048b596292c76441427286b12c3e2d9c25c9225094a128c6724b67a2d614ec29f92252456139c2cd92270ab648b484e82370d0608345b3561f80fe17a438a4ddb830e47a40c0916b2c5258ec03f806509ca12842f4961f245a1c4c46a85b11196489c13e86df04ca47ca250c885030e06048b596292c765874882807900fe1394b208ddb0972489467684a11a25376e272853b0a7e1c3c912922b1082166c6f48ddb10a63792b20c5eb0ffa15f429d85410d9d587e0c3818122d658a4b1d818d242201fc03284e50bd248b438985b10da2489c36f91f307a2099414b4885830e06048b596292c76151cb0e9105021a0634908807900fe1394806961f244e139c9128885096212e4b0580330d6247a424496412c7e16c4916563f925a58fcb1e86d109995906882806309ca225409994570d2e15f2b1ec06300b601644508861028a09941e5963cac7f018c032800f002209f4464892d114213340a286d107960f44b1ec2af23e52216882963b201a587c91384e7244a159c2f587fd1109587e2a3855b245a4274044961e910b159c291900d2c76441408684e50a7214dc414922b28ae58f491388850e1e210491685b10d063814703884b1c112216031806100ca2212b1ec48d279e1c0425a563b8a8e0184272922f266613bc2ad9225245a4274246820d096258e6291853b0a6e4034a2b96378112032c0569635a7da222aae7d10500c60184291853b201a515c04481352b9e02b2b14d61d031a48440c0916b09ca58a491284ef09ce48bc91384e10db61b7c8f983f107a2061c88280790af61a5c2f4922b108e166c63b8c79109e31d2b14c07909ca15dc0c0916b030e441408680630a6e14eca2b96292c67220c44c8132ac53061cb0e85370a76515c80696290a4600b42729507244e06048b59105021a01e40318061015a022484e80e103d248b42d89631826657840a1562989ca5874a839333030245ac0c39105021a018c03080650962148c29b853b201a515c25a88858d621b048f481331136221446780ad001e09f2b0ec0790bc25874b14562d891a12c2b0ec5e50b5206048b58187220a043403f806300c2148cb1692252c3a14dc29d900d28ae58c4999855b245a4274106808913764f869f080acac63151c2d4806300ca1394b1587130e2a489c36886b10d8247a40998895113624b446784cd002e09f2b17c8d1115158762f080792c3958b62f085e500f201fc27284ef09ce48bc913857b2c571364389562989ca15f2b13c6832455589604480ccac47018c030820d1376229c44780cb010e022480696218a7e02ea591c547245a139434b853f0a6e403491284e7244e156c84e8089164601fc0c0818d030e45ac90891052c3e13642f287129647427491684e5164617b2b0fc06300c2083408680cb111a22940a083cb07a24c8c8f94b238112018c03085a90b7a45ac10680cb111a22940a189bb021604ec8824b1fa45a1a5c2bd807901fa042484e8b1f09c216f4421916b046e08345a88b3d0cbe2d1258fd201213a48b436f86db23e60dac42383370bda16f48b58237041a2c8458f865f1645026e07e85470136023c04b961d23461a5c9158611245a17e48d1900d2456073455948b1822a067c0a188a511615876272857aac37) (ReplayFast.packedGroup 6 0x28c13492290942018c030806509ca0b5c13f92250d82582c6ed80270066021414682fb01fa14dc2b8909d28ae17d404480ab0fde20044419579242109fe02c91e905ae010c1b784a109ce489c98f80fd213a09fc1de86db0dbe47cc1b5833717f2129460043bd84fe01648f482d709ca1c3a13fc2692452028c02d805923d20b5c250804309ce489c98f80fd213a0ef440092110fde139403180651e163c3435f827f0f8209ac433870110fe55e4446487f811209a4914806109ca0324b12854709c216f4916820d22d50ef62739227220a09a491484a109ca17c42fa88610d2e515c1de486786660cdc8f986df0559127e09487c0893b00a401280fd0ab6038c04283c90f160a8437143bd84d248a403185a90b7a48b48b5810d041a04d4af089ba84ff01543df84950b72521426d87010ada17ca02dc05923d212847858f0d00b604ea066c6970bd9016e1de811e80b3128424f910516ce0c04032827f019a127c882887f05a247cc132827911a22d64442922500c2016c02c808b015e1274251886702162d4a5b3c13b023a468a5acc27f0602033424f910510fe0b448f98265110623344d4488584fe0c04066849f220a21fc16891f304ca1284030806509ca04ec018811d0962468c13c852301162334442487f808212842728085004a04ea24fc0cd014604bc24f945710fe489458fc2692452139434b85370af921fe24f80a3025e515c13f826924521394273922710fe42742ad8b1e90ff033413f849f014604bca2b887f23e60994180833716b226a2442c883015d21fe13492290942139402982d1010a008489c84e7244e48b436f84df09ba16a42de85470ab645acb11909c893f0c040318061093e003c00996330155127e180849e90c309a4914859b0d2e48aa24fc06300c2019413c88d1113a221c099800d015509fe999922f09de4894246827509ca12d425887650fb21b22066c27504d248a425084e5019a48bc99984ef244a123425a84b10eca15c436487d10be90336066922501fa4274044807b0602018413f84a3015e220c43f88cd093e004c4d4427f819a489407e909d01120c04030805b00b2019413f827b16a62324466810b10c2220c24e80ae84ff2214066922501fa4274273922700f60c04032826304ca47cc36f82ad066609fc5acc08909ce489c05182692452018427288c9119a222444196250156151c58f9456910b033491280fd213a022403d830100c22214085801316b2233444180af09462d4a5acc07b019a489407e909d110a004c18089a8910b0224180806100ca2214055888310fe233413f849f89ce489c02d805909ca1ac424f886104ca47cc590c6df0e1d2216044806100ca221445488a311a24fb413f84a3015d221613492290942018c272813b023604748b591a3039a07fc91581430d2e1af62d485ec819b033404488848ba3047409d40cd819a0c0413492290942018c030806509ca12e429180af1106241c2b88b20819b01ec180806100ca1ac435e80cd0a4602bc44188cd04f6098c009801704ca47cc2b88269245212842728f0b1e1a17442f6916b0b762d62066c0cd110b03f484e40cd89ca1ac4258848d244e1244244803300621af403d8269245212840308f0b1e1a22148b58b5304ca47cc5ac922d0a962d9c2f887130b521b443e084cd07d22484155888d066603325b3c5df02be0fa43e04b598bea1c043e083e9055d2d4e18080a304d248a4250806300c20194272827b119623344828883015604eca2b8697164317d43f7880108024842442c6b106020194442827b1192128402d805909ca12c40188489027621840869104910b04f4061807b04d248a427282630026005c13291f30962123c2e8848d09221a5c2b69227245648b411b860d0a9608345ae8b590c422d4a2e8c26924521284031806509ca17b42fa85a90fde2004380963d24220abc48183cb07fd09a6031806100ca139427884e909da48bc9139225091a17448b5888501fa040c084909d201a4804044826909662d9c35886c10a8e47a491683010b5a0834065888d114a23340a1801304f509a64428103201a03f484e8109240201ec276922509d2489c24684f1245e13947858f0d0a4614c429c856909ba1b4436d86df0e9647cc1348b2104ca47a46edc6c1096909a617d830123d21b04134828c910b17448b584ed244a13a4913848d00aa13c491784a100c601942728f0b1e1a4ad416882d705ba0b6c8f991e92422480413283d12c5a148c29d85310a7240341808885213a156c26d84dd0b521b4436d82970e96236c04c88a901c207a40a3488580c2019419b8089110a0a4a5b3c4f1245e13b491284e9244e123427284b30d8247a4358806509ba15dc36886df020604248f9900d2402099419b8b668ba3174491584ed244a13942749227091a14dc25845d189d2489c02a84ed244a13c491784a100c213942e883c90a8e156c84e8ddb0a4614ec2b4900d256a022416882d705b647cc8f49201066e0c04b129635015d376e274922709da4894616c4e52c5925c644789708ba3185c2e5869f0ba12d9e180829516ce09ea590c06100ca0cdc0448295110b02bc9f688d48ba313a491384f1245e13b4912922d0d02015425088850ba24ad416e87052b9d174627492270ab6427426c84f1245e1b7c8f986db09da489424684e50212)))) (q (q (ReplayFast.packedGroup 6 0x3e747d185af1db13bf677e8fad03aa076475f8e7d2cef04740489376aceb1aa43559673810201fc38756718f5e20a2b37c739107d59b64b793c5083559ae2868600acd3140cb33c1090af559963ea8830acc71e3442353318fb24cc2662c6670caa3312661ccc30cb63332b30c72f0e6e0da2b2fc1810b7a057ab2ec48d096916fe2df87c0acb7230c44b8132acb30b3c15744318dbe200a17ac3a505ea10c2a7cc6e729f21b82b2bc6cf05ae1b1ab2ac15b273a057a257c765095e1b3ab29c76d065d4f863e293e0aca342948ba820b2459593e07c94e8847301440278238ac9306b49c09648ac9b591c21b564b8a2a18fc3085649835a591c21c53818f7e4e02b23c74905ea0bdc95656458b0a1812b0dc4a72c3557063e795c0aad71124ad2549ba936189cab553578d4a4d5ab21c17d02b959063c68388ac7f1f3ca54563d82fe05829c0c6150a424e02b1dc5870b8158e61409506ac6b13642e0540990f25022b19c767065958b628a92c0ac5705642e3562982561642b13c99111b9588e4bf8994aa3b546c258848d0b811c1e4018707100e1aa41d883a92a3a1b3ab0fc98112d5586e35a85272c1725044c152d7897213fc96b55cf8e022022ae6c9470a99561e40b9579872e1f02ab0c26705554b4e23192d2aa0f0e6496e83c1030a04eaa7bc28b0ece0ca29f0c6f70d694f3e083825ea6df0cc4196828105da00d2999c407267d4cc63b39560a45f206cac34901921e0a444c7890107b5489e38294f70dcd44e689c818102ba4fe42dd83e71e1548960ae847b02bd47ee2b9857d01fa158a89cc125024e3c2a786c69d04b13c2e3fe87c0992700bc014814b2be9320608f8a5898ef057c616c127024a1f025b3c08f01ee4c3c05d961901be2d6628887910a81224e262893711252d4e3c583649647166409bc10d026d2c7e1d282f5086d14c609983f91216227209ac4e7091604d429884a894b3060c09d4a558da60a52525c4b509621d948fd4a4783a202c250ac5030af9283e08781bd026924ae3ec86ce91e724dc45548c98a061404041808108221f4c401489f821215f2442c1030af521fe03f95cc90cf0504009829290c3062413046c587160b6416d880a8d7f087c42145558f1e11f442345418eda5652298c92b113d1496041807b0af5133637584aa894304141c5807f04c1122607f91ce87e304242bd838781060e2a13fc39707d509ee0ac936f273509a63c582a90dc502f63b5882e813714d42a0874a80b305cc08685af0289009e02e805f0ff20ff2010c0592402042402c920104d248a425084e5004e489427784e7245e489c16d931f007e026c010857b0ab2156c2aa8b230a8a1cdc998876d0dbe0db41c3402181361284013922509ce489c277922f00b2480416d931f008244140108269245213942b3886109b6137491685b91082526452c8a4b0cd6295204dc4a1004e4894273922709de48bc02c920105b64c7c0209105007e4034134922909ca15f434b8861245614945234027808a016490084a109ca2c7c04d82db263e0214913805323e613941349229004e586c028916b245612842588539017a17d4414880107e248441e88a0d00a601441fa83d107e2283c3178a14817b013c84e805122d6159c91682370a9608344f8409b963e48ac0228059240209a491484a109ca48bc9998055091a021416682d305b247cc9088c2d0a6214e425a86bf0d9216f42dc87d10faa18348b583f107a21fd463b8c930c463202032c55b01c5016613f922700b2403427392250a76040c272809b00ca15da04dc27f244e016480684e7244a14ec081809b007e09a491484a109ca12e425885ed0be2009c3848d7280cb151c13f922700b2403427392250a76040c04d84a100c6018403284e50b521b1402892b505a20b5c16e91f323d2484413284b909621ac40168489017a0bec421827b1192232c496890511e613341bc837d06660cdc148909d07fe037c427815918d11b162728059201a09fc91384e7244a14eca8d85c884ff0164806810304fd12760948091085206ea1dec98b132909fe02c900d0136128401f931f05a247cc134922904fe16f48b582dd24220f441f883bd10863194634884f18c50ef602c900d0136128401f931f05a247cc134922904fe16f48b582dd24220f4427283f1245a177c2be853f2c4e317a13fc27f00b2403404d803f06de09a491484a109ca17b427084df005a125424981030d2e159c2ac855b263e48ac30680bd213a0b44acb91f3066e2ff45fc862117e909fe02c900d013600fc13492290942139413f83bd0be109fe02c900d093a026c36f91f30db61b4427284a104d248a401f806300ca16a42de85b909b248b4423916b02064c7c16b82dd23d2484413283d1052e236c4548577028e52640f4961904fd127604d803f04d248a425084e50bea0ef63828103263d09fe8f9836f213a0dac19b8c0b17fa19ac5fb409b89ca48bc99984ef244a14ecb16405b9132223202cc269245212842728f0b1e1a028c02c91e90086016c882827f245e4ccc2778055244a123425a84b10d8a148c29b85312456515c35f85bd0b7248b4306916b0f8258ec13583bd213a127401a80970136468c2fc8ad2877b018404493e107791afe2f6856709b50ef6134922900c616a42de922d22d60434106814284ff016c02c91e90086) (q (ReplayFast.packedGroup 6 0x11ecb3157cb89fa5a32a9cc7d92a7151e627a9478a693099c9a443c989e60f2299bc043266d5f263c880dd06d95f1e1718457083142de0f981f7216d14e61ce8538a24f0744893554d8cda5532be2c1970c015f0e3358600af834f2c20f57bf8af220f2bdec5050be925b616c896caf770b4c18b838caf670614bd9576589625d9425a57b982060302bdbc5010be15ed63b48830af670ee4b9557b18b5e04540a2560d811e58643c880de800f01342d78003ac1a001c00188a702895ebe3e886c8af5b177c2e355fd821e05cc0e495fc82f30b240bc8878af57040457557a981f653a2bd3c73f0e92158abd2c10704c1220644082508663040c19857a39186091abccc69d2f315e860c3801d02755e7e397873f06515e7616d979b82120e3247bc8f7118d2b7e30e8af715be18bc57f5799820e473a97ec2db25f95e5e04f809d0e955e56083857c8d871b6c2ac84dc8a730e6c01a44b38a721b0c2595793a55a06bc01a46278eba14243138526a7c705f49f1552b903654aabc8c72b0e4a5732bc7c5070a4d5e363e794feaf17171ca2585c0af131ab435587bb0b825e1e27a84dc9b4b36945b98b630cca2dfa6d2d7871b4a19b470057878ce619a46d7436b8306095a1b1c36b0e7e0d8abc2c70104d159963b19664af074d043eb97818e6e20c2969d2d3117e274497f54d38b1e183245ec39f29a5085645e8214aeff03e4a5b48bd917a273abbec183027617440908612aef700b4018858d0366184abb9c0ff15d70244987461daee6186430f861d15d5373e57b8dcf0c763872bbcc2ed01415dde26186ed26c95dd610f8610aee75dcc582862315c15dce31586251bbd5dc60bf83e302b55dbe43d89610bb55db62fc8aecaed75d0c0a0576781125d9abb4c07f00f60982bb3c0eb01595d963b286c8aec70c443a5576180fe01ec12b575f84ca0a4abaec09b01750076012801d030e5d6e2808084ad435a84056575989ea156c26d575790f6231c12456218206588224fc12b093d0cc629f961c864f0c9c39b8330924f23cc26444ad8b32122c02c89270959596eb2d8248aeab06342085753838a5d1aba8c4ff09695d3e0c688010a0a17c2ba6c0ff01755d2e07f930eae93123427984b0ae8f022c056540d82d207aca068142ae8b0b740425743921622a2ba0c7350ac55cfe044973d81d6032ab9dcc2d02b95ce61f387c0ae6f023c07b80baae6b122c2d884c4a63f046c116815c87bb0f743e049fd85ae4c7a4fdc9fd13f60212b99c5010d3a17cab98c11d2df55cbe00e802501095cb600d802301095c8eb91813aae57047c09d43b7876e0eac3e057298a02041c2ba5727934a261c36c5725801a02b2b91c7d3023d5c86026848b29e95c7e16e8710ae3b07dcb4b571b8ada35cab8cc7890dc5283e2b385ea812b05bc5074093812602543a54ddb89fe376ab8bc1ff066e0322b8ac1ff2bfd5c4e1108b66ae23122c36984c6ae1f08aca7455bd830256f2b86c0f7261d5c2e01f80ff0109155e2ab855d0e952b36273848b098a12a4491892e958f11ec23e82aa817b113405e4ac3959a2b0cb85863b0c6e2b1ab85cac315be18f46b64ac38c56188c3138ac28abf157c2b0874a86ab0d2c1aa874aae1316bc0a15707860202bab6ec2bb2db95c1648583f8ae0700ec0b6804909e2574ab80c12327f15bfe16083cf07f15bf601680e2adf7061c09d52f380fa4bcab7cc02b01bd5bde15b826504f9001e498887b000e1312a07c0f5281d4bf608492fcadeb0d3c156802b01c55bce04680c8938f271c7e281c11f9d5bc63b587af2ddf113441556d5adaa075c0e08e5eaddb0ca4197810101755bae35b897992f2261a523c0f1148d5ba669e86eb1a7d5b9e7d286891f5d5b9604b9376ac1f03b4b0756e380a2014cb0b56e19942115c62f4de38de2378ab6fc167021a0502b6ec3cd07f15b6e3788d48adb3004c13c56d781ee023c06f56d59dd206fc73556d381e25b4604580aaad9f061c2fa56cd82f6046c09d56cb807a00ec7934eb19d62074c0e08ea29d633ac40de8ee8ad9300e401e8eb4ad835b0473581d11d615b060e996c0ad8f0f84acb56c5804601a405d56c3811e038ab60c1d71cb55afe4538142ad7b3c3c0de8ef09b2335a42538d90ad7725fc48a841ead731aa435596b78a0653727a3cf471ebe0cdc75056b59f52070c77c56b382fa5ac611182569bd717e476a48b5916a245a6f3cde70dd637aab57c143282e1762b56c69b10515aae6ad8d4d2d531bac6aa56a78d521aac68c8d130dda3452584c6f10dee2c22b52caab155e129c55b56a391120322b50c88104915a7e35486ab1c6138ce27d968c9c6338cc71886f71c6938ce37686f11c655a7601480baad37156c26e56998d663c3ab4bc1690285249e49388a6ad2b187c68756938f76170a7b5d6930fe61fd47b556939ee61fdc7d2557daafa2d2ab48c72b0c0552b63ac84a729595a3e2c285fead1b1aa435684b4acef0104b3b568b8f7a1aac35783ed07de11dc1564b0f961a2c4c3758b0e95c71aa43558ae715ca1bac571568989f6040c29d857cad0f1aa4355806f00da1c3ab42d6851ce6074475c568583aa076472d4efd9f5a070c77e540f90f2503ab41c2ad07dd4f963d7850327c95a063388b5eacff06ac0d39376acfb19dc6cd567b8a7e59e6081857ca80320cca0194009f47) (ReplayFast.packedGroup 6 0x14c02a86e6b1831d2419558bf8526236646c88a6ac031f84b0058bd8c4619b4a4758878c4618ec57d56a18b06621a3eec26707dd1b5e3b986f10fba1b5a365c7670d954fd606593f50491022e04580f1037e5a82af1d5e30281596e087816f2cb562ee0cc9854b1231a94c48569d80f25a72bf8c3a12fe162e628d8610b16f0a8c13f55998fa65662adfc4772b7d62d6b05852c8f5b167c4a987acb1671a943be897eb1634f2c20e58af8b0e1f02296c6210a590e8e1d18034aadb1604ab658ad8f22146c3a553e1894e4f82c55c091037562a60cb9840a43b0aa41f75131a43a074489858a7843e095ac52c49b025e1692c51c49f03756286040807f0e295f06be09840b13f06f48e2589d9226626e3018727134d626631c902cb12b160c0cb9894b12f065c5bf5895b1166102c49c1c50b4962463f489a691d30d0447486d69373592ca4c81ab034e26e2bf2c39b2fc9623e2c1877905ca204c3a9984130ea1e843d4988ab11b1e1c371588b902625a44b789a7278a1ca421058418c426102c44c5830c4a621e2868602b0eb18842849874b10b491c853820d22ed5f9617497e4b1071244c3d448f8d521d9ca9c848f30f52bfe17782a504e51b260c9819915fd13fe49584ff0d9162060168031036561fe24884feaadf1f7cab7587d8ade12d2c3dd539266213fe27f84b0ab131f64ac458798f5225fac3bc6210d710c260548761061161d69b09840a377446c8dd81c5204961ce899903d03a2487ac38d20b233a080c8b2586f8ec225fac36c2d9070561ae8b8820d214161a684d9169041a4882c33c1232ee161960ee81df243d618e8519173041a490ac30d0b7231241ee0fd907aa16f07dc0f990baa0f341e485b5183850a0efa85bd21722ce083484c5079a16e460c0fd9078b0bf616c0ee985da1a6442c1069062b0b7404c7dc820d1fbd61660c285d0b0af0bac1cc8447086d549e2239526b0ab160c33698538a1a1812c28c66d1339613e0fd9076b09b591c9c08436b097183c30887bf0e9210dac24ce531c9b39143768e4cb08f1bdc727584588721cfc4235843a24247040e2902c8d731f3425386b93083160cc1e5035a38a48540df9034b07f074c0eb8fdab07b1424301583b812602eac1cc1d303ae3f32b76d6ed01220cbac14c62130511ae6b0f86b8891f123c3a5583782020302c1ac2d9082160ae27e84b4b0531f343a786f70b06129c28486b52c3e180abc0d781086d518ec14982b03aa518ac19c7010dc560c61418034aa530a0c13948bd88d622f29bec02d26f910cea948432afef11c4bfb582f8c7202a481644f38fa21c04a8486c90d9a13cc2468765096160b603e808104ad518ec1581c92339515ea31945703aa07647e8582ba1d6070c87f5829a41244840de91c0b04f44a48e281c52069609602a84d70069608e16782acb0431cf430a581fa6c2180ac0ec10315d5606e0c0815cb03342d42a59274b02f041412b581585b60e32721c6f11c854ee603e93b89b0318e43128d809c5b160c3014e1980a2013c11b4497892e16426e1ce2d1b86199470c581381524d52c08c365276e0db299ed33d27f21722b2bd6570e261b1ac07d391055960363aa8308a9b31df426194d90db1602e03f82cf02760f12c04c0fb0719601eb239381087160164c586d8b0070bc423884388e5b1424396897f278a25ac9825801812202fabdac6452f695ffe1cc97ff023a4b74b0883c2afff0e64a83828d00fe0b5409d83c2affb0b941c897fb85220f641a097f991d623faa92c2e92a495fde1789340ac9b06b4b2657f5a99e039c04c8436afe7046c0ae57f185de0a8c13957ef8eae1f2435b57ed8a2a18429c2c7bf073a4e1430a57eb8c1e18442c797e98a4200d2bf3c58d0a3e1832bf2c28104e54c362b8930cafc70bac1944b1fafb62c7ab5dc2e50efe204cb5d57e18dda243abefc25d04d213e426d42158f0619dc063821510795f762c39498afb700ac01781b4a63b20bc39a931cafb3203c3c182e508b625fc48a896b08421eac301562786e60b84b138308afaf00ac17496eca75f1dac17593aeadd71d3c37596eb2fa94f0e3f5829127865f56375890e9bc71bdc6f157278d4a5c9a001c0490005001e2748006ae0b0b04b82572189ce5c82be9c4f50af514c60b88530a9b319b4a6c4721901e1c82a41c81b29054ace31992b2a90b0154a4253a58ea64e929aac50926a95c5e03c85d082f313c40bc540d822a5032b7fc1692dfd12b627484aca5a70234b8b4cc58cea4b4a661ccc51985324e0398c9292031fac48054d18cde5342a3ec58328f953ae3e694eaa84b0204a1257c787225f1abe8c78729f15ec60b697b0af7705c409c53e380a24f8ab83c0f32e0d5c462779710ae1305b4b84577b8a3e5deab7ac0fb2de958de0759636964705b45914a55857a2952af5c8532bd5558e3379562a8db1984a36578382025eea361c4f90d8512ce27d84b2ae671124bc1572983165cca98fc17b263d5b4e34e9728abe30adcaf853e18e9e4f82b51c1bf2da509fe203827ea6af1df49ab562581d65892ae8c63b2ba157be16995eeabf705fcafd55738cee55ca988c7e3262126ee0b389ba93670b344d9499f9026267a4c2c2d913090dee077837b2d4623c2b06c0f72c195c36047970caac30b2cab057cf83061742b2ec4f32cb95b0e07b96c2af9b))) (q (ReplayFast.packedGroup 6 0x32841c8991f08a2580423e8bff2a320b9469f8419122a262c2bc8d4091fb23f4650839110261f84c8f84510f8e4c0469e86a3156a603469785830c4a64cac06c8fd260234f4c5d991f2c0211f4a4ed49d17fe546467589791a7d5806c5d84ff325138d6172843d01520dcc20c8873301923f6c5d8ca1323e114427f87c71a8a2ad431d84412c02631c2c18d211a5e64dc47e4c338c4a622cc4e993091fb0e44cad9519032230cc4cf89151226262c47e99631c6a215471b55958f225652cb9c6ab315d6566cac8828a7bf0b941c887e10f8e16044d38913133e10640e781c727bd5a461c8842092f35f844bc93e0860f0e444088199060e6274b485971b2de10629e0c43f278265be9df8822b2db1ba4372593daba20654c9e89b6986730cc61b596b87320f1c08e95068e4319bc39085feb26b134c24c587b8a065c7a26bc39b270a135c97752c5aa7261ec998828b258a00b403d82db326965a621e97c6b2cf0a4448988fd07b155de01781b28daf161c36b92cc98672154619424d937a26dc4d389652aed092e125805d049965966168162b00b60144ac595b8b0e1854cad81a2b2c71f84cb1491992321082cb1c291121e1fd41ec59618de2657e4cf93ef121d656e28a864eb2a318ec22098c6b28f05fc0af594585ca651ac99c197134e622c4899690b263065cb48d6910841647e42198bab233204c1719634b0df1454321942eac6b141cc3754cd8a364bc29f0c7c729991b5e26c96352e0217222bcc2910dad0c1e22a83910332622a17fc2ff060e25fa27fc4ff156a18949f0858319426464228846b08da65145ff8b451a8e1e0c33781950fb615e441e5919a7c23284ca1934188924d0439b956aa45f1f5c224922eb0f3269c43787270c055d5ebcb81baa7c362ec9f0975709fd4f869f09879317765446a3587989fe2ad431281970d462044b318d4119fe1d3cb5087770a1a25ac4bf82e5257a2ffa9f0c7c7328613fcca88397156a34f46a393e12eaf11e423d8bff31762d129f0c7630c4a065c2c188112cc6350467f96a10eee14344b5896912de253c9e28941175e1134bab4941887a0b8c3aa987889ff650c3eb894109fe34bc6a08ab51a4216042e794a919d618e49f049419a82213c4a0531ba66e0fba4a0cd4109fe1bdc3588d2f32861fbc6a392bd17fe161c1cb87d7323e64c498d8baf070a1c2c1b98f5e91c70244ba644ff89fe34f4ca18d2f017a1134321993289ff13fcca18d3d19421d8cab544ff9a7a350427f884f1a8d13fe5d78ab5087a0b8c3548d2f328635043aa87630faa64642c6995b19d613fc31c80a904ea0c2c471894126ea65769eb8cfeb2b734bca549942acfb1da4b3e59598f621832cabc9c9107965562c395b4b2a75e5c0d953df8f8e16042e7887d27bd15e62bc85fea8cf168ca3385fcb2a3213c6a0594f8fae20b2c5dd3d719fe62ecca6c96b3297251caa65943b286351285cc1fb217165269b096a0b28f1e142838990b28b11bc6505941b19225aa4e1c1990c464adc48b93c510de270cca0594390aa3502c64c50d31916506411871d1c5964fe39f832cafd35f9cbf4860c8db31dec36c4b6d8cce2db2c89c7d932260f12c9ec9652b1964ee3a7897eadeb0b34b7a56bb8d4a5aeaaddc4592b7564e62c392deb26f1554c9443a387420e8ac9ac0bb064d64ce1cb987b29965624018840502755bbe3eb876b2ddd64c6b789918b25f210c41f8427325b1cf4960592b835a068ac94c843324f4cb441f49aba77e26aaa55d831295564961d787c0b247525ca1759218b0e20642e1822931e363c4960591f9032161cc8d591d808601041e3591b8fae55e2c8cc7d72b0d5fce0bd97f2b22f13643c494f8a71b1a943bf8291271964563b39756b2270a2414182aca5d711dc97559118cea37e23f8c6a3122a244c4c089a70fe21ad2a4ec6432939643e0d69802ad030a4436c567d8c8620c24d2c813259226926dacdb50cea5a026dad67d16d9369e2bc948896bf2d7c6da86770cde369a6dace1f0cda36d25afcb8516ea19ac5af590d811203ac057590b89f2171a1c1c2cd070564260d881af26ed0e1e03e8386b20f205c3c79326b20b11ec42159038ed255aac80c7d729514ec60cb93b0b1ff4b24c73584588ea06b4c2249a5b1ce269225cc4fb097163f623d8846b1f70664c2055e3821a059caf158a3af2e628ac7cc1dd1fe163de24d9538b1eb04f42da58938c32624aacac76b2de25652c79c4fd097126664cc978eb14b1f543b186ceb063011402186cea95760c427f53e18f8e129ca5593e0b127194ca4754eb8b0653aab2dc069006955be0de965aa2771604ab75045a08a48a40e8913aab431a94ad05757851624acc5295888baf26dc4b298410b0626f44a789bf127e624a2eac5d50bae5d5ac49d8930a5961f6c3e8544b1e34e14c77c7410f81631e1c887cb318d63b6278976eb1d706b4b255879b0f2107a9c2c39b270963a629c87c0b1231f2c40685813121639e39487a90831631e2c098c6b1cb06640c98b00ac0f177cb0358e38cca5122c70d6cd2665637e3e98407101163761cc8438b1b71acc25558d98c465632716c6231c59635e311863b160163560e29010b1a7129c94758d1894e5e3ac67c399300563363d98808b197141c4bf538b8eba1e149c558c98f0a25fac63c7ed25f563160cb96a0b187) (q (ReplayFast.packedGroup 6 0x104c1e5843b087a2ee49628d4f12f2659ec9b8c08b0f30e44cb39434ab431904619949732b153b62538d50a6bf10f46b292bbadde2eea38dc3071852106c3f083911026359467b8ac10e3218e427f864129e2354438d85810fae20a439a942f1a590c1e95d830710aa34d295dc3910fc2106c3e38c29060e4aec2c1881d15862154cce855530f14aee5608cf7088253b2619c72f107d0c1ecc48307257630a44098c330f4e34d4674875327ae52c441f8cfd17fa1dc428382e526be50d2619d98918660c1c95d87c70722204c69a99871686550c48995a12a3234cacc3c30725761f1c3f08391102654642aa8d33330e2ff2cc4cc33060e10f469c96ef175930ce559830787221f84cc48c3308a61f1c2c18625060e6694a7692bb18522cec2aa8bf4b3136624cd292bb0fc21f1c2c18621060e669aaadd55b10ed669e3e3839110262a14a8c8555153650d448995a11571669621d858325761f1c3f0839110266694310871b334e30ccc54843d08a225a442095a11aae5bbc5d959a7956e4c0455f59a59852662421e8ba518525bbc67a598998522aaaa76c5831026065cc5494ed2f814aee95d8c2908360e4469d8d6519ee5bbc560819733122eea95dcc2908361f841c88813087634ec6b28cf70b0618849808d510e371f1c35187ad094e1d6438d471990b6357a126c5830c46093441187190e3a269c4b492bab343216c6ae4e1390b62aea614cc291c25662e12081930cc2267c98593069c27662ccd088fd10ae384acd0d98b3342106ccd28ac11a762d4431d84412fba1154c638d2cb34b1f1c20d87e10b06188c1838b50b3436684cc5c413079664a2614cc2910ae215427f93df0aaa662c69a8abb180a5f7431d844108a6668ec638d26b317155442a98798fc20e4455d998b18091ca64b4896f134e4f14394841ea7bf215420d8d5e98534f7c61488fd10b6357447e885b0fae6404b778769105610ec69a885b0fc20e442c187c710262aec5da8c33032e0b8c228841f1082244cad08d52a7bf30a4709c41b1c263594c808d3a9c2723f430c85830f8e106c3f083911026359456087d72dde1da44158197177610ec171897d122661e448b4c29b3421554cc993df2a321f1c4098d392fba52642bf8c291086114455f8c091c26355a9efd5190bee4f7acd0d99308363592ccfc29110d94f7e3e387e11aba355c37893deb33b2d2c1838d34a7831d7c9e053df8722204c69c8c091aae160c1de4e138d4a4f7a708c6250c7233a2614c7e10722204c7088c29330e384a579cdff0c4a2bcaccdc7d7297166664cf8c46b32f18643188ab2b32b34e43128abeb31b0204cc659938fae53fac18d8310c7618dc555583199ea18e455f52b38ec660c245ac1932a8622d4959599180f215d2a9ac07d2a69663e06e92f09333141c4cc55db85c610f4aed598d80f215daaa1c39108aa550acc5c4531865662617197c0b30f1bc41de430788aa0c1aa1ac391286966166a886f71abd58c60869630979f5bbc5e74bd1adde2f42cc1ccfd0caa33facc0c74932ed6576018813aab534b249c395a8ac6b1e04b1a532790321aac3c59326ad5f05b4b5758cb83a64382ad4d5a90c09626e3ae98caafaf1a8c3ac9594ab5f1cf42a2559590261e0c172897ea9930a04beb52c7ab5e4b1a711c81305c61d544bf4c33832e30ca6e9cdd303c6076c8064dd3a456075c8234da7902a5652619c8130f8e160c619441b909e212420d8d5c9adf532441e4afbb26619ac6d3441b8836213c3f8cabb087a5bbc5da441b88364c0442788510fae20ac416874d0ed61da430b8d41176a190442797c7122e21bc3f88dd315ce65746b747f1af8e213c1c888130f8e388c57d8b0b1592160c3f84e238f8e5f1c48b886f12261f841c8881331365f1c48a893f109e35ec71184a7015214ba98ec641263965de3c89976b2ff30244878d5693a34f144e8891710de1614333883d0e461812cbecd39032e2afacbdc0a90ec214aacbcc6f126ad65de06e83668837213c20d8d16b2bb18a40cb850932ba1e9c301595d832e0b8c40985090ec21cb441b8600b2af622c3015895832e60f6314983c8837106c4249515909e35724cac56719e91c6e4ca87f32a29106e20d87c708ae1f841c88851109e13fc69a87d729fe2aecc4a8cf08837655c21d84570fc20e443e3881310a2213c27f94a70c8262e43d8857f29e20644a54871b1a96106c67887f1894e1fc2cabd95d0f8e10ec22b87e10722213c6828d350b06655a4d2c9a51391657621d844d32ba1904427990129e234146a58bb519e21e0435197c732322452c4dc583032e626acbac1912969658e26c85c8b2bb214447e4e27909e389acabc9a50f0219accab58c58c4a6312c99c7810cd620f2a5ac60f0c221ec4a5a59318f0219c441e592d85ce0d9ac8fd8bb031a1a7a0f2c1e5122d62eebdb869e877b1a941de890eb13b262c48747ad8d46129c3d646a78c7618dc56443938d4e0e4c43e563385d658ca26bc587103265cc26b85c0b01b05ec0af5517818e19dc85f44ff89fe23f462f550585c20dcc184549d8c76541247ec8fd32861124c5d995d293a34bcca193011a7a647c47e98bb08ea2d143e3866d301a33aca7598510fe6545aa4ed943260234f447e991f317611cca4e580d91fa640cca15601b25a20faa55c7d9295523f647e843b3176) (ReplayFast.packedGroup 6 0x44c63c484d932c6089c2b1503ba26240eaad3c7d71ab932d622d8461189131c6638841b1969557628a92ef2581540e2e984fe9c7b0bf43eb8e3d2a2951b64ce94eb12d61fcc4c08c28a8431d6c9e8538b99ea5f7469552f7a6f220f28c7c5072fad394e3eb8d1a9be3213c6f84e3d90920bf2712d60b31a1385e22c841c9bdf0b8495f4dc188ba10726c2c0a92095310e2538998987f0b94c644c35894e463a617d4490c46531a60fd88b0c092f6632b91ac8b4b160c25386210b492e2ea4c961d0c292cde3d885c892ff203c3c0850712fe24544e695a708312c6e09e828f162b60142db4b13901e0e4497b935a96071bac5c547d3894e4a8217ecb1505fa1f4c54fc84b1ab5153e3f38afa85fb1f4c17e8d0727ae5082287c5810b9a153a17ec50f0fa62d343e98d5b162a216417e8b15153e2c0c3e987b11a32350ca4c99b71a6d2a7e54f94210fa64e8c6544b038fa6301a54fd4210a1e104cc9487d31a321f6458a8a9f08b20b945898757101a1a8c3e1949d16066504c5e4b0385fa1f4c3d88b0329322bf2581c7d316052a7e58987d9162a1d5c17e94210fa61f0c3d88b1b153e4af461a9499185d2a7e31198bd10de270495e882308822a7a58dc7d3257a307a589cb150fa62c4c42c8dee96272c543ec87570fa61f0c58d8859187e1164a4e8b1296374af4a104b158fa61f5c6b0454f90260e4409f87ed2a050bf6a1087d30fae0bf42a794b11885153e3eb87d305fa1f642878b9128421ec42a793d71b81153e72987791bea362c253874f0a0e031c2eb8e2b162a51b42a8854f1c7a19cc25d8e170b821a5cc914b15928624ecbc786391629175eca6985085fb0bf42eb4acb8c7a4e2a313c1090aed175e3e98d1885fb1f4c17e86370c762b2a17ed42127ae189c2eb87d90eae1f4c17e8dab1afa129cbc7893d12ea30a437595191c490bf6a1086270fb21f4c3e187b1107e5464397873f0e7a1dc430a8b1b19e61d5c40686a3094e5e3c4cc893d127e25d44df8d851852208c13a86eb08760bf4b768bd896371f4ccdc46278fa6356a2ebd4210a1e1f643ab87d30f86189ccdd8b57094e557454881910c46065c2eb8b372ba2615c58d462792d624fc3138cf2b3771f4cc5e99b9a7ae341acdbc7790cda031ca4a555db08225ac49f8626a8431f4c6b148b18c6e30a4a1088228a1f1f4c6b181e90fb21a8c3e987d70f8615549eb939f1086546441f990508a21dc468c8d5b1ac2301c6838ca91aaa31943a7880d05ca1bac1c887eb2faa0a44aae83bd1202261c43685830b0205ac95f899f286a143c22088b0b36b21646a154f989aa53e2313c4a70c4d66be964886b2b3610724d5d5d1032626aac9ec62332791f663e987d9335e3532cd9c4f905ae1c52cd8c5150c2966becd787d910aa352a722c84f1c895efe33397bf135966be3eb87d91a9d379e3bb87791831378e6f18de6b35b346c557862b1a1d6656cca863b0c462acacd5c6f10dd63922cd4d4a3210d669e4ce896b127e142425387590a4d52ce04b94b2b34b13dc26f59a3812e06caccec10507195d162819744aeb718a4bad58138a36663abadc761302558ae3159930a7370374978856b09bd4bae17793ee853f09b41f7427b82b21e4406e847725d608dc083827b05460a7c9cd95f52c56170c04e84cf0f7e0da44d783eca737062cbad427b88ee09ec9cd97c909a60bcc1d15989805600bc0dd4553928e154a433c8a511ae219acb3c089019162d63e0849f0c1206eab3ecc2d02b559963e7882893631ffc2dd87c08ff70c64bd546b99852129cc5a459f8d7266245228a43315a32b4c268d1d0d724b146b298ad195a6624b3286411a8e174c56087d72cfa33dc31c83990fc265ac13a99670f8e129c6c289831302254c4d8859f0b4e16040978d2d07864ebc1fa87fb1ab1599668e8ac10fae59f467b8639148a290cb3292af017a3544c0097ff1776129c01980a9096e412a35ccd3b158234743129989258a3594c568cad07321f5ccd1999d025e0f1c13a95d7260255ac0c88d510e9a1ae2ccec583333a2594cd259a3a58a3594c5699a3195966763e3894b0b4a640ccce59a5b0820644aeb59a3b20633dacceccf7094e659acc4d2c51aca62b42248caca79b4f344875987817e600417b8436b2e70a446ac5967a6023542a97c2f12a5d64c62c286652911646eae88d1cb1b7020413058ad860e106c68e566b8c3e194cb35589d8a1225fac32c8153235562e27798daa83b0744c3253ef903262b2969c0ef25a5324e0358c92a7bf1f94c9853af903265ca6c2c7cd2b151b663f186d898531f34a0e471b88964eba383c7d10e0d0c1e3e3871b10aa4f7c1838c290c7611049f79519072236143ae8823137a26dc976943517f6624460153ef8f1e211c22899a298531c6c42a8aba860f4f7c183871b10aa30a43e38843107e1a9c228873d258206446c2875d15761104cb7954a9b0b4f7c42184510e3652c4a8c885518522b246c28c0d08824fbaa2cd96f2a854f7e9ef871aa58b21546af48fd8eb263423f8d4592486442c0ef90128e371c6c96288fd10b635743f888fca7df1f849f747f190b6104c1e587f132521f842aa9519180a354c22993efa86a61e448a87f531394b16183871b2b42546420983cb1aba355c9629967286a4fbc2bc52c5860e1c6cad095191aae30a467a8abf0fde))))) (q (q (q (ReplayFast.packedGroup 6 0xe943e781a3073e142a1d2ca7f1502161c1d2839f05fa142a1d2cd5b0b3e318a0d1cb8f14fe2a042c38819034638ec3308dbf259a06bc0d89377074a1f020d1c587103219040d1942f0e824e0a1c9c58710320e4c260851b259a4e740d781b1105e198c5c6851b273a4b340d789f5036227dc9bb858710321b64adb482f94e229cc71c8ddd26ee13fc6ad86d98f9e56d451a87c08983161c1c984c1035a64ac682865f14e229ccce58e38898313045c1865f16c1130633186771b610e4e6ae86410726068ca1784270e6a20ba1c9c6412e650c2e65398450616357c1c984c10b0e1b644c8839f05fa54acc7786ad0d5e06bc0d88a370069264602880550b911b6617e86d9132256c251ad33d00aa0e924c8c5870c2a06bcb03945f2ca91b6617e85870e8254aa285d955321263ba260c4c12acd0e961d292e7267913066af86631a810e4e185984507250e561ca86750ce22d821cacb710cee367a1c9cd5f06e3349c33a8b4a861761146af8ca706e206b442688491ab628ec1c9846d08e228dc6028d411aa650849c0984d31d60c2cc9598b91a4e19c4682430b99e21d7421d8d170c6e1f2c41189bf11c220742238abb0d5633c421d8819176a02a417082fd2a560c2cbf0860704ea349c27986710ede577c682439394760e4a1b8c84d109220ec6ad8a3b06e20e4e51b964886e306b451d877b0fc61a9436881e9101a11b42388c63146e301451a8a391a82613414898eb087633c43ae9479273a184430a8d270c2e15fc68b867115761f2c4119857137e26f44db8bb511c223ac4c5989107260b8418486d9072a26441a383710982142ca6180caa8f3146c68286711a4e177ca3c963ab39b18e42538d84b08b210cc228475194d611665393d73089672ec269381104a63bac22d845169558e69bb881905fa1f042c69639006961164218d050ce6349c51d8a372c0210b40d781b126ee0bf4bf05805835a61143df9804842b119410a4a219442288c04253f583a202249fa556582365592ce4c8531ac5079621e80a903ca54c2bfcc67f0a8e15ca898d3b32ff20d1a36bc5870a3644c436b5343858a4d0a985d30b042554c621e9530a82350449b355218a1254821a2c8eb068d0cfe1a28725067d38f61408e3c86831dfc1a049d18fca2742ce3c75f0886208ace2c457318d670e31c80a9017e4162ce0c3eb04520fba81cc1d1207166fe0f690beb37b1e342b155a98cce16144e895a908422724cddc7251079614e2c29852b36f13d426f59b38fca19d441e53678fd24d9ac74c2fd10321d0429098e8b1df2064c778614b1e30bf440c858731e15f5e28397d7139966863f1883c8fb316342c787350fb161e63f59878b277147406c8562a86719b430052fb8d4664ea95bc2e5068650cc95b4e178f4e1e743d087a925f514be1728e168a5314bc38e85288e231aac35487108683114ca1a829128660d02ca6c2fd2ac20aac16783c0b2930b5c1465179860245e2ca2c965138a18042ff87230f4620f29b3c77d26cd62f63ce8822af87147c24c55898a1a5f0aa65c44730ae0e64ac49859299562be0488034afc32064c5757778466569e04b8236a7ff0bf4021804107894da6a0193fea277167c6344e5385fa0f04bd983c69c7b0a0c3eb47d98a421454a5547d7a66e1b9ccd986e28dfb18eca5242fda2760bf471e87d727ae342217ed13b05fa394c37e85cf0b024da471e87d90fae569cbbb8673169d5dde3be9776a2770bf489d885526d22d2cbf08e3d257a1f643ab8e530f86329cca28c04afc338f4bcfc46f108544ee71e93d705fa5e7c42a98bd329a341437e813f1ca638f417e87d90ce644ec4ac898b32924e8c602883f2fc21e1c6a959499ca6652417e594da6d22d2aca0d519169162f617e979f10aa318abcfce3d27ae4da472986fd0b020bf42e787d90fae2d3c68499410ce61e14bbb95a7aa32355a9b4ce531c7a0bf43eb939f320a608442a938a92f31bdc3768d528dfb1bf472982fd26d221544bc938bb292318a4bcce3d05fa394c9b4885709fe546442a994d0dfa1f643d8939f1696318c9c58d532fc225e44c38cf1270e5264c5e8d34a6d338f49eb994d06661bf417e87d90fae1f0cad386f71086546441f845133424e7c6338d09169e355c06396eb26d209d41b79487088e5e7acd0c2fd1ca61bf43eb9820b29b1bf471e82fd32822154a588c04b2930c1c65359419ca638f417e87d718124e8cc10ccab060e319a37ec6fd1c7a608423c82fd328238f423d846f05fa21543ec87571ca61f0c5a58ca7328b527455d594190aa30129c5c85513334f5c68246fd9c7a0bf472986fd09fe4f5cc10847908f611bc3ec86a30fae1ec46558b4f1812342440982e50f0a35743a78c3f1a7252649c584a73062266261fc813187d60864218e3c8dfb0bf442b9820894b129437e86b4b0430bf43eb99a0b00b608442356478c6a2b7a10cc2190c0930fe33681990a1a30fc48a896b260f567c3d5860491770664286930711764e1c96486050f564fa2a10c42f2c8d394e7298d16843325bc45f82189ca70bf442a8e529c7b0bf4c0288551c7a357a712c6a3284118b63ac8c290c5a3892c68c81332896326656988b88822b02a4ec459293961462869948a9e71f7ca79438381f60d3c1c158058fae38f46b2577f843a5dfab76c7591c4a30a2b05c6611b5d) (q (ReplayFast.packedGroup 6 0x390e7348e4317e61124b78843b1e061aa43558d591aa22eec5608cad1abe1fac1718391083224544c5937b051e0f447b98f0329ca1ce43a1836506ce120cb86822b045a089472e8ee7037e3b127b9cf63292539a6a7299e49c872fcc7818f651eea1124a7284811e0653947218ecd1cd1390e7818f731c86357a734d6f10e721d0c35486ab0d5e652438594e7292239a27bad6f1177539a6734970d06cd390ea498e429ec7672cc0a4ecd8d561abc749c2d1055d2fce79997411eea2fcca728f030f7a1d0c21b8f6331921aac3d793ff07820f0ccf3800932e52fce7818f633192539439c87bb0e861ef435587af33a23b349ff83c107860024ab2811b03d208a4111822d26ee3ba4c778f071d26665c043817501da0d9c0648bf3186222240cb99e99182091accbc7bd0d521abc3d793ff07820f0caf79996b3a33c0c7b194e50f7a1aac3d783d11e6e00241e058c980a2014cce857419e0653943a187bd0d521cc435586af0f5e0f041e199e52e826524b788d65319261441965741a9ca67947819740b3c73b2476d86d31da13b9e7718ec307a23b9acb9d56533a13ccea7286ab0d5e0ccc1598f330902678c79c4f33866665cc7999857070965ce35586af29ca0ccc1598a45148665cccf384871e713cce19994e50d56678c35594e50d5e0ccc1598f39090e67a421394e50d561abc19982b31e66615c78859e98e861ef435786ad086e06a40d28a45148600d2ce8cecd07a23cdabfec7eb0efe114cbfe59bd8102020c2084f11b37a357a781cf032d1a3c0ca7296b90f5e020404184fd10061042780cf111e021b4c78e59cf89de13c47c758d78d561abcb2c55b189ba3e32794cf8d0d663ca26fbd9e7300531e663c98ad1bed3c0eb5c86a90d5e3c0c1da82d5051a5bc4adb94ed28ee3474ad88f951d7e166c34b8facab631aac6ac8d5f0d5256c2a76cd5f339e351a7bec2d92f353cc62cc8ebe9e073cc4ce896b929ca1aa4355913b1aa235646af8d630dd651dc7be818d0766261475f8e7d31ae1aac6ac86a91aa21bac9a28f0315813cc6b5c94e50d521cc435587af1aa235646af86eb1e623d7c46498d71a8e21646b296f110522eecb3d94ecb1af539489d8d6328ee1aac6ac8d5f0d52354437587410f761cc43d786971052635c7d65699ad323c72cf3c1a503524ddacf2d13b1ac5678ecb98c0ab3a31ebc21d87bd0e6220ac3a1988b32d610dac45ccad31163592458c7cd11613d4ece88f52b2e765cc63459e182fe5cbcbb859df91925372ceeccad08a631a2cedd4e518d13d267a48ea383a206fc75159d985b61c42b45c86104c205f412d807f2d15675e1208b50b3ab4fb452358c9948a1d0c3de9677086e6322458c75711613c0e0e88f1c9dff398478183011dfd596e35786ad00e2596aa23cee11dca0c0472f4f49a88e3a92790c5050e2139a67a48f21060239a2a19c50d2865674e35586ad0b7a137a78fcf1f0d663ceace4c17d04ad64263de86ab0d5e0fb44d99616ad335a6477f54ed860239f26dec7730eee36f2a72d4ed29ca357c35487310f5e3544ce4874f080e6424b788bbb332620a467b86411a3a2b0405486b91a75674675585991e9953b6a728d5f1a8e101ccca54e58f7a1aa435587af29da1c2c40394e50a0a0fbc38782d72d9a0f12ce7c8591ac9635e3068d6531ae3472ce5c6a90d565a5603e9694a9db357c35487af1c96201472199951ac6351c7b594ff2f96347467b94ed1f29390e3558e42b3931aa43558d510dd63562cdecc0b06e62eea728c6511a75390e72186f70dd63942721c6a90d56390a725d7412b6d390e7218e4ab35b37346cb86651bb1665e08d947eb32b216cce459558d521abc18a82d3051964ae39c874308ee5a2c1108368b213358c42a8d64b0db095c1f5822307dd61464038505292161162a380e4adcb048cb7254e58d521aac3d7870b05a25392bf5c5050e1d5396a72870eae831ebc402569580f61c3ab2ad5352c8f14042bd44ff89fe350a727c5030e2139367268d5b10b266ac7274e4d90ae216c72655df8bbe570aadbcd651abe21546b155b18dd63542a8ac0f102de37d60e882469be3140c3894a9f90922a7a6f0cdf11be913fe27f8de094ff2144ab348ef94fe23bc2368843073e515491792c5a58a358454f8d62a58b545442492c4aa2b54546b2556789fe3442a61c5090a1a338aa5cc6a50efa6142a3cc10530d94f7628093dc9baf13d40424adfac8e187456f86311bad51c627f8d42a73b213455f5383b32a66b2973ce55155e5a546884e55b32e2ad43128d2e91bf237c4734e3b97fa0dcc5d6462d9a0a352c3168cf09b7f35044258d4491df23bc2aa8dbe9bdf212c51b48ef88da007ca3888ef059e0ab44208dbf873e29fc17e991d089228f45218849147d2e0e3b387012f5d29fe2368159266529ce1d187c094e32e840548aa494cf1ec44c84a398f9e1a5c4148a358e5e5d024fec587132127d628d99bc905f1e3428885628db31c0465245b38f0e630a2cfc7cf2971142ecdb998e89835f9c97797ea874b1d7c6f743938b0a261c4c6938712b664c434685b286e3329c655885519510c2e02189fc83476114653830b0346357c6ae8449072606b41b84393b09619041c9865b14ce29a4c26439394e229ccc2641a38b0e0e4c5408a7f1caa068c0d699cb3255068e53f8a810b0e) (ReplayFast.packedGroup 6 0x3b9c7bf825f1e9a04246458e6f052e3a5c116835101be00a40ad4c8b84be3d3416c817f1ec604bc3de86a90d5e57bc4c29314852f222c7738f7f1916097c7a6829709ca05fc7b198351e76012c01c80eb32ce07a40b085e31f1e05cca3f429782120b640bf805133c202140f48223045a00fc7878e971cde6144cb3425f8e721d0c1b7829706ce03f47b1817f1dce3dfc3a1873906de0a5c1b3822d02c2056c0148ec51e760ae4025803904be3c3c0b794e510e9097e0bf8f631dce3dfc3a1873906de0a5c1b3822d02b600a4070825f02c13b1607480f501c23c3c12fc55b04be1a74a1c42979dce3dfc14b80e901e603d40778e6f1e1e3a5c047822301bd0a5e79d82b91dce3dfc0bf8f63009600e414b949129ca21d40b781731e1e3e3c1118ec504bd539635486ab09ca6054a6e8f94a9233b9c7bf8f3b009600e435486ab292221d427298152e3e3e52a48c17f02de5ac478742979e763b9c7bf8f6300721ce4ce58f95302a0a5c0b78f0f044620fc2434c8b9dce3dfc0bf8f631e760ccc6458f4d066e3a5c116815b005203f406f4c8b9dce3dfc7b1888b2cde0ccc5f9848703d2322c11682291e1e3a5c7c98ef130a257fc32f956e9dcf1144773547fa68e21d27b1c7391ec60f8c766cecd1efd4d1e15e96b91f293d8e1e588a31d9e059c08681451c973e4c6ebc5a90d561ab42d685b11f1e66947c646ef83d21bbc74b80fb06a25c3c77881eb191f4c8478746ef83d207cc7878189302d0a5e02582bd10e9016e74b81e9052e659c02d813285270a4c08286ef07960f44767817d1916095a377cf630ddd322e11182211efe39a474b46ef820a0fd414787bd0f5e1bbc5088c8b100a61b46324c8b87ea1ef43d781830789284635486ab0a065242377c10505760fd4147804b0d521abc02182d32bde5cf47378183006e1bbc5088c8b268e1394b6480852c2e282a645c0eb1d2e013c97e4a1187ea1ebc7ca88050da628446eb8f8c8ddf0fd472586ab1aa90a4e15d804b0d521abcaf980410dde322c7b18c8f29ca3c3c082818328fe0ff47678903121222844698293000a099443d8f2705a657bc73780eb1d2e013c7b993dd010a3bc47c784f52f623e32a72cc8b191e3d8c37782bb00961aa435783ff120624244698293000a099443d8f2701e257bc737547fabe605ec0288c8b191e3d8c02082bb020a0ff497e89031f2a234c149829904ca1b4c7938f8d05a6375a647c16502ea05ac7878ecf020a1ce47c9883f17e620eca724c8b8dde57cc02082bb00961d043a186a90d5e0f2c1e883cd1d9e3dfc028811b2aca4ddca3f81e9045a08a40508f0f1d2e3bc4af7817530a25bccb6595548ddf57cc1fa828f0d521aac3d78f632d923b3cb0b83d1312e3e544028c8b0dde323ac4bc4e52e831aa43559490ad930104028817b302a4bf47ca55f387ea1aa4355973d2be60f4476796c909ca6054a488f94ad930fd4b9e95f307a23b3c1e68f7f2e823c3cc288eb502e25b2415d804b10f624247b18400b0a303b40788e971cde08b41a8808f01d2037ac0ac4e5339e13acce98f8cae830fd4b9e95f3079a3dfc1e88ecf020a5acab9ec7bd0f5e65541e155f39d6a05c415d8f2704ca0a4c469890307f13d8e7b187ef33b214143fb8f8e94231aac03780552dc62844cec8f8d0da63e52a72d6b11efd51fe1e583d1079a3b3c7bf817d0446056aa23c31f2e193d8e3fa8f9491af1aa4355870a912307dc7c943b5876a3ad40e884bf82de04ca14bce9701d6028c02381e90d561abc0098f031ec608a410f8ecf1f263c3c08681691d6a0c1444688d7052e3cec159833311210c1604486ab0d5a5cf42a3854b2f0e3e3214bc037119a0a5c1828f66852f22943de87b50d561ebc15d83d1052e21e40a384e50b5212fc7bad4851f193d8e0858ef1021e045475a8ecf00820144a3f430587663ddc1da8f27060a57c27a5c2bb07a20a4a448c1e91d2e03accb3889111f21aac35782af001237dc15a8f271e9a0c041bc4f039efe3b9e39c8ecd9f26211c746c83b17e539a635586af06660cf41598f3a9c9303b407a8e8c9c8b2a7c7228e489c873b2c08d8eaa97e7390ca728f7517e611447668c0b1c861ce43a18e689d9b676c5f984510e861ef4229845f16a232b45228a4333ce10e2734ce6906c9390eced8bf308a23c0ca7287390e861ebcb788e43195a114ccf28c0b100a3b347b183649c872fcc228934097e753946348bf31c8639a678195b71c971aa435587af30a220126fbc6ab0d5e0b341574bf3a9ca39a472187390e862fcc7ba836697e72fcc7348df70f7a3c0c9ff9741195a5394c0a8f4b09061d0c39c94730f761ebc115822d1dce63bc69d8197158137dea728e69302a3d2c3de8f0327fe1d0c39c94731c862fcc6fb842716a2111c5608bbb1c961ce43a187bd0d521abc3d78ecd3292672cb3a8367078a095cb8695652be6511ac0ace430dd2392a6fbc7bd1bed5d0678194e50f7a1ebc06b83c4abe73bfc0f581bf1cb94dee07c836a9eeb3b3472540d78e861ce4a3987bb0f7a1aac35786ad00120eec1b383650906035c116822b2be5392e7818e4a9dcf3dcc776835b1dcd3dce02086af0d5a025c08e8034952b6394c4b8a949e971ce43a183651d9a3e2a799c2e332e13b162ef81609cd33ccc6054e4397e65394b7884491c86120478883851e95))) (q (ReplayFast.packedGroup 6 0x1d042a3856309ea1294b4993e31e1e07ec18289710cf1129635586ad336d0ed65e580a91aed09de0898f8f1f26002475a87bb0d521abcb668649094a3b3c76285c32de239bc0248dd702da016452f8aef1c062f2c4b080a510f60ad413b828d1e4d044e0048eb50f761ef43d781872e6263bc08997a51e1d044e0048eb5094a39bc0c385010bda16a4b988ef1076a03c4a068112894b14fc32343b5837e191c29f8e6e866b04546eb814284f3060c07f826084bf05a4089d6cd1d9d01662ec95030bb5005e0048eb5008207dc0fd8ecf1d2e0144b7240098012044c73780171e1e5af40ea87b4802f044c737800901fe005c7818059043e094c12f8ef080b3005c34d8f0300121d043dd8f9103c207247bb8ef1084e18340db401780b23d3400b8f7f022639bc07f87390e861aac35782612d1601fc0be82af1d9e3cec1b283d52815005e0898e6f01fe01647a680171ece05c435586af04b607a410f8223044a3bc47678e971f26043c6eb8143114e0984b45888f00fe0abc9698f3a822700240e281d11de23c3c0898279043e096a13cc017001201640e28ef103a23c3c08982791e763d347b387390e861ef47bf836507d60cd4149c3cd17b909e639c87430f7a1aac35782792a8e087c10e821b06d20fb415942798d561abc157938f3256096a089c00903be3e440e881118d363c3a02cc009002e3d9c0b886ab0d5e044473781d100b23c3a088c0171ece05c439c86ab0d5e04441498f3b13663b32088c0091e1e5af40e987fb1eed016e35786ad007e62ba005c2cd069e4e3a004c0171ece05c409780390f7a1aac3d7801300163bc408783c502665cf444a889b113a3d34444890b00b63a5c02380ef10f614c420083cb0fde002479d92d31d9e235cc0a8f9480b703f40058ef1021e005c7b3817102662274485812f0f7a1ebc1e280130d5614c41e580091e765b741e88f7f1d9e08b402d99c91e1d016e0058ef1021e005c7b3812f0f7a1ebc1e281710266225c461973d1e9a03d412381f11f25002e00b812f0f7a1ebc00583c480b30a4c79d89b31e05002e0058f0f022239bc02c80171ece05c43de82791d2e044c10f821b07da3dfc734805a822709e474b80170f7a04bc3d783c32e7a002c7878f67052e3b3c64595e3079e044c7bf4297820e672213cc0170f7a04bc3d783c32e7a010c0058f0f1ece05c40278097043a5b949bb8f931d9e042c6eb81332c62225410788a11efe044c0a2411180163c3c0838017025e1ef43d783c5262e0f0a02cc0171ece05c407980eb1e9a3a5c149821d1e760d3cb27400b802e3d9c0b8800b01e203b47378e97007e013cb728f931d9e375c0fb96308017005c7b3800b00271aa435582b505923e54281870e8017005c7b381710026091c02c8f7f03d2094408888830016005c09781398f7a1ebc1e2400b802e04bcb9e8f6702e200e43de86a90d5e1ebc1e1811307f214c4484810b00160034086887b132e3b3cc0a8e6f1f2a02ac17d99488227109c02187390e861aac1e580091e760f4476780512dca0d9c23f4111802e3d9c0b8890711320fe4200813302720f2c2e9810d1f1e5c047674013802e3d9c0b8812f0072395c35086a90d56230c4628897120e004c793973d1e9a0b14099840100161fbc3fa88791f2a139499a4013918a241c46188cb112e05c401c82c12f7604cc20083f90016004c08981110fc21f1c43c827904fa21f43ad897b094901660fe8f92802f1d043dd87310f5e005c7c888290c1a4e0a00bc6ef1e9a392c78780f5191e0a5c00b889727da1d0c39883311cde0164055800d076a0cac54b4e4f820603f47378e9700b202240554e4b852e041c0c487391c951bbe14b873902121bbc6478f0f0312392ec538ecc991f0a5c0e881d51cde1ed61988f908ddf0a5c09787bd0d521abc3d786ef1cde57bc3fd83c68ddf042414b86ef01e203ac78794371d2d1bbe0848297002e4fb439c86ef0156022474b8f93107e2fcc41d8f7f0bab0d44b8744bf8baa5dba14bc4bf1e1e005c9f68ef1052e39bc0e287b51e9a062408788970e721d04099805d02e6059cba996d11f1e3b3c29182fb0a021a74b6999d30ac651e406e93c88f6b03cc02c96d08ddf0bec7be44bf9de20a5c73781c5021e005c44b84be852f3bc40878017112e0a5c78796bd097d0a5e0818017112e218434e869b1f1e57f47c8425f8392098434d8f90818b0624c5340598d521abc17d83012c223c9a00bc8a3002e635c1f283e107963b3c14b8f7e802f005c79d825f1d9e059c9a380390096228c727887501d2043402c833301d2228c497850109ea140c7c78f8d1f2a5c242d786d303d2031426598451d2d005e79d825f1d9e059c9a380390096228c727887501d2228c12f8e4f1d9e3cec46a892f00b2140427a85031f1e3e347ca85af14aa1b4c00b84c880b33cec12f8ecf02ce4d1c01c804b1146393c43a810d0f7a1ed435587af1c963e3cb4994851f1a0164b8483d503d23dfc3778f4d01ea323a725cf3b04be3b3c0b393470072012c4518e4f10ea392c0c6810d02ce26ec0a281e907aa3dfc3778f4d01ea3c347874e4f9d9e1aac35684e51d8a393c7ca84eb1f1a137426f855b0b523e4c74b820d1375393e16e88011c9d3b1627287bd0f6a1aac3d78f8f09d25a4c7ba4c8b841a3e4a14bd6df041e3e4a12fcf6302fe) (q (ReplayFast.packedGroup 6 0x5884089800b00ba01840748009030a038c2a3855b003a3d1479e848b0b62068613b8142803b1eec3de813d025a042c04a805d01d20684b4b814100b60f4400e82d91ee216c47b441a1812a018445388a1126223040d081c3052a3e74342824a852b04f4004848b098a5c442d8805b1f5e1404ba041a180123be4b9a8ef2833b122c26241858d5e025435495ef011e013c01f937702161eec3de813d025a5884089800b00be0ccc1a881851152067446d8ee31dc20a54baf418582160254005804f00ba03a4b4b81410b5212940d083d507a23e047b2970905b206149ee8f828343042c79c8f3d079e5c2479a8f3f05b200720cec1c3012a0d44199808f0172013c01f93770216002c35786a92bde018402f80091152228c45088db115e248c4608467052a3ce479b8415049606840ce861b0c32004425442958d5e1aa4af7803f00be03a41ea83d11e4a3d9413282d92d72061414a80851f1613d43698f8088cf247446d8ac508ce3c94baf8f38958b3cdcbaf8f2288cf10542334113812a002c02e805f01d23cac7a08ef504ca07ac08980e306660d447c283d5113362fc0a04113827a017403080090a8e156c0898f9b0286122c13bc8a71262131204ac0f51c92226404780952c423d5204ac0f5113239240278ae5012a2b1401f808f26ee042c13b8f5a95cb07540e18eab2cee3b92562c1f71eb509de342824b11822284b4b85a90b6212947a74095809e00fc04793771c863b2c00b8ee51eb606f40f88ac504ee025444b88c3049509de76580170f7a1ebc3dd98ef009e00fc04793771c8604bc004849b0b363d4c7aa853f0d2e09dcaec4ac58d163d6a128c0f504a1175607d85d494bf06fcba34a0b85ba4ad2167c7390e861aac35782cf055a0abc99783e10212542a4f4cb1115ca188c57c49719dea06f475c48f791ee070c0e08f788d43014435048f79dea076c774489d91ee0de244cc0f501e2399a448c7bd0d561abc15682af06b60fb2445caf30c76188c57647f58f321fd46ad47e1ad3e350a2fcc7f31ab5174e22b8bf286f702241bd44bf8a8e197c5af43e5820e095a19ac6a90d561ebc34e870b29ba201a182c3e531ad097e21f882282273ea47cd85b11da90026719800882234ff4a00405b9f46016c2d585ad1da1016e7cc85b11da5005e028812300b5004e7528f1503be3982004c013002e3bc400497311d69005e00b825f1d2e004c7c881130cfe1aac3568f93060a3c3c0e185010222151c2a595b0822303b410395ff11120442182c0130d3a044a12fc0170f761d0402780091d6a3dcc3098ef100263e4408987390e621ebc34e8f0f107e20a47c98bf30bf207c441d8f7f04be3b3c116931f16fa177c4248b7a84bf044c009869d1e1e013c0048eb51ee63bc47c981f1002e3e440e1867f022a375cb8e88a1022323041254013802e1ebc3dd8f910226002475a87410e62004c08e8ef10c2604440e18f0f2d5a4e0a088cf8f002e1eec0048eb52d9a3b3c0888741002604743098ef11f223e4c2e1976c822316a42d785d28027005c3dd80091d6a5b347628ecf1f1e3e44089867f0e82296478788912d2612947c685af00263bc4309811503862bb4b5786210c462b14cc98af280273e3c00b80091d6a5b34767813b2d2612947c685af030a3d9c0098a591e1e2244762816d00923e44089867f0cf21f8474b8add13d203b425f4017822604440048eb5066a3bc4b9886791d2e097c1988f931cde005c182888d27ee5b3444c433580123ad4b668f93111607c412f8ecf066a22ac4b188999f263b3c6eb8f8f022619fc35486ab1d8a176c3f787f70fe63d9cc3d8f9491171a5c089425f8012097c75a47e180123ad40ed81d91eee39bc1d996771ece014402996e31d9e3cec1e88a0a8f6b1494387475b8a7e193a377c3b310551a8608d93768bb3060cbd245759a7a34fc3758d408a6357ac6df43898a7e5ee213cc7312ce1044e3a087bb1f26044c7c8860d07123bc42fc82791cde07343418af684f33e4c0898f9107123bc42fc87410f7618340048eb500821aac35786ad04f2013c047970d006a5bc408d8ecf1bae14c42e484f52d3514c66fc8aed0c6a37fa13cc3891de2002475a87390e821eec74b85310a8e158c08184a50b525b3476782790b86583c0c382591e1d14c60048eb52d9a0e247788f931d2e081c0898f910bf21d043dd860d0d561ab47678dd704f22dac2e185c90a02137213cc38900123ad413c823087131d043dd81130c1a3e4c0048eb50e72047433c85311cde59dc048805100aa51444c881bb1d9e158c1c48dd728062972298c0091d6a19e474b80eb02263e447c98531020e04247878f4d03f61a140ec8305111622249f688c11c9e09240ba8f668a63002475a8531030e14043a087310226028c2a286791d2e03ac0448f911f261ce42ba85470ac6674c767820d0196222446085d904c23c3a2ecc68503b205a4124453182263e447c980091d6a1eec7c785d90d025f3cb668f0f0b8607645774277ade2192a089c1131f26002475a82770a621a2c7874531830e5e9213bc1131f261a1c7c741139f26044c7c785d900123ad43dd87bd0f5e09dc2fb98ef066239bc33c8e970a6201fc2e84679809e3dca2ecc5a90b56174e2528f8c8a633e4c35586ad0a625e246cd84e30a963e32298c0c31f26002475a80410e72) (ReplayFast.packedGroup 6 0x1dc51045c5a352166487344f9872e4ffa256c75f1e65119e3e694ac877b13742e4433585fa0e5cbf043058faa4aca14ac29513e619c44f842958cea19dc52640678916019c49b86bd0989092e07e824a84fb0b4427c8b2084ef2274127424b8ab615da117c0fd09ea156cb7e84dc8343302c0cdc45d17d1061617e972a82f74fcc123414ba8e22b82089c7eb077902e63ac961a812b193ccd8864880c339343f040578e621ebc41487410f760076306801995be18746e740178d3a4f9419a94768017018400480f101da025400b8e591422002c73e8e65021639c424586d30032397400e8e5f022a07ac02b84c911e65a5a02bc10b1ce216c473c401d8012042c738848b0cf2396c73c81f70b62249c4dd401981e2005c04a8a111cfa03b472c800b1cca042c73886d3003a013cb728018803b002435486ab0086015c53b4019802e03c404a80ed1cb2002c7328a111cfa042c73886d3009e00243dd87430f7a1aa43558e5f003201040bd801d1cd610dc65284151cda08b498f85c11cf24f740f882d3170e015e3598e62803b005c078809501da39640058e65142239f40858e710da6002435486ab32aa398c3598d48803303c400b8e5f012a03b472c800b1cca284473e810b1ce21b4c02780e900121ce43a187bd0d521aac00e99551cc61acc00c8a7704ee4ddc736843903de32945c38153108e174c6444019802e03c404a80ed1cb2002c7328e6304ca00245088e7d1cb6043c0de810b1ce21b4c245805700c200f40148087017239b40f7801910ca24dc45997110992067c3328e7881731ef43d7822d2ee20f1200ece5f1cb606f40058e65142239f43a187bd0f5e39ac21b801d005202e4736822d2ee25cf41e040b98d5610540f78ca515061b4c06c80b91ce100760058e65142239f402786ab04ee39b420a81ef13b6329454193770da605542528e70802f1abc04a86a92bde03b400486ab0f5e284400e8ea11d121acc0898e99030a052c74d81a100a637dc4d983cb1d2a08bc00b83051d062024748819b03de1fe46dc8b8909860564706422f9d2a3a6c74c823b00121eec3548e810b8a16bc25681f51cfe2dbcb3b822e834303b400e814b1d36044c74c8009012a284475086af0d5257bc74486b30d561ebc74586d30342200c71f41a194221fcc750419b9d363a8435486ab0f5e202474887f91c7d052e076801d02263a64004809514223a8435786a92bde3a24359803f01d21aac280819b1d02052c74586d314f225b4c848e9107a232220cdc501030a0024076801d02263a64245809514223a8435786a92bde3a24359803f01d201440c08085059a3a2c0cd89292b16148c2bb419b91a25bda0c2c01d02261ce43a085628297014c6fb896d3211017602e80610341044e0048095142203b400e8ea10d5e1aa4af78e890d6603a402a84a509ea02e474e814b0d16044a0a5c0ed012a00740048a111d421abc35495ef1d121acc27a99d31d363a84004814b0b325b3473f414b8d521aac6f294771bc5044e74e803f04761eec3548e810b8607dc4b699091d2237dc74583d1165a320c11885672c39042e2ad80b8803b007404a87fb0f5e013cb3b87bd0d5e1aa4af783c680bf1f9c1c895a8803b013c01f808f26ee02540058a110d5e1aa4af7805701d21ef400e8113276e038c199835113aa052c05c810b00be15547978e8d1e49042e08580090e821eec3558ec31d8e3b2476899e32c4209942458a55194a184c0c288d481731aac356978680bf00240a586b3011e03a408980e3012a4edc027803f26ee002c3dd87bd0d521aac3d786a102aa63bc2aa84a517e602e402f8ebd1d4e066c75b405f811e4edc07480e30aaa2fcc00486b303d2013c01f93770216002c02f419b9b3a1b4c71040b981723ac202fc05d00be1aa40998895113622b446796f704fa3b8c7a2800f1b3a067a0a5c095011e03a408980e306a24edc5088f8b0aaa3a347d74113803a013c01f808f26ee042c04a8a110d5e1aa4af780e90e72151c2ad811302963b6c13b88471d1a3e2a0a5c6af012a1aa4af78a11011e013c01f9377021600742a3855b022603a40cd81f10295066e00580090e721d0c3de86ab1dc63b847618ef32e22099413b86d3126a211c21c8eed194a236c5f9845b14a9052e35780950d5257bc508808f009e00fc9bb810b003a151c2ad81130f7a1ebc3dd98ef0016017c074800909361ce43a186ab049609dc423843903362fcc06f833302963c7c3598f292e223c943698935194a236c22b82988297156c027803f011e4ddc3dd86a916ee199c32a8b6f170217040a5856727ba0dfcaec4277845a0d4406f424b80121aa43558ec733c658843598deb1c41066e06e86af012a1aa4af78a11011e013c01f9377021600742a3855b02261ef43d787bb31de08ec39c8743108e08cc21c8bf302a6066c41d8f808337013c01f808f26ee042c04a800b0d5e1aa4af78057033620ec79c419b8012122c35586d32e22329449781851e4a116c22b8be2830b002401e86a90d560994359886303363882089c7bd0f5e1eecc7780950016015c0748009007a1d0c35486ab1e8a3cbc77c8ed91f3a3ebc132811309161acc3699711170e3884497822d10c610e40cd8cd6822707a40f780df06a23e2200ec01d03d607dc77c401d812a023c027803f26ee1abc35495ef0216)))) (q (q (ReplayFast.packedGroup 6 0x61321d1c01b07453a2600d92ee9d07006cbf44e81803648ba73fc01b324139c600d98249373006c4dc4e6f80365922736c01b261939ae00d93849cd3006cb264539803614e2733c01b2f25399600d971a9cc7006c97e4e5d80363bf272cc01b2cfd395e00d936e9c9f006c9c04e4d803657d2725c01b2901392600d94828813006c2044d73803635ca4d7c01b135d390e00d92ae9c7f006c9cb4e3580364dfa719c01b26ed38b600d92ac9c43006c9974035803600d2042c01b0109383640d8819036d380e3c18d9c9bff01ac12b4df989ce019a6fbc7c9280937be2ef96072c7608a427a92c29bd74d9c9bc93de9bcf0ac4aa482d1101537963dd87b70f626592156c78f0f0e0ab26f1c16b0281378629197f88a1f1974287424d901a0932589c779162501de07880769baf2a7c6f043a5901a0e926e7c459256d36fe3df933c9177116445d4db98cfe4da26cec7e52f7d366e30c99a6985f1f2c6174d7788824d7a6a4c7cb29392be617e8af899af1edc0c24c8f903654ba0cdc4650335097e3af825e897f20cc25f4c8b8f8e55b22d2c7cd0b491ae63ac86b8991319a4aa74c8388a661e238cc8510e312f8e3ac9876934703f44d1419d89ce0672366c3990d9901d628e807490cb11ac43242b7856e5d7a5c0c47530092df62c4993496f71dd46f34b7781d6659a5b7c2fd2a812cb617e952a96570bf4ac343c185fa0f021e3c2fd078d0f0e17e83c28e0f205c38347ad8f9a1eb24a0c81312812c8617e97fe96271d54b1349c38f96270a588c81130e92be6165980a94975a3452548b5887a22d2579c80d31352bbe17e996a95cb1194a8b400782da001a56fc03d2e412b1617e950695071d4cbc74a79858a503a53bc4912ea1297e1068167021a16c400896be94ab2d3c597843f1631290e2209542947f112445e4a3d90a220ac3e78d5a8a5f064c29748318f9e20c251bc1ed210904d62cd810d02ce04d2518c1f903ea421a516d49909ea4f4a514c99d2c3e30a2513c1872e465b3a1e2c2fd078928962a384bf16be194c5bf40cb80365d12008c88f1262032c00884c4943f0434b844869806e03ac43449a38ab6038246fc2e106e6268c46f83088fbf01f403d87128dab1f7c3bb84c30de21b544c4c9890a99286e00d880328d20b74a914a1781ba1e4423894ee941319c433b8b6a940705d4345824e93ff592cb9b49f181e2297a4f6c039006e3f1a0c2c1870309277ebc2950892db141c3bb854c86d7041c1b5489d85760f441ff9743028d2206016803103751b3617e84470781019607e80648c371db417680b50655174e00d87bf132264d401a45a7970a2cac22b8b328b430f8c17e967c89f308a4c33432f8076574a06dc16d028501de0df88812d4501d617980db014101ce2d3879f0b41011600d804480e3006c0848045a5fa25b4402404380360144a0f40418f96188ca638e2c807f5534a509854803f1cbc39f832e8037007c01f861b0ba650c400d8a371486280c504839108a601041fa93c300ed010600d85d3140650c4504861b148628dc01f804100860efc21d9435122a262cbea80768037006c50b403f8036285c022803f2a7228b201fc9ff007e007e00f8a3c807f01d421f943100360bf40218045145a1b3438084f9146d006e30d8a4300360bf4020804325ba174c2238a03113a27fa00dc5d305fa010402192dd088e50b4039807100364e7c06f825727ae280c4ef89ed143e031c84b8041007e3eec0e8906693b73f740f98fb6926b0b8421e830910e650d200fca37003e215451f489d86e628da3cdc6e90f350c1642c957e80eb28fc00fd6ef13fe227417e801f323a276c415872f108e11443b4838f0082010c96e8a371436285c71a89de803f007c2248a16803f10ec4ed85d3003e1ba403a8a03141250d448a898b121e01dea8c8a3080eb0c1403a807728621c5200fca37126a50c44ed844d003e112421d84f98ba6280c4ff837313e10f860e881bd1fe5007e2e9801f00ea2104c4682ab07c213e249ac935146d27ce619882893e3174c5018a31142e28241a0c2e5068124d649a8a3d10b628a24edc61b14852756148936693670ea43e049358c36290c49a852300e201dc49bd3d70aed24d641f8a1b0e7a1cbc01f80450c8a1512396c8110e59186e30d8a369253116c17293b08c37174c5018def0c3628fa493d11b204a0744900461b90a6213cb778a3d145227fcbc6861b2862286c50b8a09196a277c1c88e3491e70bf496e48d58f9e20aa468c60b037522762e98a028d43188c3e5875d298e26722e9c8d10ba65bbc4ff45d391a2227435085d314365e345148853146d174e47985d311aa2822479c89d0876277c21e9443142d2356a18889c8ba7235450b82e30ba623441828a2d094e00243e686a3113a1f3c350880f00e601c4020803f008a1f9cbe38b13122a15fc2c08583130258d45128a271852287c37494a72fc2524c13089df075240ea46ac8d10c362272468c6a11bde28fa467c761275522ce3f38b12913b227451e48af8b324a8244eca37109e1a8244dc6672935225602494be90cb0bc4ae5839f26ba0aa4be4932890c7441c80781c523511f8695e99368d7b081c0ff91748d67429410190728d4352c45214685acda17fa33cd10931aa46aa30ec63b318d186e22494428c273f3c88181bf21dd174e039807100ea) (q (ReplayFast.packedGroup 6 0x1f2c3378835049a0e3c425845d08c611443118497136e2594ac68191032a4adc95995c918914ade2328a9aa567572c55244979bee352a178c5a90f9619bc41a824d071e212c232845d08c6114435081e90bee1aa43e88c6319e2301465395b50eca572c178881b2652127c24b8ee7051e323ca6c8d04a55f188cc6c934f298944c617e99248aa7031c3c293b3226223fc3958552a55b05b42d785da9d4f013c75348f189fa1ffc1d588f10f81131e2458921124a1334263522f96822d443338b42861b0c3418d855ea077025c04e8368a073042428185769fbb062c2f64fb785fa54ca35ec1ed0d793e8e4e299b29f3b1f9433a92f488cf18e42334f998b021fb4ab4441f832e107c9e589ac9c3f43c48d181d11ff12676333899c8a53129c49c85289c1348ac89e81bd23952f2e13782ae973b2e7409f8bca999b04f4a2981eb03e6424259cca95167131f60e181bd229d1f8e3f387e30fca31f25c2c1c5037e44125bfcb7f154e06546664b7f8326066457b4b6d96fe2db45c28e090cd2387a7cacf9520b23f640e490009f2b3e548ee81df21f13e560e281cd229d3e4e3198193048207927c8c0a90eaa14249a998a89f1f24fc2954f8d80a60b440424a7982ea29e25bacb7528d53e2e2c2975a897f19fc25f4f898f9e20b47c1d49f0c8d3e064e2883c982f0b8cb4847738ef21ddc3b98c16899f136426794e29eff07740eb910a9eef15b42b580849eeb1cd4397940696eb171c61c880309b253725b6cb6d32222dd25b6c66f16d93cfe1b9893495a3199c3358ad09e1f3c3c806921b03ba4412787cf3f03a63c3a7b9c39105c64b527b8c7cd0d6d321e1cd9949292521ce439897c8b4f40fc89a81d1244116962d3845d190d14b6253896b12d224fc4a7852d03ba16927a7c5ad01b5380621e8f4e990f3dc46434b7f96fe198c32e86571c012dfe7b98b7f0ca22dca7b9c65b0caa2daa7b8c45519a930e6c85880297d72fac66a8c8708a630e25f5cf7117d611846264f7188b6115c5f04f69adf20aaa7b3c68b0d0e48a27b2c65d027e4c2a762c6e91d8936d66da86630cbe196c5ad4111a80604427b1c1971dc512fe25f86550cc62d727add72d2e5e06ea7a9d16103e6424a6dcc08300fe17b2088c1111b72387a7a7c2e30ec21cb27a6c35928f61d2a75bd2c9270e065c4a985ff0e563ada7a2c2fd07321124bc04f3fa07244ba79ec27f266e3c8a79dc39b05193ce6138874a9e6f161c98c43938fda0a44261839326cd039607380e5005601ec1554f3585fa101c4024f33858a5022797c2e508b6107274bc51f1d2d086609f82189e57130c794d5cd12d53c9e3e7949e9e4b394c17e807f05aa5cac1e14f23872e101c1e24f1f8efe5a02787d10503ae3f42786d0fd03ae3f22781c1dd20113bf6408981e9df316042e7846690cb1cb41b6c7a92f810bc63c582f108d60aa4ae588653022025c1b64ef381025512778c2d705ba0f123a4c50b08ee1d2471f82a32f9130f62288bd687470aa41d148f58ef61dd461e48f1892212d2007c0ef11ea23c446688891352003c064431182060c44049975c996b00dc079887a93070124bd884e92979036e0b685db282e036a4a9c61f2f891b5e35284c32749055e2c392cd02ae1b5a358ccb5130656845fe89830d62254ccc98bf49307216c5ff495398022fe437b982918521ae44c189530b4a071454d4cb5909e302a0ffccb517ba115c5f4419f822a07fc0cf4eed99e20dcc5fa4ee98cde17fa773c84b1aa53b9635487d10f813b8e21086552a1d28a6514951129d52efe4b5896f12834f144a049178ece5eba44cc3970781219e15c8867111a0324006800f11312146119960904610e8e3c486e709aa037423b836d05e60bbc1d1803502a656fa210d5eb10a2214c6ad8421122e1f3cb32882d0ed62ed45df8a3d15753b863808edb8fa220126cdc501031a01c251ec1972a61108621088531a2d108651e867f0bee10846cd8648977f112465344218842214c0cb8aba884319fc2fb8649177e10846cdc44910a6329a51ec5f714792efe4298655177e19fcac94a3d8cfe1924429867f25c228f25ebc77b3341108632a86170b06273c48b8edb087610843ba867f0a6219545dfd301147a1da46a58d9b19e1108630b85830caa273c48b8edb087619fc2fb883d0f4a108417186492602214c32a8a3d0ed61da45eb8d9b177d3b6e342841d0f4a66ea76cd8b12d41340ec8299410cda54649eb8d028e2b0a0cc0741518f12630c9ca84d92b560a9c1688ed902ae1edc725851d0ac6140c07e8085272628540a887650e29055ead5939505a20a9c26c878931861704cb18157030238fc75385629db30564c9d8e4b0b913b4e054893f11c24b1c2944ed190226272289c51309313b3e08185769d9b02440d94ecb84a609540424ec98ef6130c33893649d8719d409f93991d853b1e261867321893b161fa880a9d8719d497f452f888214ba75bc7ab083d3ad63f28afa9d5708040b583cf1bc65d0c99545a182fe088c2d0494585620acc041803309b90b3e3f484c30efa19942868585128a153200dc01b059d035e00d80d69d4f006c9ee4ea180365b9274ec01b33cd3a6e00d98f09d33006cb1c4e97803663a2539c01b14e53a5600d98068983006c2604e9180365572746c01b284109ee00d827a89af006c26b4e8b8036) (ReplayFast.packedGroup 6 0xdcc54b54c7b042346aa53d4a7169938ce3de87bb1c6553160e391aaa97f14e41e154bda2ee491c10191ae8237046cc0654ad83024892a53c855169d5286037806b0bd90c8e1e183bf0f7a0c8a433c3d110cd498e5508a9b15722abc55f8ab70f965baa1a6c34d07150cf619e9262a93b4af4b41549b83ee433aa3fc08328fd52461cd83c4a90701f403c85f0a9031414389947f80fe17c2a1fcccd22bd4f2e1c3887f0be10ab6304864884cf099c15651c3a79607dc0f591c2a51b0c6ca1f4ae193ae43dc0df8fd6938f06049464613938e184c57098f921cd51e61f090eaa8ef3fd40e890eca26f2cbc1208ca0a08360fc82081d1226d51c60de81bf1fb5510e397873f0e7244c41954f499e92396c7304ea38f820c3c30d85389cb73a8c72d81bd1cbd3fde0ec81c31fed50ee0eb8ffea86f40440e591aaa8633fac0e890e0a85b45cc9158201235550a678a8f07039e3b72a05d209281643faa10c49f084e5d5a946c8172e75488e911928d03a6076c8a8528da51a075489b5223a44644340f09244a83f1cd4aa8541d8e5e64fa7e7cfcf283e50747e381e322113f3e7e781d703a6076c7eb4fcfb0e607540ec8fcea83b0784a0e9010a83f402ca0e9102a2cf11d411b50d7a44644340ee9014961f435c8b34b09a21a40540e291ae89ef2c24587432189ee1382187c30f0641503e0ea81d91fb550360e881d51f79502e0ef9006a80f077c80a5403a8062eda358c6b11801501622e9428a8072e5cc568ba09b7b1dd46de540188de5752191c3232ec54ffe39a98c0a7fb1d443a78d4ea7e7516c684527bb03249ea1f4c3e927cb09bc159526ba4d607f493d53ddb356611c7204fd3807200f401b8fd2a2cf459c869816b220147869ee96db1a994666292979a857b0ad415882bca2c7301c2298ca89dff4804905820f22c92e2658e837316312e1e5c381eb03e246625c3d16303ee4782581d6991dfe2ec2378cb0317121bc45c34b038dee2c0a8f8c2c5057247c2719c12d1c654f8e2808884a7bb1bdcb54531fa57a456cbe696d6a2b703dc047931f2c31012e024804aa11f423c0f9915aa7a74584838c1fb20e10d561aa8384a797455c0f89180a4eb07ac0fa81f72399435e0b790d6a3cf0afc16291e6a4e3025c4d1526da4da49c42739274a4db13bc275926ca0eb03a42be404b8096011c83a53c380a60b34042516782e205bc0b391669e97014c042426584ca3d2a9dbc3d107f90b4e16993b385b20efa9d8cb2b325138fe71f92f0a237446c84b80eb200d418635e9060a16707cc0fb90b2a1af05d40b490d6a75720149a35399965e115c5a8539785a60b641e2538fa246419c2a5911ea703425c8b2820d2415446e07880ed1f750a4e888911722364e0414953879482212c522538587de4cdc3809912a68f4d1c42a99b4a703444419e9066a6db0b8c9b64e7187360e7429c8e7109314cd699a8a2aa6ff2edc1b98c06a6f356dc54f884f1ac14dde502837314014dbe5a28859169d4da6162817126794d9629894eca6bf1e2cc6153479a8a216c6b050dfa90e216497a50d182de437a830d06121ce07cc868533daaf60de298ac053262902c618080b0a66b2164520532f81de03cc7dc5329821a051298fc55501c54c660fd81f323314c5629c803504ce0f1a986c1fb03e6438a985c1f31fd9437e0b9816722e105de0b4817721bd4bf683780891fb54bd65d7837317fd4bbe091815e9d570454755526388a20f341b18bdca4c307fc60552578ece1b1e3e886c6a4ab1edc0be818b0b85494e32b960aa497194c32f8d3aa493206432445a18b42498415f924a8b430b041629248858f088c2d0881b102e120a15ed255057a0b1c15c9256857b495492982bd24c5495615d82c9058a4952913c3e3328d421e1119642920b0d3c16682aa80bb122c02e48cb85820f3cb7f8903120a228446596d902813b0eba183f89b7f1f9476143a7874e36fa4e3c61303ae271a7e4c79922c52b860e381cb1f8d184ea1d861285e7126403491310a721b3c05096950e7e0bcc9134867866e219a56ac5bb2e711af635986bd03d607c48434a5f8a96297a44ec89d1f992a9e5528a8503322aca54ecaa715c22a7457b8ad51f870b9476c46b39f861af43594fc3a116455410691ac913b05d47e1889d1f9143f688090fd25bb05ac44e52d382d2059c87f517ba5e6473a35fd7990f9e1afca7f8769105214dc3e7880710060b740c48261107e01f439787870e1e4b4c4154fdd85720b148bd46bfa5ba062c97786990d7e20fc39e826100fa3f72977c7cf13e54b7696e87cf100e06244018815107e1cbc3c3882b04c25a5496983a90e724b86c3f87c0a5bb1f3c41f872f2d594b561398e4a8d7f1afc12d4fdd9fba4b0432352d387621b3a643c88d2e7d0ebe3dc87bd0f7e0edc1d79301190d154e14886730986154a963cabb256f2ad442c8abea567216c55a4ee783765f0c01a4df78b0a5354c984bd79956267c633483585fa1aacabc444b88964b6a24bc69f0817062408380ca85e3161433485fe849b19bc31187cb049a0bc443789c1139e208c6fb8bd70e2e66cc773884b103a2a7c2988d271a96177ca8f42f18cde212c3508623291e3414425881d0a62159c678424d953e0934425884d08c619bc35087d105e2318c6a08cf11476349ca1585df0e12201c2058e6c849b))) (q (ReplayFast.packedGroup 6 0x36563df849d293217aa248c55508ea12448b34b8b959e23c42aa826b102e08c402796c3011e38cc3c685112a3e5c3237ecacf0aaa09ac9eb96c304621bf43fd8a2182025e0c9d9838a8dfb2b3c2aa826b27ae5b0c11888f10a022214081978d1b2a20fc39c88170ffa127c40085e904d602440c8873d0e7e15549eb96c3108611d4228915103762e2c3df8dad25f20b5c6b98a1913c628845208a050f961d4437e4dad863e0f126cac26b11e214ec41f872f0d8e54649eb8501110a5e34081853f159e1554b61823103221cf4421847508a264148a88d9517165f9c3d888052a925f947448a1913c6288c9fe8a41140a1f2c37e4d9584d6024441f8739102e06ec17e849e959f09ac9eb8ace95b324dc6ca86251b592b3e280869d110924de5678ad90c462b4a478c26b2e6e09acaa88103096b58741184491acc65b0a135c491030209acbdb4491892212d413593cb27464af4c944491892212d4135951911e2520449b915723a94b1ea4e9928a3ab159c8ea9263a962528a8eacedb150912d62aa826b279612442aa88f104d647549318937151253fc2b386450faa520cc5d883f01c60204a85802d0969498e248826b2a3252048ab85eaa48f0ba422751d5892209aca8c88f1290224dc8ab91d50c8a2a228eac26b2a3223c4a408491126e455c8b38231151264043b494f11102525cc3e51578d2e42de890905b8f32416c922940722193f2692390a70a9648f276dd0b30f322e268ea9884970f14043134a8f86a252bc9ea49d99e9a4e4a4e3cb87297924de13585ea91e73f248ab48f184d6520c2808936892309acb9442df8a021a5c547426b902e210c9eb94b1107e1cfc39e873905fa3b6c16f94c104d64b1cc948b2d11e60e6421b97f5093e271cab4932f2702124447883851712164414192e91cce4ddc85989d8938f0bf441f8739102e0b7ca60826b258e64a41cc94b127ae5fd4479827510021cbc41588431db6546485b86c7138e0e14b698b8924c54b1e135840d031a20fc16f93d7258e55a499784fd0bda14dc7368fcf13c54e06b29828b11e14b1e421826b081a20040c6883f0e5e0bf416f882b29821ce476d951927ae52c440b85cb216e1b1caa885010aee460475380691f9e08c4a7297e7035654bc1e350b7900213f4a8d98f3076e5eba4e3c83f27ae0b7ca58872f0e7e5574196426ba7ae0b7c41f872f05fa20ac1df83c304d60e7440295190a0a0b5c38786c1265e1cf419087bf093253044218b6f296211fc14587391db65b4c96385e90b96271c0428035019e08c474491811f9e53924e3c38526ee408c4f142dfa7ae20fc4218739138e4cbca58951927020e1485b85e92f1a113ca71979f165a0e64b2584910b2260ac0178025056639b4778840d05120b7a85bd3d7216d1a162c18684a7034f5c41f82fd138e4cbc27e873f0e5e5464a588a8710fe17b42b880449db7205c0c08eda938f4f5ca58955d107e1cfc39793d72a32271caa785e7150e113c8c096649db730b49124a8785fa0cac1d8828505161c3c40249c785fa20fc39c873d2a324f5ca5888430b96109c2248475138e554454391810c21276e0e889da9bb760ac6ed8edaa0f708aca674b89a04641ec5c4532faa161a5c85b50b3a1664e0288dd32f223555a634e90b7a5e6591a83dd07b30be61a283dd07b03ae074c9868fb2a0f742dc83d85a6aabb0e1c31351818d2e15ca859d0b3309e4602aaac7f12aaa618c0fb9430aaab55540fd81f703aa417aaaad85b03be6172433d0091f723f7c433900494bf482c902909721fe297c8b24a878c9a2b0c33c8a87294628daa3bd477037e06f47e640458bd2179c0225551a7ae5b4aaa7d3d70ae5551e8e19870aa8b4e8c1c25541887a11045dc43c78a720f1aa99cd1b10aa3462a97c27524c554aea9f9300a0372ad467586391a213eee149833d83a23eec8129021067a406a8f7d1fd23de425c19e92008aa7117c2a9552383c243bc0e491a09117222c56e426d84da0aaaa8fc76d06261d2aa20c3e12881545e28288049f8b351467f8d2f185e34424f8c9f127da5e8a4ebc9d70cf2070c0ec8fc4a65f03d49975511838a07240e3903caa1f1db4196550b8e5e56baa29ccab10b23282365c3170d9550de3e795b8808b0114036838a95271f3c416435186a24f52544ca8915792a467fb9437243d17ce037806b0be52a3e77985f295172a4442a8a929513215455f4a87950e2a2c54482cf151d50fe7aa87991f59427e17e908f8766201283fd09f211e07b40f5907e999b14042be4ae18f820ea4402467995c219e251bd43f199a28dca295507b1ba113aa77c28b1e4552b68ee81eb232d43be0ea81db038643baa4dc49f32a54c6631786191a71408e98c90231f96075c88c5319a3fe401c0ee90fea2a32bac987802922a1475698c949b211145768ea81f722b950ee0b58866a04707440e99022a58f193c7e792c68a2f145c050540f8732661a8a8c231295a08d27fbd1511fee40f40df91c8a817073c0f18ff0a2a307040ed943aa0b7503c8a881d120b54486a0590d7a24207640ea8fcaa083410486b5479a8e253bc87d43e1a8f20f840df8fcaa9df074480142f785ee038aa06d40d20d5448681681d1224153ae39887410a893cee79d83c2a9cb2ae45598aad059e2ac279dcf3b077d538e213844ea9b32a5c1b98a9aa9ab) (q (ReplayFast.packedGroup 6 0x66c22c8cac84e70144b3e85bb14e5048640a85e52cfa16ecc32408382420ecc1399347024209cc17e818d0bea020cbaa8829277a3f7a139c2731c6603f424e8ccc84e7048413985352a6a218229ac2730bc65e5483f849d8b3e42da139c121031a14042fa87ff1366040cb4496790a6a22147108b7d285e4f5c56c981d0122127498b831304e665dc5c3906b846e38640918034970f109c203848095b308d411885bb0b7a05543a28a8e936704840c685010bea26cc3ff880120d62e1c114884315b12e1e11b842729c60ec49ff942f11025d945c391d58ae642de9eb936495b342dc56c49b38ffe205413c88290b3e1cbc39a85730ac616e44d9506b831a14042fa8679256e205413c83a9136208c259bd70d0626155a090c121166e4d1a090c5e3024241ac9eb8884a2bb351c67f866b1a5d41ae9b28b37966e4f5c41f872f20d52cde7ef81210bc6167cb3c4a8f80a208b439985630e721f02543c8150309048659b8a870a020484bca8ccd01fa5b3411847458e761d142b14733884609bc5474121966e45748ab818702760484399515d902a06148abd7cb29d5451e55e9103909e2b027e3c0f904c1370e33c92b695b7370c56d4e5d85ae09ca59bca8722ae2cdc7e393d71cb9406e8a3910323a539760838ccd0a02062c72e85f49f8f455c9eb85010cf208cc80d814f01aa17d4666859f15b12cde543915727ae3f1c11280d5045a19e46668b3715b13f1e543915727ae140480d818b1f8e17d280dd3d70cf208c480d8fbd15b1455e83f96550ae619e42cf92b6a2a33c4442992f4a207071482850efaa365d242e4507f8a021096083857a853f013c2ad85570b9210943df8e4b05d20a7a543ca870456210c83f942f0e6a4d94b328fdea0ff2a1c1158843012e013c87780d520fe20547ef85e30bca59943e79493010a3e34398849f05ae3c2c0dd4b378ed2156c59b8828a1df38cc543507f950e08ac775c84326c92a1eb988eeb108620fc9eb9923084e1cbc543849d1b5a41aeb329654950f3bac9eb96551dd620fc39f872f108654642f19665150e538a80dc14f0a0217d2775ceeb1fbf665427fcd4314fe13fa785c81b035210ac2148e9d25aa3c2a775ceeb1f8f4d947ded49329e259942cf872f0e6a158c50a84d92d29370e6e1901a9dd715cc72ec59f26c938fe23b8397270a3c8a4a2c6df128938ce07e96469b87187c31986311ad9365640d958298fb3f7c0ef90d297173ee40ef9062970f1db49ff8544833f492c0cf4b17a02642948859175160b26ec57ac8a3114e4fb44478aedb21a0dcc5bb419fb306342a046c08d033d2b6e72a8aae8e8f62e4a3a86108e670eec0c28b2d0e661d1c195844e95b32b6442c8853162d2b66583884b160924de49b8ad90c7618ac6c64ad3a3ce479416091fc95a32b6c5688ad30ce22bb256dcaf51602199456d4acf9b862b3c33586671b412b3e6d586711bf9275e0ea81bd1ded0e064eb8381038607648004381a35a0734809437f87020dfc042426f8f225e9c71f826f06cd2a3e11a823107ce12021bcc379151e2b3c88481c121ed2b3e87781cf21cd2a3e1bc952303a653121bcc379220643bc8994379aa46487c0de91c8801f003c1bc4a8b95162a3c8d681c922152a3e63e81d521f12a2e8ee914f037a490a510d6b51e31283e78d8fab03863bea4ebd05923ba06fc9214917922e07040ed8ef6922f3dec0e18eea91e35584159839b07811fee0b7912885f3397478e429f89020a7c17c46798cf2275c3fd8ff103be439a3fdc1cd03923f1a37ec51d2ef11bc656086cb90a62ad2143c287122d12468358fbd038a4242225c44b295a07c40fb915e889746ac8b98203248510de07e94e886431e64aa342df9db64dba167c43f068109ae0c39722808b20fc0228739026b205c0c24045808a060440b8843107e489439c82fd1859011613580450a7e112a022c0450896283c02295190896520429182cf04d60b7c21b849106422a3c29d813517120404a8c8aeb0d96478209aca3720c21af4359907f03aa457409a93d288970b7c9eb8b86859f4f5c022826b05be10dc24895190896520416787fb1c6614ec3fd810115d61b2c378922315150b3e225849105be1404b3385cb059d112e5c382de808b09ac16f849127ae1404b3380450ff652c451040458bd252c4080838507160c6416c804485bf4f5c13586fd086e0b7c24895192c32520476d42df8dfa09ac225853f05bd112e9eb850104d61bf408184910b9615dcb238535059e23c4575844b294d0b3ea8c964b059d1bf69eb826b0dfa14fc8c048f1812206dca6981b28dfb20fc397873d27ae09ac8ad8843086e124437e85e90bce040c2bb88f115d62b3c306858f0f623b344cb97e3171620045b74b8b900a3b6c16a89ef1cd92b3e048883f0e724f5c8ad9519102e172c0da812b02523c2c76d82ce91e309ac21b93d7107e1cbcb32873d2a32456c24885cb0c224e0c51b82cf967a2d0c5a482cf16811bf69eb93e304d510de13580ff0316124412b4045a96220fc2f380450e7e4f0c3d983ef086e64a2248c491031a1bf4c82947f0821124637e88f1092238cc9a38567159e1bf4478849104d61554b618231012214fc7198a892a325204135810324464c3c99891e089232b3c135849111e21bf45c58d951b5a664c2f54e33a5b617aa6d6cdad089d) (ReplayFast.packedGroup 6 0x59ec291801100c614dc936853d0a6617942d4808b223600540b78fcb223a4e3c83384c7190d00560268fd300ba409c817848b0d16005202ec067271e074412388c1118624b49f689232ece0174856406780ce1bd416184cb03a224b4cf4408b8b7a49b47e986c70bca178c7198ea70a8e56ac15a808b00ce05bc0ba8eaf07ae445a045d02f0d165ba2033c04d01e221ec03388c71bea4472031d029223e49cc078816f03a21a2c124808b118646f49f69767151a089c85740118a6e148c2f1967b0b7a17942d480f50f3205ec099801100c605bc7ed914520de454c245854b11265cfa008c79901ea3f4c08b905d209e3f0434584e70a960044a134117809a1e641ba842b09ce045c837854b22a5045e0e89515022e230c1bb99d488574a8c2a590c086eb1e6407a842b033a0cbc497892106ea0ddc9f6888d16ee291c837442ba5464514860868b1d1d04ce29b85330a7a148c2f1967b0bca38cc7538547056a04cc0b781751d8244b41ebc5570ffe26c404c8c2d04e2174a099cfd3065e04cc827432f809a37e2099d2a3228a1a2c0e8808b026647420bdd14920a64aa40b781d12a2a1a2c461808b27da475cbb390c70267089c54641199c6603f42ae89d8822f03d49d4405d8916133426440159fde093a006c083213e178c2d4817b001a23ccb3d89c70a4614dc00a89ed0092017490690ff25a6480c4dd84ef114e24c408b80e92236591c2a3855b22c9045e906832f10f647941d8933a80bb40543cc910d246e26ec4538af51262429c71985470ab6067491e400d82f6020c4e3800d002b07a476d8e0d0a7a38cc2ae80970aae268c21585c90f62526a006c083138e14f429b86c70a46178cb3d909f0c2e172c2d4813313e2003407480f12236591c7e590270a8e156c086805d20510036570800d20620744892400d82d201247e98b5f1f96447427782c310f6229c0a38143001a005408c811707ad0b0e16182c9221e0ec488b43d789de3aa4756804910f253d443a8883124602bcac584ab05f6443c3e693370b4644444a583d710f93fbe27788c3118a248c43c86fb09552d7e0b4804913760744453902709de0cbc43d901705920ec48104ae182d2091c4609179114226ec7e549f182d214dc2f1967b213e3f4c29185a901ea1e644f88ae11fb645145af824f0d16454a5afc0491182230c463888911424fb40a1800d015e0ddc1b9887b16ee139c837907f22912b860b485a91376074445088c1049e1a2c82e49f182d2091c460917911422d7a4e3c6470c9e20642c383218f9e2b82099d09f21223fbc078832121aa074412388c1118622249f68897026633342b980fd0a8e5cfc83b432181e2427c3cc90e503a2545446088c311124fb444b8133199a15cc07e85472e7e4222099c523015a0034099417b8106427c2f185a902f623cc4f88321138d27c6b3d89f1200e467487f89bb1146229c9f6888f1262400c074911b20ea591c29b85470ab6480c8b2c19d2409400eba98523199a15cc07e85472e2a425a4f8c9f10f3246ba4f8d01501e6400c4f850158f324052801c799202a071488649f18f32405488689bb1146229c9f6888f2ea65b442918373199a2ddc07e90a691e745dc3cc916482f705ec8e18799138d05ee2f180832cf616a40bd80e901e203d488d96470afa3fbc7f985470ab614dc08a902900ba409a0bdc083213e178cb3d89f10b52400c0bd852321f505ee0bd88f302d2091c8bcc8c1118622849f69725028543ee66680fd0461400e54289f1a88227c4801879928e127c60e881bf0f3243ea479c8f3212227c25b1c647259a15ca0bdcfef02d22d8c0bd8ff296c72d8c801c79920053fbe7f087991fdd455e4298b50a12305bc86a879921c941fe2ad8e3296c705a40bdc11502f6050a5afc9bb1fb506862dd85bd09320682583d9431a852c0609195dc95ef559c6a1408381062b56b2a93d71fbd145e71988850a2e15ca0adc8170302056a512ca25160e19bc57b4a258cae198c580415b985a2b540ad44bf944a2d7c25f8b629d1f05bc74748cf8c72233a478d86130d11af6aa488f0869b0b341a640b181e602c21d3c1910d790e7e1cf83a6858f0f8c16343afadde0eba7dec4e925593dce22a8f7291a3027c4684869808e21a2504c66b141122ee33688ba826f059c09b4ea182ce4ca20bbc16f02ed3a6e2ef963a859727f474d42878e120a1a133c2cb04cd2df60278ea08a3314645be40718a0201c26f8c2dd1be13d76a7f85769dd7148cce14ea3902252e2747c0f127e939fe17e8e7e89af0bf426b49d79f563c5c0f88ef68a6b3aec4eb8f1685bf45e47f2427383ee07ec84241359e0a3a3c0fd8f5c810709cc2f1853504e6020c8ab91d48107020c2f293cf1d464f5c7198083026a205c2dc827310020b7a751c27326c916e63ff85e513620f7cb3e4273826a1ffc2cf96650e6a1cbc13c88151002178c57085b923f504d61398ea3026a1ebc40299cb216e591a09ac273026a09cc9b28ea3902a09e40c24dc3838606fc7394b8783e207ec8484ad9a80a31a24d9d3d70de112765af84bf24a509ce17e82730bc6127429ad0b71109127613990b70ae6020c2f293cf04e6455c2f1857b00d212746e184271dd51276227849d1032161c28a977b28863a8a24ec1b71b8509ce2f1859f0afa15cc07e8fbc83431794139419b8342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec2de8155046a46049eb87450e661f0200ac00d00ce08d400885bd01065b342dd80010ffa141429e85330a6e046400a86cf0132022ca2086f081334f5ca8c87b4811720543e08155151e149404e857a80cf0004006801102aa16f404185bb00a21ff408c8815104e1f0429985371c66155c24c80d904e200d200ac81522610046008808306620262008c0830132003400087fd0a0a0044323864f0ae620642c381a70356182cbf088270b9243bc08b401181060004006809900ce446c29b853d0a465cc40f487fd100217943f785050b5208dc2138011011602b4292881530de127c440942103761b0c0158121002a481452f84e72405005688d8fd3161e47c458b80150486068484c4015a2de41cc2a5801483434b7484a401181320034041800100ce08dc2138451223614dc29e852310025cc458781e90ffa17943f785050c2e10ec2d4808b0a4a0044056881530de127c440942103761b0c0158121034209241289123271e1a2c67f41a1848e094444e81a1048a093c345912b25ba4452128c1d113762284460824f0d1640dc96e901e848f3f4c7ee825103a2438c86d90dd048e417a128cfed1fce3fa47da82478a960cba056c64926ca538c40c8587288620fa008c523032207a42d48247256e1bc4461881530de1554a8c990527da127c54e81bb05621a2c0438011015a3fb2124cfe103a24352122c8c1118622249f68aec834341a496e906482b722245bb406780ce38ca090cac706ba1b743c9408b8a6e14cc29e87fd1002179428293d70ad2019c7c68237011620642c381a703565f8408b85c88117109c32488152842022c3c885c909021efcce041178ab23ce42e940678a0a17942b48f8d0a7a1ff402780671d4e157440a986f05ae3c2cc5140a190861bc204cc00d21f6020c0008801001a58b43248815104e026204ec0690846126440a86cf0e1e02748a884810c3629ca04ec81504ba0bca04cc233046238cc9eb80d901ba0a7a00ad16f065e45b2008c8c1114226ec8bc889c801b00043fe8083001a004470680b10c8e193c016809f013a209c3a581210b0e1b0c2e44011801a2d8c041400d80021ff42f285050106003429e80150e1e3a9c08b8e0d01625e5c3c586db002216ec41a97008023546400886432a7e06dc38d80990141045e04180010ffa045c00085e5001a0054753817b0a0a1c3c050d5190269005604180010ffa056c29e82d70a4a4f5c00a8e0d0162025c30d97970f2202847919700814304d404cd1512165005604185370a4a00049eb807b00da1ff40ad85330a7a1414b3d92cd0c92205404c801502f604d204cc5bd03420264bd380a08133155c04c81a082f70e9c3598f5303ee41c20adc26b150e4922006c0010ffa020c3b2800d0b7614dc36781171c1a44c2006c76500021ff4041800d1c1a02c401697970d860044321952b268206da006c00101061c242f28ea70a0a59ec00688150c8606140bd90610d663a9c0ad89e315662abc04285690de22ab4a5883a7007e2a6a0bdc00d01061d9400087fd0a6e1b3c3848701100205ea121cb0f2236219c58290fc82f72d144298b51075e112414192c6801b0034041415b837a276a09ad157168904ce0998f1b1dbe081c743413382663bec0fd8e84826707b40f88e9e826306643424119b2b6192208bc5bb02420252058ce0d093e06d40d984292fc102be0ad884281171564c5140678a6e146429e864910323a440d692470aad00060008ad4802b157429b85190a7a4b3432488150aae4e4c04c82ef1c9600d41ce812c802317242c3864880035e64000400dac5a1922000c5e50bc6020c2d4800d0b7616f40008011213e59ec4f685230a6e48c400a911b00ce401c90690ff2416481490190970916152c2628acd098e24bc44189232ece12ac09886fb065d019e80a8799247a48dc8538fc9033a24bc49093ed111a64341b99624802b38cc7538547002a3c1490692052406122c0ce892f1246562c89891e4802b0ad44f6901501e61e64886923d246e0674566832f125e05c409893ed243202c416a91ec800300342de85bb01060004008cccd0ae603f43a283210c9d00062f180832cf6003484f86170a4614f429b801103d2005400081350b720bf4402405d82de05d488b40018b7a49b40f486c71c6603f42ae95ab000249ac7b089d88003179475382b51c66151c2de805d0bc616a40338001048a5ba2033c2432dd100060268fd3000221d419793ed204e44740e880ac80bb07a47a8927303f607f4857811924c900560f48fd30b7a16ec2f285e30fde10ec2d480f50f321e5c00a806700ba022c273848b022e04cc0bd837705720afc0578883110e2484492899b099212a425587cd0d6e25ec4ba8933137a4c44411885f0cc249447d8913082f7045c24584e7009a03d456f887b10f221d446389d31106248c05784ab06021f3435b8975137a208c0bd824103a2217c33b915282f70944bb38661219d04ce07a819d065e24bc1bb93ed015d045e82e81fb1f8102be0578a4725f9022e95181fb218101767198ea70aba151c15a832f00b9019e0b781751d8216e4896405d81fa07a47cb92a313b207f4948401583d23e7c95481fb03fa431c08c92948023148c2f180832cf600342de909f0022018c00a9031224a03c40e8813324f658dc85a40158106427c00685bd0bc6) (q (ReplayFast.packedGroup 6 0x521a4cc47192a338214fc29f1ab50d1678b81bf1ce90cf6a189172865f329c0cb8d348643503485142f3b3ca327c62e841b1a6d0bbe89e91cb038a411a16acd8301522f52165c2c32216404c0e291ac85870b0c87c81bf1fb10b0e0e881bd20010a7e9c58d1684e71c646ad426fa85a09bc0fa81eb239509be8af81ef231509ae135920901e64042135c0f501e240b2058cca7315a318a041c3051ab9018e058808304f2020c05880630002190c123c0090d5207b668b8d4b094e33c2031c00103da35042f280832f4a1ce40008063107e2fca031d57d00c63c620f6c0b10892020c39c883f17e600040f68f3504dd07b639c883f17e61ef435486ab0bc6200438782d127d609ba058c0011a82020c39c883f2bd62fca031c66300c5020e04180b08343160ca3340afa19607b48ee4083810611240418447010602bcaa28272815b065c76c4083810602bc2f193d72ccd020e0008d17015e091c13580830f9e000405685872fc2357cabe8ca716962aec14f81a108ba18c4321922a815b09ac00080ad1abd09c622b8c6284d709ac05785e3048e1f3c13894a9113d09ceaf594ec815f02bc058c0011a8102be0578449015e09cc000992f1a2e02bc139800127464f5c9cf8b4b016210ecbcf883f2a32210c631877108a2357469a8d051aa630146179449018e0a4438f834512d502c605886570cc236a2058cb790ca62d82057c0af0002345a057c27301621f3c9eb85e300020b0c2c396012a320b2c057988107790b2e42193d72c02205c3e79923104e5f84b1f8587045244c487786cf0752524c374862c858709cc058800105aa1f3c9eb843b13e652c4421861708a2329c69a8b4b1a0a30140cc8fc28163000416580b105de345a058c2730162525c16142ef859609cc000843b194e2d2c98c8d5d1a6a066432b87cb0b0617fc984886f2b76270460288230f1e1c7c423845113850b2e0008d1704e6000417789fd0b0e155440b843b194e3574602862f0f960b9417e8335059644c474b97e118c606ac161838f08a614e4cb884af0eae352a177c27300020b5621d8555194e301469a82d53126266216ac96f278a50d4c828c628587161c16140b18a2a161c40c8615089e0bf4898861b01610b0e327860c857303f4a5b42b5909a2d3a149c40d010909ce00082470f9e09cc2c397e10526365451d8e4e853f329c55d8d41169633c422e8f93089a2ed2149c27313fa091c3e797e12952161c13580010876345c6538abb1a8233c431896ef066a3a5c1d48bb518c650bca49996905c6209c3748915130230a47698d4a84e709ac1238273089202b60008d17194e34d455d8d411696395422e80ac84e709ac123844904e320540c280012dde0914137cd17194e34d455d8d411caa318c22b80ac84d700046af42518e02495a122c1590489091e00082468493329c22d8c04848f56b4a764245880e3cd471f933284870ce41bd40ad8b063d8a045c02b2aed018e32a8b7880030004280966727ae0004280966700c628443a093652de202b47be808a8343108cc32848282430b9439641178f16628a04ed6e11a8d020e0c593c880c70004280889f2cce144403188150ed2020c2ae928d06a9020e00085012cce227c2888063015a042408b8501010602742fa411780da0154978838a82170d241a9874a815b1c346d3887e813b17940384099b0c609cc8cb81f32195022ea4985f481071f3c2fa40638002140485b966680bb081c84e4001800201740318ad50a021ebc2f2801b1009018e00080992de2017439c87430106018c321883f0116042a031c08300020174280967b00c60264bcc809d022e5bc439c883f0e721d0c056836506ce109ca9f84772c1238ca08bc7bb0f7a04b47a489b30a021d0c2bd85172cb50276000805d01065e6404c96f10a02018cb3d97cb0e721d0c35487af0302027441f880500360ec458186f11cb62df4085c367015b2fcc35486ab10a64544b748f5e813b14040c085f48133000439c8067907e4d92031d09f2d9d017600087bd2cea5a1cce58505010a017400099cb2cea1ce403182610f7620fc2e4810b02f608c409a406380021414b3a99cb01061ce4b66883f04c259ec7a486f080bb5cc47784001af32000200ace71275d003642d8b4c8003000400685052f7a01fc38995191fbd00360008505010659ec006401183fe6774930400d801a00440ac81550b7a020cb6685bb00a200043fe88010a0a005411382291b2a210c468805d0c8e2064bf0857323f6055c137944307d2018c8a891ee80c720640aa91fb288601442b9826f108645440ac815500a215cc0ab826f07d20a4c19e80a080bb0004400800d002200541148843044e446c3fe85bb010605640aa85bd2d9a1794282805d13da018c78291fd21fe482c902909702e2152c29b913124062b4c197405d8002003400880150452210c113808302b205542de85bb0ffa0174031cd9511a214f46ca9365102a61bcc5187c128864544cc783630f1614945e5405d81060044b6685371fa614f4000880100ba148c00680150452210c113911b0ffa16ec6ca815902aa16f40f485e50a0a02849b28063102a61bcc5181bb226200ac4958067056a0b4429283630a8e0a4c19781d1204d019e39f870f26962d4c7dd4015802a019c045c0fd1999019e000800d0022020c00a87fd00a2) (ReplayFast.packedGroup 6 0x2a7c52f825113950a9e1538d329397212c4e589df98c6345c22b99509397354c6828d170ef6130c3388581139611dc30e49cb8ce2130c12493df080e26d2153c4c30c3909461288d2d1a5609a64258d2684a30fa41348d65195a56dcc458d5f1a161d441288d3b0cca30bc68e42518ea2342c68e87cb0c7624bc4df89b7127e4bb41538cf726ea2a0c5dd88fd093609446a842a7948a26e4b258a2d03220aa46059435294a31a422882a704fd09a61f48a1504d2105e9bc8d5c84d309a465542a98f160a94373426984d2580c3f28d0932fa4e0c69c805f15f6114422d8c09055209fa134c8190fca203c3558d1b1aba342452085810eea09a49ef89df1396272421d954113e24ff46a786a30f9a269c1c78417074e4afc4dc850719e909a668493f108b6302412e978504d228b46a786e919ea60c4b7649df8ce24f7c4e689c9127e251c9648a7f31ce33d4c1885070ea625b4aca88fd097630244ef8d4e94ff592c0c88f2f2a6230249938bb894e734244cd8d38942b285452fc84b194d291e64c962b193d285654f844107d2212c68b8a3b0c761604ce28c63080e56cc79a8ee10b9617a437487051a96119c7368cf093e30a2c5c149a3909634d24cdc665138d266635188c78f9a22ca30ec7e904fe2c6c99943e9956a04a657b88c707d204a45c0847527464f5cae08841108e1cbcb3286171a5e20446a08cff1a7e2ffc5d7861d0a1a1d5417098b312d504a657b88c7133626641f481290f9e155440188070dd232841fa884308a2317c5ff8d3f0722557a4cdd905118d2666a8c88c6924b16b42d591908c3b3484c988cfe87d3231c30e8b8108ea59041f48e051c72386c6ee8db131c621bc4e095d12a4e2f4a1f4c8c70c3a2e0400c9641124a0fa47038e1d1bbe266c6d98e370eee523c2868f2a87d318744638b812c8211d43a8952707d23f14b208b81133124964d188c68c3b2c1c4638925142a3514650855510861144a8c89f117c2309430e8c1c93e3317c5238391122627c46904a47a86a317a50ac47b072e09fc999840731fa5b3413383c493e33444c488d3e9337266c703499993323482463cab5118e351a4f6c50d26c264c24b3cf81136d231e463936508925fdc4b389d92bae4d04ca78d211a5e064422886171b3927660d695d687e7608c1f94239835a08e473748c79942351c4f889ed025227646888baf1caa10f4ad988c693db27b46a34a0d8f9a02e24f6c9ed13e329fc6a149eda6ca58fc9b2812913b234443e795b318be33ac5d799690c7210f417180a9122a4bb42948d3d13b71d8c76949d9adde4d924e9c3a30e911ca64098728938f065cc2949b38b0a6252307c0950c1d26c63e895ce934711d4420413da8ee04f24cdce1d0cca36ca4cccd2f0cca33fa094c1290bd525ee70b8aca92f30474a2b497192e23c524baceb11e0d259e3ba95c692670b1499e492f88821d443e58822925b4bd46a049259a8a110465048d191a24f7a094c129008a3502491cf191d7a074473c4921884e1202479ce1f170a40340de8fd09187113c1cd8281078904a655a88f3025245ec9b289210b3e36e4979917b2f424fec46149219242061c28085ec9243191c9fd8a8a913b190cbf648938f76224a09ed101201207148cf4129956a4d94479889d1a825cc48bd92f31b721f3c490949f0b3e185c0c885cb1a42351c6978d110fca1dd4ac68d9d12d211444ab93a7027a08dcbbb8129031a3a9a094c13d08a210ec22481bb118e04a41f649218c8e58743f8489d91e64fea2d3c89d0b4d23ce9b292f332023332468d2cb1e5d231e6908d471a5e328404e9574918714fc165489d9efe404c0e98fd891271ef472c98ee910703bca1d487d8e7212942b140d1a696034243ac7b11009156640c87350e7a1454c1d41eb8ab207ac91648678b5a16ac8b748098db6468c10791548d8b52c43624083a68e020a3c9c7930ae51ed60bb90d1220d1eb68f08d4b12f2356a3c9d199320e0fc2399c08100f215ea396d79b1efa0b6c404471f89f6546a363c6930d8d15660f585588e370e5c1e14273b32a09ca384c45d192d1bee4d1802d2eb11bd6506813f14a507be37a81ef337d1bd68e681f9212507ae0f5927522c207f48ac46dd8212285236dc203041245aa363c68723590f9e09283e702c507ae0f781eb23191ade1e78de28d674c348364685a0264c2c7df41f3a17e46340f9922c8c6b39ac1e1462d8e061344a8645f5a01607348d045a58b4a335459984631899174e3ba8f9c8b73213c6ea40ed81da481c850921322e250ec8fa4559a35a08048ba45178f720fb2265c4cb0a2d152e31a8631184114ce081961c8a2f318c66e8b8e8997318c22b84ca899b0bf4abc44cb88c62cd2076c4cb01ea03b485844cba40e03bc85044c989f613d424c44c78e6e0d9a262c6931f4112be94281d9243512ae2c28ee28953196c728448b835a390a215cba908532ec42538ba488470e5c203931b2b31106e2c087ac87d3351455a8443175d0dee31d8d1086bb0d741bd4293881e0a4a1ebc3d72a822e842218caa87af2a9454b843f157d0ef6040999086f70dec343868b247d0ebe5f48c0908822a6a174c2e900690d76341835c874f0a04729437ba5561a4c92143758a1a259cc99435d8d1a1a44920405fa7e2017c63343558fce316a1a9d0a5041645d200ac2fd0b0e))) (q (ReplayFast.packedGroup 6 0x33dc5228753098221fc015802f0ec652aa43fccf71a1634746a8863908131a8c6214349b2021904204862d069209f2316c43b26390d2605e99750691137e4278d068813190454994b5017a10ec0c881ab06922fd45fb8bfb17262fe43388eea86933cbc48a88e1069223445d5950519cd0d266719505174d0a6e4b5896f12822eea13ec84f180d017e3ce86028083010402f8caa84a31f943338d6e80bf017c9eb825080bf010412883e9069209f420b829b1aca34e40cb805e85435b341bc429b8ad61e4406e851b30260154150869b2eea3b2c14d84c08543604c2b5856d0542137cbf3869700aa23ea152c2fd100d0a862b5856d0ace1d246b280dd0f22206428d981310fa102415093f113a218b415282312d9a184a152d81309aa01543c88e8925d60a94c1997e50edd18b606e851b10fa1e4429993132c2608c4014922728d11026227928d325a0bf421843eb8f2218b41508eca84fb09441a483e90082105c1d1827d061e1a74ad9427d8ad615b41d184770a36604c9cd80552fce102434b880710161ecc3e8827d07d51c0e43f8e628dc3230450144a5872e0f121a4c0410692105a1d7d3dd30910d261f482510082159c25283e904a215ac2b6804106921a6cbcc92cf0f62290450d434987d209442b585670ada0104370897b0692120470c8703032214cc4ef829310161ba463389ff075e66624ffc915131665fa4efc6972e62515a1a4d3e70691272e2b685e90ad63e3434b92cf0f7e130472e8e6492f71b84ad98697259e1eec4e54703846a08ccb6689ff11e50ebe3818bd7075d1c0e797897a8dc3277c2b384a489a31e2426887030dc1017e695805f1a71285611b92ef0469277e2b6856b0e921e24c6188fb85fa23ea4e8c51b0f12158c11b823509aa5b3402181ab2c3a41ac4618f0e8e931e24c6186971cca1304382c705053a5c62371ce891c590c3e23b80dd1c3208d4187823685430a8438286e289e7389c71544a5b2fa35946958c091a7233d422d86291c05010612893d700810a26672830718a901063a48d5f0e9232b43a4804104a20fa4adb938718d234b468e83910fda160450a86a30d4a35446ac856d0fa213cc3808289094923ee149880690e70b8c4398308913705fc63b43db8722552c47d83da8e9301044258a5f13be349a252cd73100501060208a5f195901060208a9f2b6d0c3e44081230e91010612883e900820c3c2b38cf71abe18f42528d1d1a7624bc9a798a8894b2fcc4e5430f8882212c187856719e2349c68b87cb113634d4c0984a513950c3e4258d271476274417e88931395010602082691a5901061d18441061e27446af8d3b0ea2065c68e80410a1227b62b38cf693a311044258c05065e34d412489d11e5d0c3e3c486ab1032146cad98185061d0e8e9af83a2861f5304791830f089d1ca635189ec8c071e9c3d087a90e52180a494cd1f17f63434286866b0b0624a2523cce925c62fd2509c7e519fa58145fb497baa962f9a4a6c9811ac6342c6ac8c8b0d4a1df49f0849b32323544a9c8bba916322c46a848d188b6234243bc8491a0d0e96220863d12f509461f48251074a21dc4a68cc91972333c509855517e1284e286866519b61ddca8c9905194a314c2618989852226249b3494d90ee25324dcc19732c12536a8c8d2b1a72355c30e8d0890ef21dc655493ba98e358243bcd2b1aba210c41f87710e7a6414a8c8555008a29fc31f88131aae34246048c6719ea1a9417282910ea6141c43b936b26cd0e961f48251074a24ec64e85552a32641469384410ea2347c6928cfb17f6316c0cb850d07225aea49dcc9d107e1554421873d1a4e1144220804514fe185c31f8e1719f634346738bfb0f962b2a1d2c3e904a226e41d28555320a54646528c4919322fa4523829128210e966539519194a1fa43528843107e1dc439e99050aaa2034022875114fe185c31f8c4919322fa464d8c9709860a443e585810a0e4d9cb938987071e24ec4a6886b074a23f44118ba1194610ecc8a44e189ea13824dcc3e904a226e45099905053d284e4dc84412a32284c3f685550ea2203442a8d07180e35541728453333e50d2509d90510aa31924dcd9051372210c228951914e62a1c30e8c5d32a2343a4dcc83f0e721cf44218451320a54642aa8441102e2a346828d170f9618ecca88e17191a284c5f284c3159631ac31f89b9145a592c53f928929c617a42f3818511865f942b88e20951b20fc3b8873d10861144c828555088201143a88a7314fe185c31f8e17151a24bcca889b717ba634462a4a8d97f2316467282e5286a2bcc48a4a879a2a65446304a7faeea1a7a539ccf932a2315a128c2511a5a0944695825104d11876261877d0cca1434794899a84a318741288d649397206420384cd1e6a56cc1cb858d19ae1c6c7918ef1089e376ca9c97ea84a3094430e8d5f195a272cadb4a15901a1f2c31d9557125d272e6858d591a3a18ec49789bf137a262cc48935707221ba479a8c688c3b272c6ae83e904a2272c9bc8cab1b7a18749ed8a7327e6342469c896b0a1a573230ecdbd103234243388d570986187421d93872a820bf444989b527e24f7c6f589cd051e251cbf2896d137233d24dad5b3030a530230ecd57098619c450a8c671a361604203861d136a30f250ac4c30ce2115c9ef89cd13925e44964935a9397) (q (ReplayFast.packedGroup 6 0x32c431c86412fce52d4a789665096e06ac66c876b017e129c6c28ba285075e3464c8c9d192e326c33886390506327c4ce896b127e251c54188fd12da126c651829b89861b64a5d428399365e3464b86412fce53c425b87d3194502c602083e901621554c8282830536345c20f829f318a25bc9e28197108620fc228872f11aa10ec056954b05ca2f9220fd5a11a690a6e6828283b20a54642aa95a1008a1dcc12e82830536107c0cb98c50a1a25bc5df93c508520c1c4cf8c06885363144b5898b18ca5bbc5cf99791735107e62e82f3860e34da14dcd0f032e316468a829b32c2187460d429b8c3a372a141c25d320a54642aa95a10506315c1838d06850730446c68d9318da26e46c7425db20a546440a87cf107e5e34403824990061cbc39c88c911aa53741d483b125c21b3a058c041102a0fa412480b105060a6cb7799931a160bcc6c08d3b318a25ac4b4894f1a5a679467b825d12990bce40999ad1bb2373463c8bc91aea271c286825d05c61d844b598b31bd90a6e14180b12f1a357cb7782f30eee107c69d8197318a143414d441fb35a37646e68bc91f1635d2179cdaf1b2e35ac5e282a98c4a3e42141c0b105060aa41798d0d19f61e04b7799931a3e065c312850d175634a42338ce685e709240588283055220543f28d050f0219c420f85812dde664c1798625318a143457d896908ae255c2148625032e356c5da84678f8e10f43018e00885333cc62a94f304ba504a179d9932dde19c440a88131a6e33a41798bad0a0e097417187611a66130cc59895929e5107e3c096ef33260db66878ce5175218a421e82e31c021ea420f42a99a0a345c69387812dde5e343f286710b0234d40cb8625318a36744b5896908a2115c4ab8cf1054e2e5c21e82e306da6462153d5b32666172cc7a42838162092414196ef0b72664c42784291c2233cc7c88d3685072054bc696ef054e384414142a785060aa423382a71a3e3e4467342a785c610f415384df1f224dd462e893925da5f1a26fcce918aa0e4420f42a78b0219c43ba84772b663cd412e85cb0dd20a9c7648f9119dd119e3ba8bad1756065c6ce861d08ae2ecc12e8b96855333f45d38f9119c50a0e3ba8cf91a1a343ca618ba9032e14b2058c2a9016234746968d6304fb160423340b18c820aa4124881504fa345c6ad8a3b1a0a02c469384c104ba16042e797f11aa63b2414187ac84fb0aa42dc827d0c8202f42149901017a137c338884f296a33cc0d58eea8daf18e49ba4429909e2eda154c641017a5f9c124978d29e25994a5a84b70e9a6004154842917b6391c6f999cd1b1110a6bf384b71a3a10a43bb86d68e5318e44bf83088daf204c5dd82e310fd10a66b58bc5339a36ea154d4b503562a4c21d97e7096e599405e82a90852382c6bc8dc9339a2f32214c7350c1a15fcbf384b7017a345c2148db7178635a46c8862d815218e482542a9acca1d3405e87750552343467d881319ce2eac691863908130b8c20442a9acca1cd4306857f296a06ac549843b2fce12dc05e82a90c5a10a633884290c7233b45d28a1d0d461f3417184c111661b5c62a44299f4e4a8421482e31dd633b450e84c10dae1f344598c548daf11dcc5b462d8c5a338cce68d00855333e4338881314462ea46728d1309820b8c35186d7274a345425d82a888cf173c320990129e2661467b84671aa116e64278d188a5b2efc4cd427d909e34a212ec25d2fbe125441a424984fa14b42dc8c0b17f20bf4a7f8bfd17ee1e04606824904a2309a2dcc52d0b72664c1728d0b0f0a35dc67b88650ec24aea2dcd9930b7102b631280ac8b7314b413e85b90c2e53c439488d10c4a18e46bd48d191a218a467248d188b635b46e28dd12fae4f7a394ccf90c4a18e46b345b984fa14b42dc843b087a4c043168d170e525bbc5d5472988b61f942c093df15f62734674918f1a6118b6b778ba68b732504494845b27be55d44e492c931ce116c9ef89cd0f0635ecc8c8bce8a5b640413e852d188214b432097e729e212dc5fb8bf917ea18e45fd8c010ce21f4a296c27d1abe18b432094b5032234144688d2684fb664c13e4349909e34da13ec34912f614b413e8c191856303c6228c31184657e433287c70b9e5d6ca80947d172a63dc61d452d96f60b942dc89d119ee1d4c21e843b10264c045e886290e5262a429696ef17611ca66cb8dcd0e5237a24bfd38926e916e65bd85b9087a25fc3a9843d0876116c1729301134a277c0cb988f0f3a2c424efc6390ea6116c509850713be213c9ef8dfc93bf116c4e689c9127e5654964852b0f52072c9f449a588b626940cb85090c525f6470186a31b8d2696b778bc692ff116c4bf8ce919c6339c70885831d6925feb778bbc8b73116c17289df0ea627fc2dc8a13109e2b3c6fe897f0fca4f7c2c0879d0f522692509c84f1b5527fe0cb85090c52017cbec49df93be27fc0cb884f0c4a116c1728e031db236824ffc84f1af9277e4278d7092f70d245bd897b1aee274460c8c2b181e30c4afc86652eb65bbc5ca49d185ca33dc3a988659a7634740cb886492f725ec5fe8bf517ee2fe42c1866b2eb65bbc5c9497b8f9e2dec22d897b087610f4adc8ba517522eb41288baa92f7116c172894112521f9433893df148e27243a998ff12fd25065098cfa869364041a48b7b1816190417297e71026) (ReplayFast.packedGroup 6 0xfae223878931860e64ab0994d0d9a1c142078f7687a720ec78743a388c2259cae842ff89aa00d2175d39f05e5079e179939f03cd0a9e69a88551a6d079e1758d6507d60bcc1d182eb1a560e64c0181912fee10ec238952705fa17dc9ed88110b0a1f94684850d0f0218144b5896912de21bc4c0894712ae22dc4e793df082e0a9c5dc8d5d092a1d54633878b2a261c043748d4f0d46346c9c187cd1ee21ad44d382ff07a6079c2cc93a68b23361c4278d8a892b516c2a643eb85d60e8c1f58d64854f11b415343eb87d617dc9c143eb8bee4f6c69585850fca3424c988afb12d2255c22887e5061e0a9c20b4355aa4e615c22881911b390c3e604846118cd0bae1d182f305d60c3c6968d0b0cca5fdc1cc9803032211c4a93843b17764abc68e430f85e60e64c0181912fee10ec2389527061e33ec3358bab255e3432187c2f30732600c3158191135a21bc4e0884b08e2549c20f42eb87460bcc175830f1a5a302c685962b10de270433283eb17750c3e1798d0b2a4e111ca65985708da06946968c0b2c5625ac4c5898117e617dc6a88c6913aa35645968aef0b2209d4ab0849532da5fba175c62b061e33ec33582eb17f62eac1aa83eb8a1a18ac408875f338e0fac3cf896b29110d56335850d102226fc4db89650bfa1e9c30e8baa85d70baca93844730ae17bc22881912b1221bc4e7835532650c3e31588110b0a1f94333884910960c3c286962b15f625ac4b4886f08a2255c4e095270c5a301c3018bb68c5b11443f282a7180a11843018b96861f199c2c2862b17ee21dc1878ba70c5a574467c462d8f061f944de89b712ae271441e845108c20a9c62b430faa4e615c2288191061d18763af93d08c071d7c1f5d9c70f3a4f421d1c2f307d20e8c69c8d65035a08e422898eb30ae34ac6848d1b19ea2ee49ef89cd127e1b5c6ae43a385e60fa41d18d3b31d6342c0d6985719ee34745dd95d1137e24fc36b8d5e87470bcc1f489a3073206b4c758239321e615c228884b07d60e8c3c0860327be349a301c9c910d6180cc1887cb2ba2208c3ae8ba48c07272443589cd175233945fc875f05c218f4c5e8af2883f345cae88bb487d710ec2218a011cd10e8e4258d04861f33ec7018bf6861306b47278e6885e702c49eb804083cb0b849c6404183ca32b40f28c9d07d2010405881e52dde0bcc2b38a191742325c64d85810612327c333975a86131e44320851b259e5f9c1f584c10f7e107c28542f387d2010405881e52dde664c64d8ba117d20b843c18c970ec2203c653838506e60bcc64f86670a1226747ac936085e71904c5c9801070a326c5d08be9194e325c1b98a71313109463ba825083cb02c49eb81e483db31741798d0e83cb07b40f28d2c84bb0b8c18488dd12ca4bb498241e583da0fa402080b103ca5bbccc98d5f177633dc3aa89b30c521424054935283db09741f4804101620794b7781ed33260c3a0f6d6ef03ca18940cb89ad12d625a4cc988e1129e0e8c645884f093607b45da8cf10ec6576c49543a383ca5bbc2c181970c4a26b4cc9866712de4f141d18bb519e20b8c3b080a9147a1424bdc8e7710723bf21d1c7e503ca199c0cb8625135a25a44ab99930eea367422884570c4a160c1d182a7176e3e4467943a38c4a2e5c7c88c5484bb09741b6c84f1a2d0c3e0cb8d2719ce2eac3ba862904fb1424700843d00bd097613e83e9008202c40f2825d1a1a5e3468b85f70eea0db212ec25d04fb16e46ad425d9a1a1dac46a843b2cca185c0f285f70fca199caba92e308ae31645fc869b061d07960f2825d1a6a190428d98b92fce6404a789959035612dc3b580bf19e207b43168bb484bb345c0f2c27d03ca0e8c12e452d887a2eb21d1c27d03ca34ecb77978d05fa20547088ce9175a10f4171852d01ba180ccb48c5d2b660e5c1d185e7290a28e2301c0a9122a4bb429489db1a6114b65d682e3087a1d4c3ba8e3b17fa0c2449a88e518ba26843cd8f3489bf2204b14446786e62fea0f2c641317202f42b3980103224b3c3df851b09be180c1c2846703ca3c4430e41e5a9e20e14427852d26fe33cc5db845b21ae18e40f2461d977660bc67b4603afce146c3c898130a16015420f84c08a5b1ac460344df8c8202f4c5c92cf0a360bf4bc6966530021cdc7ba83eb070a119c26f82550ad61a7450d44df8d3e44844e5905a88cf1eecbbe8cd70d3d0faebf3851b07d509f617e99932dde343c320851b259e62e4bf3846729e220a43df858f032206ac3978f75006a09f428587d715fd119e320851b31725f9cb3281911eea09f41f5c50b0e920fac34f427d9a3a09f45fc8f2f19ca2ea448a88e12a0910a63208d0e861f0e8c187441f9c7a2bfa13ec43d1751097669b884f1a7502c602083e9016209f42aa9519320a329412e841f196e331c5f68c4f0efa130c28686651311107ead08c9e84bb546465299050aaa5684022825d193e107c3128c99193a1fa42618665326237dc4b585cf13162fbc4ea8c50883f32f46598cbf0507199428686d484fb02c465380b100820fa4141841f1976337c6658cc10b0209f466886650c4a52244b5893f33265bbc65886d7174509f6665827d1981107e05883e900820a0c14dc84f19510a0ebc68283197632c46658cc10c72107c6688665291e25ac49f8947150623f44b6849b0536336220fccc12f1a)))) (q (q (ReplayFast.packedGroup 6 0x14043a087bd0f5e56f46da8563009e10dc07e8971052620141e28a111de2035c44896168e0b5cc4382475b8a7e040cb6280ca839b005c062c75b2de20e2200bc9890d3a03144c49731002e1a5c0e646ef8e621ebc37740c5802e2694009869d002e2694009800909361d0439885450f76183439c87af020e5ab441f8807158626845f98fa9018a20ec7c249718e821abc35681b11ccd14ce1d8832a802f262434e89a5131217a400b813b00521ef43d787bb2e6263bcb6685df0cfe1ce451096152f1a20fc4d381a5089648ba00bc9a51312005c4b8981d2de2177c3a087bb0c1a179c2f4867f0e721ebc41f81a5020614cca288e6d135a0a4c40249ad8f7a3bc24b8c9711516269e3a087bb0c1a177c33f87390e6220fcb328bf3034a2b0c5048567126d269634b898892eb25d47588edd038e3a924c4c6a90d561ebc40196b7100d1c16b6a87051cc2072c76e41cd9312398478a81cd1db926863a087bb0c2a2b0c77a8e73038a3ae212ec43d04b9267603780690af9266e7188d42922f0094035813a839f245c78b8edf039e3c224cad06303ba3ee2388c06f00da1c424c4cdc31dea076472f42abaac252441554981805e04ea17bc44f2a0e0e64c0182f692ff06540c98c9e92f72eec69d8cad0c0633da09bd5e1026d117e22f8459189925b62cc8ade92d30bf41cb8c768dcf1b9c9334967837e407231ed0550c7a476249cd3b5127120d60068b4a87e75b047308f0703ba3a921f6c3f307d9004eb42801286430c8441a8b8a907b065c5a145f98f3217e20e1c1c323b21b5e41e923e837b06f436b81c103a643aa4acc599159906f68ff9119037a46e24a6c11d1d99250600080448387070c7fe81d92351070e0e181cd201d24e600c8970926b171c3f185c300aa30e450d44399c9210e21b6c36d1a3912d6b9b84b492533c340ee9004922344fc0e8922c91fb1fcc19248f58b723472472c5dd0b8d1bf606c86fc91bf20fc27f48dd8bbe568a468c7cf11aa018c40344ff84e613fa431c7f70bb5208e2998fce81074d1c0418d408ee759843b9479b9ff643cc0e891a689271e6c4314325a8f22c22049c3250126208c249803490e710f443948b783a2415a457c5df28d521fe031946a90ef197c32a8c7090cb49349338301208d20f60df9054855b0ab42e14839a29e077482c4243858a090a3fdc83902ea1fea41cd21502e2442241ac1d903aa3eca373d02503b2480213bc0f504ed0c2618498390dce483a3dad04d03a2450a0bbc1770f6915663a0855890470c4c192874a901f4dfc6ad47f98b8e015472647e38f62170a35ad03d0d6a47223ebd14f115e4aaa0e4d8270fae07340e48fcc8faf3fd40ef90ec8ee70b9c3b9832a8beb2a447fb940b0be91f4e8d181c922091f263e481db03aa43623e4d8cb230d1dbe07e876e8f8f45d4905921723f2220c85247b5a1a21ed40b690d28f3f1fe4c76479b8f363f540df90f48f3707440de8ffc8daf1b5c8ce4773ab2e4d241b146d98db245a23b7c55b2fa5054635581508a9f317c6a38d2f0a9e33fa3afc5e50bc6021208bc6ab022d067e0cf915c8e93486c8e381bd225d1c16b6a8f068dcf3c0c88046d9a1b207447f146d7838e43fa36ac7ad20811b3e03e98da8d9b13ec21246b5838a44ca358c18d0bd918f60e2914a8c5b3bccbd2461db20215ca302c61f1d6d180e21e82e301521d8498145fd99ca02a45d445ef9c7634d211cc46d0471125631886331ae904863bc812088e3213c679446188c211c40ec81c31fe511c68e081bf205911868ce9209039a401a1d1d035074607640e18ff487470e8c8cf4417882e11840ea81c321d91186c4f9128882f467c90a81c922010e8e0e69008861f0db468c4309a066449c90742ff8cf2109ca2b427f874634ea0f3c1a503ce06a6b2082f2834b0fa40f382f305fe069413f8416834b0bfc20b83e905e6079c17f81a503520e14a438461061e0bcc0f383e905fe06940d4846108e211443f194871a5629046ae8c671aae30245dc829105c24d343338d3931d60c2467a843b11bd11c60d281a9290e0e14238830f847234ac1878d390cce49a2238c1a5035230240d49487070a1e0c22886ab165a1e24c618d2b1aba2ee43f2875505c211c469c8667107a3d644e68ed1132911c65dc8d5d08a20e6440d81ad0a3663ac2c683091d1a33d4bdc843b282a1d2c46f86e30ede0a3ca94446185fe35921f5c0a90a122c4a0d2d5272996615c0d2845108e206b469c8d6511ea1f8c69583eb0cce4bda1f5cd5d18ce353c6ab97d518110bfe1f481e705e60bfc1f5827f153d0fae1f482f303ce0bfc13f95b686ab1a943bf8ed084ff11b41cc944d04fe515479a82d11eed0bfe17f8a9f06a90e8e1a48d3486ab679417fc3eb03ce0bcc17f81e705e60fa41aa83a3083f212c60243a38f060e8c425826918c61f943338461107a2724435841e87471e0c2098495109609a46318d351a2e068c3f283a2892b212c5da4355b0ae06940d688f5109609a469a862b06a90fae0f382f305fe0fa41f58d5f18162eec221849511c226fcc8d4495aa0a27b21f5c3e905e6111ca659857034a31a46af8c0b1aa235643e496eb04ea2bba0d4c47101ba24440d48a16834b549c23881a485ff11c406e8911142e549c0d4c70d059a667450a41a58f12630cc2b81a503520fac37397e505fd) (q (ReplayFast.packedGroup 6 0x5e1c2e347bb89862ae23d9cd0710aa341221cc2fd073210e23d7c1951dd11eb61cc8433163e2c823a1c45532a11d065448aba8e731d443ae8ac88e63529c5c64711a94e2d2a13ec19704f91c1e5a887059696212c5a744ef89de679237ec02d0066147c71646d9841e1b62068c0d11e1d1bbe71486691c2901863d580608ddb25fc36dc83d165d1ace4ad94f28b8b17148d2449b89362cfa358cb1908862d3a357c4930fee04f2356cd990cea2d72355c93f119d1aa6cde94da8d230f2c09f884522e91a3e0ca8b388cef1174aba465fa62a5f920f3c67f03cd17ce359985c8bd34e8c54d45e38bc661ac0fd81f72105178ea9e9240860f0c1c550420591fa124a068c2050b4d01ee060983700f603422ecc441194d173e1d782ca8b2b118c63345918cee368a233c467175513be54f8b8d109e2e42123c1eb048e202493a915889cf45847f681bf22e9131600497b28637002418d810a840b07f410881f081a35cdc05f80c106c600ac06841f1932a426a0f7c1fd1011017602e81ef041207f4108908a83df01740f791ad040a429202ec4c503e201748d141f183e207ec84644c583de48b2256d857281d0ebeb9b83af02f5126e5a685cf168110fe28d86fd1c5910ae542845d15490fce488904887db1ecc40343af82c25a740b14017802e2b021c9cd1d1a36212c68b42f9915e21fa0a5c16902950abe46e88d084f318ec497424783e21b6a026c16b0099002e2f1800a83ff0e6474c41f580c61c1a0e6c7e316e9052e0fa88ca827319641c940c582da260a030c7e91629016e3d88a1a80af14047ae404d85764eda01ec6731f31004e30f8f6280171f8c61c4009809a00240058056801301340048fad001609e400986a90d560182004c00b007a0024ce591ce807b002c00485d90271002e00487390e621ebc34e96ad107e12b45f940098012073402d4009809a073402b804d1e2a002c06281cd002617aca9a95530b520024280808480130024026814b1f5a13bc01e86ab0d5e05940c3818d03023ae47b68ed5021a0b2444a83cb07a20abc7a0414b80263c82062c04d039a004c35586a9018a0fb44cd40c5818a01340e6801305f23c741f9814a839b013413c80c503fe091c35586ad0856159cbc38739107e2fcc00980090f760ebc2cd843f030e0734bdb443f80261aa4355849b1d7d10ae39c883f17e6004c00486a9075e10ac21f42478e7220fc1238bf28273004c35586a90e1601340048fa11f5a3ae42cc8138895b004c35586a90e16002412383af0b2a126c7d243af8026375a123c0130d561aa4385804d09363eb20ffc04d0d3d016e009871100aa014c02887bb0d521aac4c885f300b629ac5308a6314ca1bb4b738f00839b5b342e440c58026235a026c739009a20fc00984fe809b073434b82470e7220fc00986ab0d521c2c02696f10c8a1bbc7b587ad03fe031467980a91cf9091e1c496f10e7220fc02641cd8d2e1ce441f8bf3039a191400986ab0d521c2c00487ad048e3e9475f85990b7107360098a9f0d561aa438580091bae0ebc0e6449b953e0eba21fca9f0b2110ae2538e448273004cb5340d78442095a033c4411951013600992c4803710fc256401380265e644c4401380361ebc06b801b1312004c3d7818d0d1d006e026898900261ef43d7869100ce006c1e183c1030e2014004849b29d6040c28082d713c6021200dc6910012126c03394eb0206262428087390e861aa4355818d1002006c2068293147628bc5198ea728e61bac7a38a0480cf262402687310e721ebc415869700cd031600486a90855013602681390012126c3d780c529d628444c28804818b01344c480630f5e0314a5084c51b362012262ca11009903164c4804d0bd2004c3d7807100121aa4062404d9312013400984c4809b1ebc32f908f13121ce441f81390e62599432f9731276a19fc35586ad00c6669400988010d62002401e8f151eda3e6c7aa8fa91dea013427381f114f105be0b794088cbf262433f81390d561ab403199a50026002401e87390e821eec39896650c1a20fc32f88010d623c547b68f9b1eaa1fec005804d09ce3cca358c6ab158627a4445856715a2511449b465f8e821eec30680090cbe159c5688fa91f5e3af42cd8ae28cbf197c561943e8cbf00243548ae71616129c5644139931204e4031c5df00c504e609c89890766061c3d786972a2e17b209cc739107e2fcc3d7865f100a262434b80130d521abc09c9949156a5bc49ce41398cbe04e2348c01303fd13162628aba8cbf197c4c4468f93c601c2346c6f11575197e34b80630a021ac2262c9410de10fce7d6868f1f490fb61f68f130d1a3c521f6c691098907fe00486a92d4907367988fa4818b27ac4f384a713c9005e55d884b157d004e4c497991312004c0e68705039a004c4c48017018a5cc447b9428839b262400981870a02005c00ec0630bd9004e00b87410f761cc400983f312ea0cc4418801d1ef23c540e98eb881af2844402401381ae09e44c480170a02018c06b86b10026040c3de8939262e0f1206bc1cd12463d2435586ad1312005c03199a50e721d043de86af107e2fcc06b811116da158ccc7804f044e08ac1f68e9d03fe3aca06bc739107e2fcc4c4801700c61d043d780d70252224c32d865f009e21f452640d78e7220fc5f986ab0d5a262400b8063334a) (ReplayFast.packedGroup 6 0x2cbc5a18b4b167e2cec15496ef1631040e3228641020634d41a48c9f08ba25fc64f8ce9036e5bbcad98bad090631740548f3f1ff201ec5fe41038c8225fc32286170cde05846788ce5192e5634ab18c55109e56cc08141618cde19044bf86170a121804279830f0b7e329c6ad96ef02c116fe4278ca905521656b778bb689e7185c320897f0cde142430084f3194e558cad98c6289e7185c284864112fe19bc30084f310de273c3ba92ff2dde56cc2c8cc4905522e5a279cc9b2ac656cc62c4437958219043228cf71a3a357c69d8cad05524aea1f3c449163e0e1a1e9c6f70d710eae018844907550ebe5a5884f16990eae3208b1f070e1dacad24387a6022c84aeb410396ae32bc6be866f2dde040a1b1c27d0f2a0972102cb57109e2d52081cb5702062f044b793c525b105864b793c5291a4b64a36843b26022ec20abc2e52b3e1ea476841039ae22d5cac78d7c8063055c3a081032a3200c442181611bde0f4a0b0c3af020600c42aa990502ae2a6c41f87712a324e7c9eb8abf15422ab45528ab9155e2aac558880d0e721fac1c8850705ca1a942c087cb2c45055e081951900624e7c9eb867f05e6210c41f82fd1cfe1cbc0ab864d0a6e15bc29f965728ca1c2c11496cd040a5aac19241578062040c9cf867f05e6210c73f82fd320a201c32688c90ae20a4a018c03102ae040c27987408063055c3a0810302ae0584a8c8a8506c6210cbcf881727ae0eacb00864d0ade00c4a1c817f2f1500c626e883100625dc21b1d3a302f64f5ca514161820605840db8609133505860ab874102ae2a14081883f1086109c19881570b2250749d1843715365e7c0b0808100f223ea0b0d43d2166535455d415782060d8c0ab863f07ce0584a8c96010c7e205ccc684f332524af441f94a30e7a18543d889a7070d13cead9992882c34e8cbcf8e8b29465804cc6816102f61c44a8c883f0e5e1cf430a87b128d21c7c40188c9076224aca6e43e782ae040c30488f713350e1e38885e309e615dc281838707cd164608486c489e704243ef83e78f6a42ca0abc36302060f9c1e981570c9a14fc93195190e6205ec6b096cd040a37c43574157aa320cc49be81b705725e7c3988d610b220204cc684dd02ae14dc29e8845108654fc2794591a87a0ae42f18d610fe6055c2818b8887cf0d8c08183d307ce06dc326853f24c616421f3c3d306c6040c9d194a30c9a14dc2b7853d0a7e0f9c2c8c71102f65b3416582a70cda1eca1f3c8432a324df426e979f2a7e0f9c279d51928ca50e42e096cd00fe1ec438996570da90f9eae288f687a719341d7c5710ade23ea1d5cde52c7a05841f3880b1dca59ca1b1d3d70205055e2f185bf0fe61dca081c103157e040c40481570c7e15c42b78e2f11f613ca0abc1570cfe069443e864d09ae4b14c9c881905fa3a6cb0387e928564dc46f788d11272201c27a97492586089c16e903907562f2c3ad94dd204654dc1b183d31e21055e0818abf258a56cc1d78103101234e431f81572c0d0ebead9880902061ab469c863f13b62d3c2ca8591075e0bf42078806875f20644e883af119e0b2a4e8c3310ba20fcca9685a68ee7536c5c446ad820635920abc157331a1dca0abd2cd02ae22c2348d8810df916fe2f187f720f113e650486ac89cf528c1b089948207202427380170b7e2a7c081864d0b7e3a6cb0384f52d9a1a4476783d385fa1fa440386130b4e13e41e948b1824650f4a7094248fd30bf440383a9127116fe081864d0b0e206467b8393258a3a6cb0384f52e925b3434885771d9e189c07e82fd11ee3a5ca1585bf100e622c96086e907560ea427c88b1125654dc81196611e211dce40c82fd126d1a4674d84f513a1040e404810309cf18fc4d18d3a8207005c33f81a50e0e4b14081867f034a212c13495b30cea318c231813f09ce0cc442286911fda46340eb952d2311040e33f81a50e0e4b1443e88092b6634ec08185770a0623244054279a8f605ea081c67f034a66340b08617021203f4081817b1a3a18242e887cb13be23c4a9688f704f21fa422786730ee6066c1f949df8876169c69686731a151b6678786d90b4d276e2b589d18ada23ea3dac5f91711173e3da923484f3373470a8b7318fe332c13c93bf1485139e1d785cf2fe6139a4e6c45715f525a635282e5279921f62b5856d10f90026004896881270024049489b8012226a4dac0091369272e00497388f2700243c949c780124baa1d3c009074d26e60049864899b002426649b38012654a085c009021526b60048b36934f0024b9d49a580124a324d0c0093145266e00493b0858f0024163499580123d324c8c0091e6d0c36004830c93130024bab498580123c92188c0090621260e0048c8e92eb002466b49718012289a19ac00906690616004818492730024bf04937801259f2497c0093169248e0049906922300245ac48fd80124fba47bc0091659155e004855691af0024b89449f8012127a468c0092e55157e004855e876f00241db43dd80120f72467c0092e4516fe00485be9197002461648af80122d9a449c00919011506004854091230024595488b801244e204dc009013521fe0049392823f002408f474b80121d2a3e0c0090f812026404856f0ae221f647d92c4907b0654a194831a84a5182404c5f70c991fa66398d6b19761d7422094588f7b))) (q (ReplayFast.packedGroup 6 0x1bac50646d5809e0154417899c8d8b1364a8446018ca21802361c78333651ae62a380e715c91abe2c1850912a11ab63848cf687bf0f7c2e146a980c61fa2347c1951a5d09f6314827c8ccf18240da4151a6ba0542322c1232a75187ea9a806325e512fe40392b92f15127624f98aa86c314ec4714359846608c4b61835906c2026a210c49d097d09b63c493950e964e441364013832e004c21087a30f5621bc4a9872b0e462462300c1970c3e5a3a2fec6372ae117e62fc85df0a5517e62ef84f28b331fac2cc45d782f627ba2dfd39908c6115465642eb85d601022ccc77f052223a22c8c8cb27f116260cc866d0a1a4c1a296c5df008914ae018869e89f3517c4d34137826e26ea279c05128dd12ce4658162894711d4740812888db4c04adc8bb0808301040d2429bab8228fcab584490ec62a4cbfb86410f5904960b181250535115eadd994b12290fee0b5976b07f510de0c1871a82c305841eb436786ce0c3c5c7441f9952213c65643638c520d8a020cf450081076e0f181db30b50bb6604841f1882212c60542e985da0ba21e4c3c90ace5d22215c231046611f40714409952a2aa43478cd0875748bc0f78d3b0cea347a187c30f0ddd0d9e187836716e10db62c08c891b7e255439194d686cf19d43338b78861f19bc33a8dfa848f1a5c01841ef8cde19a469641eb83d607bc12343079b4a13e46d28a090cce19bc5ad429baaca58f41e1427f8cd219b46374251881e0fb41e141f5a71a1e644b441038d4a556a021c11b078500c601886410c8a040c02180ad156654642aa88150cfe0bf4b77939f2f720bcc42193d7070a66340fa88d10bde5102056c0ad008600c4ad98250815b010c0188641156602b4021803104a3190413f40ad8206010c01886450c8219fc30b96ef015a010446e840f081a23247bb951d193e343c06588131a7633a469a8d3119fa2eb43a987750811032e98083b1314902b6b7784492bae503cbfb838513b666342e885ef2045010e0818031015a010cc8280cb273e0926c828aaf060e2a92065d5190c8a20543e78807049220fa021c0ad0536092c14d80cb015a040c01886450c82185cad98aaf0b06094446e88c92a3a010c5528aa1155a1f9c4e6404391ba2324aef82dd102a15b47bb85190086517464981cd10a21b0c3b1898884a32aac55d8aa515422ac422b8250853702b456042899582092e55d884f1579032e05680310c8a1124aeb930103222bbc13a8aab155e2f8c55b40ad820600c43228641102a19fc17e80ad0aaa6414b7795192f724e7c179884327ae20fccc683850e5e234406581f52882124c2fc880f064a1aa435741f5910208a43de40cb9056546440395df03ea677a056c0312dde00c43228103053619fc020824b19ca33dc64b8cf1174a10f417180ad2b6611c2056cc550512115c67980ad11ba577c671840f0ada032a14dc10300621124bfb8645281e092c30b93412bae11440c8838519ee33c45d28bf51c063bb44278ce7204633ccc2c88dc849700c4b77836706da040c18780310c8a190430b867f0082092ca0199e5053e0aa414d424b85fa4b7c0ac871f0b12171c27a84290756092c11843ab8a1220540c8984112d624fc1d5876329761b0c4d044298ea61d845da43ab8a4e14ac25380a917610d9e1b68103061e19fc02080312bbe237428182dd081e0a4c7bb867f008203f407486452bbe140ca8e881511ba131417e872d2f7256cc3f785a903d2190430b83ab08520d9c21582cb0cd620dc64c827d174d0d9e413966108a20d9a215c2fd102a20ac4d083b10f166294b4a4429995a357c1548bba875712040089045208616644af910486db00c430b830f2dde0db21b3c67f0082577c28188dd2b660bf446a93010c263c3c397873729ba08a424097ad08620d9a1b6cc9b1a3a345c5d4877504f90c3e30b803102060c3c1b684492682575c980846d03222bbccf2827517c635344278d4a86db112428495c111aa575c980874d03222bbcc20827512d62f8c49f937317610c3e187836d1a310c3e081803108925fdc0f486450cfe185c3f795c111aa4d04aeb9301070e0e14a078451045606445778033223612cc1c28d1d17f22ea42fe8d171a26380c1b99007204e40ac2519418820700c408183ab0c820c3c559830f0c821914674830f0c82327cc9493d7257a10a467e96ef17fa0b9469a85ef175a14b4394430f8c8a0c3c555830f150a0c3c557842b15490c1e1838abc88572aecc7d896f278a25ac3a9842b257a10dc54d442bb1f625bc9e2842b2dde0c1c54c8f73154510aeb7795b3152e3dcc550430f8c2e1914b77830f174a64a49eb92bd19c62fd47768c97167610f46e7430fadde0c3c9eb92bd112215fc2158b4b165e2c641548b3e885714240ca983d12d624fccbd8b93174e175c5d4430fadde0c3c58c842b16960aa4597442badde2c645988b69164e065c439879504f90c3ea58830f2dde10ac2c88c62886f1de40ab442b832a0c3cc20896b127e1424cbd8195308225bc9e296ef1742267c5c9430fa9625bbc1878b99189631d45ef877904f90c3e1878c9b17f23cfc68b430fadde2ea20b0c43b2b49040e01883ab086e040c21580310c8a190430b8a8515762acc5558aaf154a1dd4337850931f635bc4b587a10f4a1f6c7118131157a2a5c21d9436820710dc32286410206) (q (ReplayFast.packedGroup 6 0x50ac55c8ab10dd619c4951474f8ae6460405646af8a5a00c222cc58f0069066622c850d0cda066461f87a70f3a1e843d48c1e8b731eec55640ad8d3602b2238c6210d3e172c357438788e233da14dcd172dde11249808d130536343c68e8ba90e9e1a8c408939f167e4e8c5fc877905c24f5c67c850d1326553214dc8531a2216e4bc687751066343c224829b07ce0e1c9a0994f2bae503c1c2802f08a2087c30b8191006236742ef96fb08ce408c56e474590724a2a394c1952a411c7ea298ca68e171a6c12342f1832a18ac178432185fe0c8410887f08db72cf436d9889167d1c0e189809a816b2d3422e8ca880df02d4037470183c223c237ece09275a1f4a37ad1a3038e4412372c49f1d991b8e0c49321302e03e4b63992c8dab1e24a7c419b8336508c5a8451d88060a1444c4259a742163428e825889b31a1426e415189b20542362c73f0e6e03f443f46918b1e584a2a0d8e12981015e02b854089a31da44d9889c8047008c26844a38046128a295c0230a550ba601182e88d0b008c34840ad804602b2018c0230061091e01182468ca7008c37e443f804610fa31ac0230c6910e601184388be3008c47d440b8046102a049c0230125178e011875e8bc3008c37145d780461c0a2d9c0231d95122e011848a802b008c00a429380460a4a1bfc02306fd16be01194be878f008c1e345ab80463b9a24bc023092d166e0118a0a8b2f008c4e9405b8046016a038c02300e107fe01181fe8ac7008c74b451d80461f62279c0231d29130601184c084f7008c13d44d78046135a1cac0231d150a560118e8284b3008c73341d580465c2a042c0231cc901be0118e5680db008c95a406b8046392a034c023135d015e0118e3480ab008c716405380464ce201ac023006901460118084809f0bf44c88648804b10f41a0402380d601a40278261009e008c034806f0af6598c012806b00da38645a281d513ed013e028804f00a6015c34b84f280a7014434e84f280a3014c027802313c601ac034805104c23862028c67f26820bca027c025009e01443298a3a80a3008c421404f8e16008c4f1805500a2386434e85c703cd008e034806f004615ec36a804e83ab214c4fd402380a619fc12c81d513c601ac034805500a201b403782fd052a3d6c38f8427004615dcbda81a501775eb4962402393c60bf433f805500a23dd4011869710561d12011c02313c601a42b380bb0e510a5633f89e300d201bc0d682f309e65f742c38697259e15da12cc1d500d601a4c5341d58bae01ac03482610bae278c035806900aa014433f869d0d36171c175825680a700944f7404f8d8a28ea012c053004a07a40358069009e014412c817b122e0754198868480a7009414a81e900d601a4011856701761d6c48b805304ae1a12029c295009e01440bd869b3171009614a8055009e01440f4806b00d20094011805313ea1d62029c02313c601a402a8295072a159c05d8f75009e014402985c70a3a29a4537866f14ba146c48b85972aaa19042b1459780aa01442e38a690d3665642b1451d80aa0a541ca856700a6278c02886751492296c31c851d0d36249495285b1232514760298055009e01442f188670b5616b40fd9080872b0a5402a805100a6171c36a83950cea197453a439594c2198c537429580d201bc2bd806f00d215dc03481e900d601440278023004a1d6431f839483ab278c48b805500a2014c2e3804f0132178c2f981d50b2e0a521cac05303d201ac03482570d3d0a56529923b0b5e45d2029c51d0eb60a542b38052852b01ac03789fd0bd9014e2d989e30a3a1d6c48b806b00aa014c027805100de526431f97dd0f7e17c414a83950dca200438083ef14ee1a7404c85f303aa45d491a859b0de90a560f48294872b07a428e875b0b6618fcbee806f00d617c4bc6938713c601545408a6914ae0e545278a7b14fa130c31d92a68b671d6c02a804f0b6627d44fe804514f620fc3c785e08eb707a40358069004a008c02780510eb306d412b817a8bc301142f0451d8046278c03480bb03d2013c028851d133a1a5c48b95548bc329a450385e1149d0a5614a8a510ce629ba3a2c5c703491ce60c283c28d0b278c012802303d206cc02780510d0a17cc2d381d1084e5942398d241116e4532395c1f72139175e02780510462175a394c9171f9d02c623a80b08e3f01ac03480250046013c028806d00de06d48b38f5a8e2704a45a245d7809e01442eb4563909629b202bc69f00d21c4c2b188291eea015a2b1c06b00de158a389c06900de5994bc68f750aed1abe3ac86ae8e174cd451d46c5948a214c515465380d601a4036806f13f6212c4fc45e1818e01540278ec68ac7299c2f8451d80d237fa1f1c3e3119653821abc65329110b463f58f1e84db161c40c8ee482a317841369963030256acbde8789318656ac282939505a209b4cb18181010a05443fe86c50ad23a9c96b91fb0e8a146428e84d084db56ac9ca82d10f1209b4bde8801107e3a9c51a870a84db16ec0a8945d0f6e1ec4ad593950f12628477985110eca158c3a5835704d91c2e15793648bc356ac9ca82d10f12630c2f04151ab564e541688789318605442f0c5e11eed1c265528c831571019e55e80671ac10b3e1678d3e8a73620ca9c44d185fa14e43e0429db22e4e5426c84d1053a3d2c0a7945c8ddf) (ReplayFast.packedGroup 6 0x4bc0518679008e003c163915f03ba1ad41d891b3092203ac14b89bb114e5c0c20591de8193071416d4047825e028c33c800f09220a5c0e281c904865acc8af815b019222344528047137618f42d491cf0cfe0baa064c12f0146003c33c81c50392090cb59915f07a246d4248808901d60a5c1e580c906660aac0b382cd2381056e0e280a3025e072433c800f04865acc8af83d1236a124404480eb052e0f2cbb08257031618f4023888d01920ccc1589519090d011e0e283d1236a03ac02382970796028c0978039114a05e44dd8a1f02b5090e051812f0695056e16991de80d31b7c8ef400f825e028c2488679038a0bbc00781c904860f3c8af817d020e04bc05182610cf1003e051812f05de0a5c1e581dd0d6a19e40e2818906fe095c430867f076246cc00791c1306a01a416c87ef0bce210c272863d008205cc2d485db07162574199815a801f03ac19c82bf0602003a1bfc0a30697041c33c4243814604bc17784910cf2041c09780a30cf207140e483cf22be05f41e691b502e20a5c33f80eb008e0f2c01c8257048647049e182cd09ca0aac19998cf16ee0bcc44685a90bba4fdc43c863d07ee176a121c0eb008e090c162833916ee223448388790802139437f8f8d23bd0a5e14b81e9025e028c0e283418cf203e41e5976104ae4c840be81c922be0f441e791b505de0d6c7b442bb8d3a18f214bc12f0146071424881e9052e0aec8af4297825e028c14b867885a7406c2d4932282cf04bc0518679038a5e6431e82bb038a0b4c8da808901d6028c0b3812f0682229c450888f01925cfc19985472ac246cc15f970310d2477c274894520350d060e289bb05b716b48ee42d3825e028c0ee86b5038a0cdc16981c905b62ddc44688cd076246cc18095f085b7071415d42d391060aee10691dc855b0c6403f85d105a508fe7c18648847b13ec258421b8bae5e7436e89112cd10766281856900a105b63e3869324be43248ca927711064a0207dc69b006101b616d806c819b140406640a784361912052d3970719008619d8e0d168a559412d802100b3016405281f703f63f94457907c814b07cc457904880b348b48b5900d041a22bc84e402184b6559419d811d0fde38345a28ab5006e03ec02480a52e6207649168021245208340b685ad213a016404b8961036a06cc304823d2ede32d407480a71dfe53a4a5b834b11fa156c29e85c719cd08f611e921107720eb43e0423d86820b1415d82f51dfe24148f941d9806e08fc11e81d703ee4a1c0f99299076649fc15681d9058a0aec934925b069e5ea2156c4e924e24a4a0ecc04906fe4f1a052c33b2aca096c07d8b45156a02940ec81f72535029619d8ab504b60ab41d9956501f6012401b811d0fde38345a2922d00424844b98820d02d60d04914909d0b5a025cbb781b501d203cc05294e9296e3bfc3c8851b25a226945ce434185820eec8f442ad8146374c25740fba2d62ad40ec918b2e62075c8c28b45014604748c681fb20fa025c0da81b30c1603eca7494b713061e444138847055a0b7e69086751a8d03ee07d917d0776111c16f8bae8677096c5a2833b156a0f94b66834111e50f960f58b4486ff04fcbb74341915e017219dc81b10320cea0e0c6f50382074c878433b96fe3bba01fcaf727ae00fc00c96010b0e205c421951906761a141a088b105fa272a1a0c5c90016137219dc03f2a32210c00c833b06665804a678587168a11bc216825b1162264413685c30ffa15d45c4403f80322d1455a868f27ae00645a2833b1a2234bc01f8cfe867752c45ff40199a8215545ff8ab50676328425184752c822e046a295270872210467f8d2f00321d446888baf032234fc1708ea286772ad417e9519320a4f5c421883f08a21cbc19d82e5102634fc62f8cff06820a443f594350f2e21b219dc43b088220ac6a24329850a065c31484290a120cec21e8b9306523c44bec845b0f4e1e743d087a932ad0ca6142833b087a2ed45c9841305fa0f5c21d8429065211b219dc285024209f419d87790eea1ddc60593d717ed0cee142812104fa0b8c0548509085218a40cb8c05067610747c78914824318a4284819700be10a45da812117250ca617287790a1218a40cb88130d464bec77e89150afe267c4488b96850b536455d410386fe0b9c3b6950f065202dc1428050817302e4081801680c3154c09f867309860182081c0b91512148c05c81030c9e1a6c3574103955e02e43a080b9256e11c43e58637101a2ab428387770ea6148c29683e5102e4e7cc828555154a54645508a9b05ca2ae46f3998d07220a4408188cf24ba164c889447181722afa1f2c69f02df66341f240b9955a02e426d84bd25664c0455b95a10a0e1f1431340b98a4615cc23887d50f8605bc556850709b656843388b0d15d22bf431080b92a3213da338c4db2b4211c43ea87c3155a141c55b86278dee2abc55986210171136e88184bc88e311c425ec16f157911c69598377104e148c8c096ad00610dde0b789f3228d05be3e7816f10520ddc55a84710d7e1aba238c5230e9d0dde291867f0ae505be61986f11866148c3a78763156e2ab43b58a9718662abc25387cd0a4612e43e7882d0cfe2b044f089dd0dd6189c2bb80e9020e1a7c238806315662ac4a5a97e70ce25cc426d929f24de48d48a184bd06ee05ba375c50329fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2ad91d2800b003c08685f5076604340ad8005001e5b3422580272d9a00ee3b785c6804f0d743894005821a0e8c01d8065021a009c1a88461058a09ac00796cd021e05ac08a80fd29460384199835b005a01341e880730dae001404386fb2f0e16a4368814511b20a62002c0c52f620014c5f4073801e03f407080292df5019608683a3001e0d14032803b2d9a043c0b581150cfe151c03985a90702112c0a188a7115624c448f867d0ab6159c2e397ad010e03640ce82052466412c054807680e7003c08683a300ca00ecb66810f02d61d3403940d9830e1cdc39784fd32ba292a039c00f021a5b3406c98b90a8e043c08a867f025e156c2b380870702112c2d88ce716e62dac0a18b710bf6229c455893112c60674293893d129e213c7de807316c903662a3810d021e045433f88330702112c2ad80870b6257dc0a14087a47206fc828403b8cfe00ec043804183520102043c10d004e08b40878115001e17d41dd813703d20504026810d004e08b4087811502d607a42d481431142230401d80d50702003c2ad834d0b8e5eb4230826b030e01b450187f5248900ee086800f0bea0eec09b8027045a043c0b58115009207a433f803a80cb19fc08683a30bea009c007806501b207a411683bb021e04dc024811502d600ee07e81730b52050c45488db02ca038c0438141009a0d34230826b007505ce058804080770b0401d867f1146229c45093ed118221ec27285770a465c1c1279010828305ac1e8814102cf5c14454416586660d6c132804c81b3009c086834509ce019633f810d068a009c0ad814927ae037406c8041045a01942e3415b821a0d140c2800e829315744ca86c50aad0436013800f01f2060c1128256804f009c0079047037e48acb66918b022a060c07c81cb250a0eec1d9927d021a0f2c1e8925904ae003cb66918b02d601240c180f903d24a6c0ad8143029226044824149a49a0b04823926710ca05220adcf870b5a061494b414981e622a445388f9196a0df427287991f1a4a72086c027001e411cb66918b03964a141d9927d02d60eec92682c1022a04340f48ec31bc504360079047037e4dec915404d92ce47da013c0270bea003c1dd83b30746043409b82c1009a5b340874137a3d606fc80c410f9fd606fc8b9410dad9a09ba075c063100d01feb668232804f003c07c8183004e07a411082fd04c219fc01c884300fe20ec06d99e511de4cfc1d984c5105a622c7bd40db8bbe24d2064c02f14b101fe82c919703964a2c1dd83b3249e4a0c160804c80db14147c6404d822a0f3c0b58ec30d6d011e93c8eab2505009e9bd800f801e19e407c80d7004e0f2c0238115009a07a411282ef079e0f540e4818910c219fc01c85a900da388427285dd337a18f43f780da80db40740e29112807300e4aac82f2809b3e5433c80f904ae062c31e825b0cfe4c840e48165001e035c0238115004e0f2c10185ad028622ac4b1886309d213b480d91410df65d241e484bf0fc653fca8c84ee808f43840e28fea80730bcc020973330ae06a417b4027801e19e407c802705de0894b5982572642096c0c581c90cfe18f43fb8047038a3fac01c90512f62505c7de40398cf203e401382ef2d66003c02381c51fd639d4a8882252642072412b818b0c7a1fdc0b297610072610c16283ff1206228475085ad1f29011e33c80f9004e0bbc112825702ca5acc00790e1022a011c0a08203229d011e0078fd703961ad433c80f9004e0bbcb5990e11d76089499081c904ae062c31e87f704b619fc0b29761115222ac48589631f7a406c01c9843058a0ffa01cd5ed061a0d42013c00f0cf203e401c804704c2095c33f81e904420bac7ca90e10b5220ec08a80270291011e33c817d0312062c87081c90c7a04540234039801e19e408781c5007205f40c4818b1fd6072431e804784021fdc1fd4039801e071433c80f904c2095c33f81e904420bac7ca8feb0b5220ecb6f8027915222ac48e891f0cf6065c234400f8cf203e47ff90f7001e00e412b822122be009c15d4039801e3f1c33c400fa1ee3ffc33c817d0316457c31e800f004e096a007c6790cfe43dc0be915f021a01240c5863d031207240b2807f1ffe077435a800f006e011c8d98039308603cc1628f950b5a22543cf84e909da477c80d91410d825972023c67904a605f48af818b0c7a062487b8fff001e03e413a83c50f7e0e5c8ee85ad0e8e170c5948c7b04fe19bc9eb8c7e80730c54c04402782e604bc051867901f2003c0ee86b5038a07a4b6f8f95115216b44858137004e062412981c92a064cac1fe804d23820b048da91b3062a0e0a013c12f0146003cb6f88a3112e2c8c8a088a91216229c086804902e6077435a8679038a00e4130867f004e0724023840309f60142013d32b238201b48ef82c9004e1e7a023c3b10b3646cc8ef970309e203cc06d91c10fde60d2007c12f014619e40e283cb052e003c07c80c905de011c31e80eb22be04341e783d5039246d40c488611c4219fc27299bd1f2a1fbc7a740eb825e028c007867901af03e411099c8808f19e407c818b008e035c8af404781920bbc02383cf0391032633c82250681011e33c80f903164c8443082250cfe0bbc17583d50bba38848da400f825e028c33c800f2f3218f2007c1c5025e028c33c8047001e0b1c8af80c9038a) (q (ReplayFast.packedGroup 6 0x20b422488290ed61cdc397859f0016214c67b8cad177631a479f88b518162d44972857280171f3c414876b0b3e6004378882d08921cdc397808706d240ec01d808f001606cc2d2897880170fa406982f900160a4a047c21d04b5021ec0086f117d6454431686e680f71bc43e7882d089220a43b587370e5e167c03b807b17d6454437e95e9237501ee3e788290ed61cdc397859f00f60da433c825b01f25da436783e90bc617c203bc85319ee32b45dd8c690c663cfc0018369181501ce40a881726c901b6ad981851e7901ae2c6849880d31efc12c406588ce349a02fc1c10e91015e17f8fce80a71bb4553404d888e07fa024c1a90161004e32a8012808f1c9c02f401980320fa2020c697015900ee11394b280131ee4004403990220faa01bc27b0b2d009e0109456801f4c04b778f3a800f0bf440c88930c69001601b8ef68007001c00188af10363bdc40c8817081200149ec400780065c340038319288e001417d80f72e6e07a4a93800f01ae5fb4013803b102e14d478b8a0f1e5a3d5c1d980f5057e3dbc0ba803902b2004419980dd126609dc43b913a80731a2c01c403b8006003cb868007000a549c17e944701ee5b3401d80390082226c98f8f2304e50106b8680d7017a36b4004818106b900ee001970d000e003c00296cd2a4e02f41899447011e5cdc0ac814f00761efc03583c52fca0104206804706be026a023c0f72d860a74158403b8006001c007815902aa5cdc04780272d9a011cb8680d715160c64a3197ed05fa07a4189944705f61db43e085c100460ea41cd80930abe16843fd841700765b0c8ad876f0666013433f8277079a47da023d737011e16ecb2f80230a76144a01dc03306be4f9436a96c2804f003c06b80052d9a1bf2007c0032e1a001c00280f72e6e5fb4119804701ba003c7c3929b004e00e433f81110f1e1c0a013d447249a5c340478027091200ea013c31924ce462c7c382fd03d20bec1298049004e1f02020c02f2fca04ec57c84111b59009e2d48f8711a201ac89e8263137658bc4d4400f808e0374002823300065cdcbf6970d000e549c05e83190626023c07b80410cfe094c01c8049001e014c71085dd0ff20a8c129802680a70bf4bf2836500d61cec3e0400f800603dc04780050466001cb868319017a549cb9b97ed008e0374020867f0072012417e9447078a032403587c11dee003c7ab40498f7e1a742e14041891209844308183118615543fc811100824772023c0050466000cb8695272e6e03dcb6180470ace218499f96630021011e00280032e1a001cb9b876d1f0e26b2020c047232d003e76b8eab1edd001e001970d000a10d400388af10321bb477b4007800e000cb868005086a010400780530092205c0088f8680a7000c020800f2d86035cb8680bd000e001421a80f70ac21e3400891cb250a071c89e818304c219fc05d803880935cdcb6185112e1a03dc2b3826110c2060c191400f80a6000cb9b97ed2e1a02f4002843501ee035c00788171dee3e1c7bd8fab00921054c45825324aa330a007c0d72e1a5cdc3b6800f017a0bf407b8057023e0e741e1812d10c2162c0f3405380065c3405e80052e6e03dc39d878f0082235c024825326c9012613081030cfe13d447280388083001403f8378801f54941a797e4800f001c06b82a0800f0014001970d000e22bcb6b960d039e1b8c28b400780065c34002808f01ee08cc003826110c210da003c51d072e19fc2d980390bba170c3fc87b7074d0016001970d2e6e1db404780f7000e0104112822d30ae003c00280492d861204032851d06f215942ae831100a62262032d7372e1a1db44d64049800a000cb9b80070082089411680dd06b10016001973701ee023c0038041044a5c34116800f2fda615c0f481cf0a6a3c5c5078ed706320ecc7ab8f6f000a0f2c1e8848106b63d0a020c8af006f206c40c86ec800f000c04780f71dee22bc112822d000e003e9eb842a800f001c0018ef7115e0894116970d30ae5cdc4288358800f000c77b88af045a457cb9b97ed23ba08948d581e92e1a03dc98f84772d86001c8e2840508061594028400787960fd400291c1062e0c6444c400582d203d416283f91206241c45088c5028e12a4127400380ca000c0368041000a003c77b96cd22be012400391ab0bea0ecc8e28175077646cc1608fff01e207a401b824f118a241c43c83f907a246d41ad818523b2171c2788069045d0106020817280db00148ee80070d1646aa032c005000e46ac00780030bea0ecc8e28175077646cc1608fff01e207a48e5806507f2241c462824f23ba46ac77b8689030a4762032c3cf2d9a457a026cc5d18ae19ac63440279c4266f42ee8934800f003c0028ef703060bf44684003801e4dec002800f2d9a457c7ff91ab0bea0eec1d991b3238a009c001800708c20c040a591cb06b6528a003c34f27a9000e0138005001e17d41d991c5077646cc16096cd22be03f42ad91dd3172000c1e583cf23960d6c06f802b0566645cbe883aa8007457c8ee855b23a616c407e85471ffe46ac0788169000e000c8ec84eb030e01b48ef4027800a003c2fa83b3238a0eec8d98fff23565b348af8169236a0f44013855b23ba112c8e985b102ce051a013d1ab01e2457c1e891ab29460ccc15b91dd0896234c37040079ffe46ac078915f0a8e) (ReplayFast.packedGroup 6 0x388c58c40dfa6de2d145a085cd008a2a1431880df1686014c0db865123b5037e40b8b450a2a190c9558659113a183459e812b0f1a134206ec0dd16a2664c5a594a70a5a15bc2b885f081bb1c14bc683ae81b354649bc40d78422083c84240d38e8a44d40ef903e81931efc1ef40c58e5e131a05dc0bb1a0902fe94d820d217902f60da949904b502ee684884b1a1502c60d18366815b507441f40ab8132076c4784089b0ba4c3482f81f70be50136c25804d0176175405e404d81760134044848b015645ccc0b818916dd02ae0628089809a612c8c38ed7011202fc7f597ab02020c742ac810b02020ab41c54089b0965f3c24580ac809b02ac026917f01620222062c48b04761f2405640ab81560136c2581af0362013205ed84b0916461c76b88af1fd602f405fc1dd03ae4384be79172817b461cc25917f09163b5c4578feb060610bc54b950f2c662aac55b84b9186a2aba05dd84b036206bc17a97e7006902c68c383031fd6612cbb9848b150a5c3404c40abb09645fc8c3808906063fac57580792ee645cc2e887c88113461c842917f0826612c0d8808922e602c454b408981de5f3cba590e11fd6077404480ab110e246c22240b5ae2e2baa058d18703ae60747f540ad81322a1204dc5bf1649023e5a18b4f0d422cea043cb4f0c6e2cea036c699048d00e642c8aba804f042c1c2400b8072009c005867f05fa20a439a994f08761124ccd80bd29e233c46a58bb5194e01b469a8c33285e357c1798d2716964b647ce8d17122a1c8c355406d994e2ed433f862904ba09f419494b11abe1dec3c08d531a0a01b49ae81512b560a7c24b880680db329c1798d270cee2d2a01cc02705fa20a4397994f08761124ccd80bd29e201b404380ad011e2e846518c9f195a1a8ca58803917d1023e05e999b05fa20a4397802700da021c056808f1a1e2ea468e825d29620ca2047c0bd3336653c224843b05fa20a4397802700da021c0568639016234ec04792bd31fa0e142f786ed0135023e05e999b329e112421d82fd10521cbc013806d010e02b40588bad015253c469886390a524bb417181ed18ba023c376897c81630aa4c548bbb024225bc95e8555278a2e5caa18b18815b20fc67b409b836e4702043c06d004e0bf4ca7843b0892666c05e94f11066021c047838729e20bf405e999b329e112421d802700da021c047809b1936328c5388c9f07a632a204dc77500da009c05e809b1a1e09f45d4409ba9e20bf405e999b329e112421d802700da021c0478775069209f40cb8bb130522eda043c7750dda021c04d8bb117522eb458c98290cde28a45db409b8dda02a404d8c9b1946327c31c984112ca14a204dc0a906c634c46878b430c724b649768528810f20cc64b8ce919ca2cec70886ad29a219bc3d2813080db009c005867f05fa20a439a994f0892666c05e8c33285e0bcc0368ba5192e339c67b85d3167501b6ca78449001619fc01382fd10521cd4a1782f3333653c4bf384b7186602f40368bb117422ea45dd8b19094e18e422e884f251e021c5db406db29e1124005867f004e0bf44148735285e0bccccd94f12fce12dc619843b017a205404d808700da02b468e8d5118d218e425385bf251d02b63ba80ad0c7202ec0588ca3016a2cba05dcb411a4602d6a0298d281630b8c2c08f9d168e266459240ad815a326a04dc09b0c7223d204dc41f013634746a88d631a5a661477c409b8eea02b404d8b471f3a348a056cd0d1f3a2cfa04dc7750152213c29480b5169a3e8c69440938eea1f94a68408f804e002c33f994f08920bf417985df2bbe125c075402795760bf4414874d329e10ec224999b017a53c40138aab152e2adc552837705c64f5c56087750126023c55040938d464d6c48a8ed115664b3c557857f118d023e0058815072e3cd4ad981851de20212013c24b33360bf45558ac127ae0dda005c2fd1052002c619868c8017002c17e8829329e1124ccd94f1004e2bdc047808707d2018c07595b30ae658242678a34810f20542418485072e101c79a95b3030a539c4458ef1243a1c3a013c2fd10521cbc46f800b08a20bf4ca78449333602f4a788815010e023c2418027072e101cad981851e4613e498d408f85fa27ca043c2fd10521cbc41f800b08a2653c21d8449333602f4a788815004e021c1cb84071e6a1334ad989751e463bc41469337005600bc1f799c1017e421c33c4087810e329c409809318c633c46938d4b1a2e0e443f38633011d024e4098c911b12391c70a8df3092a0e443f6808f8b9a106a043c45110a633dc6348bbb1aa232b4696839105c61064489894f25623472013c6a9004e214c4bd40279a6a329c0098d5e80170bf4414872f017a53c440a800b00da211c27f400b85fa20a439788470d1a13fcca7808700c6009cccd808f001633c46938d5f0c66196c94d408fb29e11240058ca704e2357a005c4ff333602f40054077823a25d414a4027b29e1124ccd80bd156a04a412d80770b4a60040134087810e13fcccd80bd1a82002e9dd800a810f0d7433f999b0c5901de17e88290e5e211c03b999b017a4eea03bc4ff017a53c440a806d00ed01ee0c295b280ef096cca78449010e002c265957d24561a0c916400b8f9e20b422488290ed61cdc397859f0de2002c03b807b076603ac09480878b4a0cea005c6f10f9e))) (q (ReplayFast.packedGroup 6 0x5664070873908460fbc3b189b10e29001e005881501de1334304858d080e190c28d876b089a532421f80e1000e178405984b481df4f5c033408d811a21640aa93d71a0a318ccc58038811b546417e885902aa0c1419993d71a0a1e14631845307220b944068d5302021fac04686e9100a0fd41ec8c8311fe207c475898b31660d1c2a482d0811b114c1c8885705ca1dfc480955f32be1664148890f02d60b142008115130e263c48192c910e2222445088ad286a0d1c0a1844101de57fc09c808c82ab19fc039881d26ca0c1417e8397080e3cd4ad9850502f2641419a817302aa17b41f78187078a099c41f41798cfe2164182881d26ca01cc0ba8d3527ae64146828457003505d6ad98407072e10ec39c417390320bf419a84f9266505a616f865d0cc634b20b3c0830d19059655d815b81722aaa0acd4fb0f5d05561f184f92896272a0a9c01b048234ba0a8c02f0052127c02a414f9a76212c69c414d995a212c6554113804a0a7a06cd54720f642ca054d4cf000500f60a38086804b009442d8af7007a020e385800a804b00f42ca80250106151c01e80a909fe187455e80a91a8634dc0ca966b12d6251caa694b1180d02a655e80a91a6e0364cc98cf281b319b4314872926a24dd2054c6410015009601284ff010600f46b1828900165bbccc986170c822edc6798d191a6e1d5405485830cd64d52012c03d01b2350c41a8abd02261554b778c07101e5bbc5db9905273e31940128ca881b3020c01e95a1169a1554c8295191a6e301c6328d5510221434b77939f176e203c8b1875503c9020e01e99b900cf13fc020800a807b4b1401e8855337200f442a92c501060544a588c0701b2319441f87871aaa0a44033939f294e051c0a6866d018e210c2a38153029e03968db80e52125054ea6784270d7a42aa0a8c067258a05449cf801a82a300f442a8d29258a01142a380d918ca019c04181e9027e19cc9d1852b180e579c06399a881b3019cbcf92c480cf00f43a88855258a32a403392bd320a301ca538d191a922a22033c03d10aa32a43a8880d258a319406c8d2900ce301c2aa94a708aa00f442a8d1932a22a22033d3d71a0e019c089d5191aa9019e632829119520b9422987ed10da019ca1a40d9807a21546328751101a020c962883f27ae210ca5881470ee21e1c6838451180e05346aa850d05ca07d201ec083258a00f441f94b10f0e051c0a680d9273e64146b08d5718120dc4633997d32c10366a5392c527ae358468494b1181220fc3c38d5701b20dc4bcf8c670af226344a4954c81b3652c48a896b0b1100f696293d7258a5464695803d294e35846848d5727e619cccbc95330d66263201ed2c5320a4b1406c93d71ac2355c6848d2b32f226344ad811318ce4b14a99893b007a2e0400d414f832a2a2200fc78f2b0a007a0a6c2a71a71052e18f9800828f1c2c0a2d42f0b0e158a0a0c0a72e0214aa028c503020e014209bd63b0263134c09841358d52191a098c587259a04b60d58022824352c45f4411f8a1a130c3328f292c89044e6b08d091a720a0c695410f8e7e099cb7a832a821b0e64b6683c48217140c2ab857a8203522c63140fd8e7e1cbc299832c81f716ec26640f792ea025207ad927090503c617e83a90f81038e24f866711ed0386a608153029a04ea032c5ef1e2212ac03240df84822f6204dc53f0c2501d64e3807500a9010e21e8604801300240214087808a14aa036c4a91a3e1954696401b81be00360068b3b167e006c5a3806d010e2d2c04d8b3d0a0e1bbcca08706813701b404d401b80da0384078801b167a026e9eb87068037038c00d8b43103201b4006809b05ce123c3c7870681372d2c3bb800d1676141c597806d169e1d7459f87cb101a021c58c8a5505c6097c4df89b715e662cc97698e716921144bc28843013503c65a280e1165e2c7407880e300362d0c40c8b3f00da2d3c3e5880d001a27c4a9c93310a722d24ba486e9099a3a6c5928b410722160408940f196962c740708b2f167e01b45a787cb001a021c59d8b1914aa097c4df88e12a0a2a12071c06d0e210386a658a85001a2cfc0368087169e1f2c58c99c7137e23843588b3b01c6038458e40e3aa0a2d2a070d3a301c1006e070883f001a2cec0368b4f167e03c42fe843b01c6006c3b3873f1696529c143828b26c653da078c01b01c2003459d8b3f00da021c4df893f01e21e3459e8b4b31ee2a0a078c83f01c1038ea5880e08037038458c801b05c60b8459793a31639006e070801b011f1144421401b81c2006c9d180e1163201b45a78b1d011e110c542408f801a2cec0368b4f0eba2cfc2fe89bf06aa650200dcb190bee003459d806d169e1d7459f87cb010e2cbc52a825f0036023c4df8391164a4af4681835516390386383806d81be2d1400580fb01be2d14036800a81bf003459d8b4b10a62d446f080e081bb23dc3428022801b003406f80dd0ed2190c7db40dd81c62d4406e82b51689038e06e80e326de2d2a071cb3f01ba037c9eb8b3d168a61bc321963f1682126c2f58a850cb218c495540df81ba2d1406f8b4f10b22d2a06fc00d01be57041f340df81ba20d45a2400d9696037409a80dd26de03745a280df001903869eb8b3c81bf2cfc06e80df30de014c5428b45168618645978f2727ae10ec59e86db008e1ddc286896b2dde) (q (ReplayFast.packedGroup 6 0x52c41c240438026020c27f83b30142020c40a89710436202a009c043002601f4b7780250016011c02f95a301b20ecc1c4944080bf01f40418815128206140de40478086011c429800b002601f4b7780071a7632b40cb919d0d2646fc1c480df07c1011e00586170086009400982fd00fa5bbc0038083175e3284697875505c6097421e8197008e33ac8dc8d110b06017c6a3877502b23bf4389850d000203ac67f8803081e10340ec405f8106006406440438016004c03e96ef000e020c40a832f1a82467434991bf071214044b883e08027004cb7783890015004e02f80c501b25bbc00380830026010c2e5809301ba17bc69785550181037603e8799064a140c2e58795004a5bbc003808301ba00645d7827d0be20b2c6758569033d037603e81970d8d024e03f80248087009403e8043092601fe1d995a28087002c30b807d2dde001c041894100020fa40368853177634ec02189770d2a01fc07140138876002c03e96ef000e020c1978bb51a6a35043018cf11a2e024c06e861f01be03b41d8813d01c63fc487380f302e2001c0418d350b0601f4b778bb51a82180c67882e30c2e011c29b9647234a4f5c2ce87191abe22cc009845b2685038e071807c81db5bbc5da800700fa0cbc07683012336074487440ed81063504003807d065e3fc4071c68b0585037e40a818481bb01f42498ffd07760c048d840938b961a4c04985370b89036600580d585fa001c041823e818b017cb778ba1194e0dcc5f48083194e328442985551959024e7f891a106020eec8cd407f80fa34b4300896f278a28f4228807e80bf020cb77807d0126006c1208baf226e10f400381530016185c02f8d110b0605640648d468127020c03e800700a63fc406a80d90602466c1dd83b10cf2439c09e861702e20b1400d809315ee009406f8d348127006c21d82fd000e20743f780eb080224344b980931a6a329c42e8d2708ba06e2049c2fd01d61fbc00d843b0126214c06282fd010625044034093800e020c40e8ca110be34bc0498d2081b35bbc041800700a62ebc03e96ef000e006c06f8bac81ab035404180071f110356b77800700a63fc48d08303004a2ed2064c083168a1f3c12d96ef102a210ca5893d7007e24b41c284f901b1031603e800701062db4ceb81b7081246b203ec07d2dde2a5a03ecaaf019203143e780b30ed201f4415843b1562018c15784492b660fd455081670aaa54643848a9a8193001c55980c501662a140418ab50ed2599430b87cf105601f42c186571562018c22495b3154a4db455040c5957a020c7098ab48183214c69d40b38106001c323800a811f26c4c07407d80fa023c0b340a1adde4ee203ec0831576028455d80830d9601f204dc14909cd01f60038ab300fa2b040c895d701065bbc54b8585156a20440038aa500a64f5c23e847b155a2a6c550850d0016185c1ab896b12de38949e28ab7286a1d8c0b0407d8106001c973807d158216140418ab50ca217fc4b793c512d65bbc5528a9705fa0b8c60b841d154210ec23d8479150a2a6c55d87790eaa055ca4f8aaa80fb026c54d807d1575026e2398ac080fb001c14d96ef01060ccc1c28285156a19442d480070b9a01f4213927924ee191c79385ea80fb5bbc0418385050a46fc02286f080bf020c57b405181360de201bc39b074d00a61d483ec800f001c041861c8043181c2b1400f8b7e0142003c00f0892002c9eb80070052182440a8037004216fc266805195b2006a01bc00b010600dc00740218a36002c9eb8007001e209c41280ef0052182402f808304b6190c05980211272170c075817f019250f2010c083168a096c40a802109f20162010c083156a01440518083156a2d1412d8815089a133416a80210cea0fca028c083089a0ed2014c0ef0016003c4128083000e096c40a92cd09f2014401480ef000e4f5c03e95b3090501f6224800e8053001c007808327ae187c03e802908921212014c00b001e209c321851b1b4e0304014407d8016020c00780ef000e2054966882509f2096c02840758302269a02fc9b9090e260c24140298a3601d2007c00b0c86003c02f80290ba1017e005800f0c861a44014813a80a307ac00d402981063bca007c029001e53043e7805f0106002c003825b27ae190c40a86130c1250dc02884831e1e066c3c880dd277640ea028d2e901c500a6028800b00524ba4b1040298016001c321808300fa00a4b10407d9d9a4b349798ccc801f014404195530bd60cd4baa800e80bf4f5c0b34051a7ae059c0058643010603bc77987cf000e096c9eb851b102a530449b80510b4e184c30485c3000e4f5c00d808302d10146041825b07120cc42568da70906066c02f4007822a035403c807d102a002c07780ed026e014400389d905fa4f5c32180830c5a227c50a8481302623540628431264904c634481d31fa904560058083102a03b409b83e9000e27649eb86430c5a15f427a98130022120405940ed81de014400586430a36020c40a88d50e5e140466691fb02624bca070c16d0d161a1c07640b39ece48b4349929880a3002c07780830c86205409a800713b20bf49eb80b3100e200c206840f01e2226c304805110a102ce0058083006f190c30f80831999001e077800b0c86020c40a84cd0b1e163401b8007016656cc30f8ccc8167101c1cb82fd102a) (ReplayFast.packedGroup 6 0x35244a1871d2b22354a0b6c00d02374f5c9d1979f2a32046a072c84308a200342c181010cd20394bcf93a327ae341455d8c63180a1434063819504310396006810110861144049803905e221bc4e08ca70c461f2c22080e48203012469340e5ab36270a040c39705fa20640bf8f35099a101cad9848511160fbc2c78505030a487457c94ef0e1d01260248d5f0372024c6a08147310e00340f48c6300921f2c69a8abb1abe160c0ca866f1092093423187e70e4264f41ba99451ab610ec2ec838f176a34144a585df08666454040943d0399012600681e91a82210ca5893d72a32009c0248147180a341414f81011a6a2aec06381950cda0394a9f842d02d9012655d8d4129623014bcf8ca727ae3414013884308a2003404987cb0bb20e9422b8cf12fba0a9a006cd41001a2aec0de8d5f1086641423a8049004e0a7a0decd41001a2aec419813b01260bf454f85f90bbe05520dccd41012621246ad85df2b6506a654f8092834b2134049404f8eda1b342a240298052013a0cfc1a5033e42ec0fc9286834b486c84d82112441067e0fe90b8833b031442c8d5283370234602419990b203620cbc4c92ccd0626421800a830f301442c8bfe83070bf40bfd3332b6603ec27c401180221edc0f488af00fe148c065858f0232060c0f597f330360b2c4798493041207f4873817f0cc2197429b86fb234a25643cd417f8f6e1ec40bf418380221edc0f4809b00fd05fe27c8af6813714f404d417d9e363bec0df8e7a82f3438c0ee918881eb033417980f482ef011400541718476091a05fc0bf2315059633f81470275058647b80de819b00e455840af815e46ac8518207248502be5c380ae80df1db4a92806f006900e600b8abb019a05845428aa50ea200e455a94b115364f5ca518aad02b619cc0cc80c71566546451685b9218900e601c80cc82c3210c2d48abb008a4f5c0b28aad0492155454d80cd154a11ec55081130a565464152821f15720fd4b258c8305222acc41081608103020403c85e50be1009e42185df004d05b64218817004e2614baa873882d719fc005416980fe18420b3c0c70cc24d620b0d4113261023e3e8808e804f009c295415982f6109c055411b98c630146a98d0500c30a443bf80608013046c1e1800903026332003d731000d055e106872a82ab201c205880282a70bf42f888c9100d036e12a80da8263075c098414f90321164011402b805600bc32f414d8efe1facbfd4055908e087c02a40f7813a036406e89d50129001e00380f68177001c05d4149800e1c7a027c007009d050e00382ec827b001c0f34017800e005a08cc007023104ee00381a48273001c3074135800e0f5a094c0070a95045e00390de822b001ca294113800e4ada088c00729c504260038bd6820b001c9d540f3800e14c2078c00732b503be00386c881db001ca4340eb800e2b0a071c007289d03860038d4e81bf001c22740dd800e319a06cc007181103560038d44819b001c55f40cb800e1922064c007190903160038d568183001c66940b3800e381a052c007195502860038c36813b001c6844095800e34aa049c0071ab9020e0038d3880ff001c327407d800e3902036c0070c95019e1bc86e51f9d0196003864c80c7001c0a68ca680bf57ecbf9871a80bb0e843ee4027804e1a74a58805f08fe56cc02e405f804e1a74a8c93d72f3e60b402f946500f2537ca9d405d804e1a74a8c93d7296208ec02e963b305a136202ec02500b9017ec1696b328c9009e34e9905044611d412a89350225007e39e872f102e009c082801e80bb329c69a829f1a0a301445d847b0035011e00383928087017476680d0800b3834002401d800e053a009c00727050046003809480174d94003c0b33206020c00386cf084a4f5c033800701065e6408388610549001e17e800701062054009801d0022002c9eb85730ed214dc4d087870086568cae180cb29ba56cc4644043808e024a008c00b01aa004c008811d2df601fc00e401180265bbcc0e80630022017c03e80430b4d00460318617000e004c17e8815104e01b403289b90022024c3c889a08127020c39980cc80cb001c26f401180be004c0c8807d2dde001c1c2801109020194493406d803a56cc413806300be001c0098881331206dcb77806d045608a449081770142027440583b12cb23df488d80933302142a049c07d000e020c088857309c6024a050c01305fa001c40a8116813b140c40a8083043600740148ef12b66004c0368921000e06dc114822b104e017c0f499891d261c3c04e87910ae614dc06580e0813b001c00982fd102a2682036c06300d9024e39885230a6e1a4c2e791e3221625b491d406d803a00a4ad98007002606dc17e8815100e24bc44d95a680c7185c02f801d000e01f400981b703220bf4b778083102a127403180d5104e26841228803100e0b7407886470afe1cb429b88c901961c3c3c580110902249c7888ee30bdd018e023801c80bf0074041807d000e004c0db812905fa011c403840f10060b74ad9800b102a191c11f80f10afe07640058617000e020c04e854e808f002c17e80070106018c11f401d8106007427f4043800e01b200ec007002606dcc8281128027036400996ef01060e1400e94b109fd007602196ef0106004c050870d003a5bbc01481090149010e00980432dde)))) (q (q (ReplayFast.packedGroup 6 0x5b3428a80d1018e0cd40ae80cd2c8601e42ac809a818f1484068851b2b96039c06340d181e2058a063c51500360ef49e7817b01e20574061c1270271026e03f867880d713cc40c947b02d2026c308406380c601ac83e81fb22d5028e05181f2817f507cbbc40998e02026205ec13d019902c64cb952d023a0bf41ee84a4814728c41a940a185fa03ec2c8409d813a028401e409d813a002c41f94b111920fc444280fc814307a4005803132510276006802527ae002c2b5856d0525016605f80d72196082c8cb40439c1a006c02180d10246028c02c403b9c1a006c0cf99a3007622bc08e86d8810731f419e406380d607f4108907280c3006c45780110cf1009e0898025004e005a026c5f9004901160b280cc807b00f40b58025007a006c00580170276177c295822301b500f600d847d006211ec012803d10b220fc3c3804d022e027408a8baf059e317a01ec47b08fa114417e803d107e11f4076802508f611443c38044809b11ec018802701e9011601880d9014a035406e80c505ca0e4429680bc807b03b4018867f01ba013406c82e5107e1e1c06297fd0b320fd4374810480634e8c0188061016100c6018800d007a020c012403181424f5c0308a9b1036003406380e501c24e7c00d8195020225ac4b78947117e2ffc5fb88432f3e1ddc286866d05fa11445ee80c3008a2fec25994a3027e084c2a68063047612ec60180312fa25f6c51b40c381860032080c0611536003441e82f1182a030c60940e180c22ff2063c06101b1030e01380248163061c06c40a18152018405893a3001a2a6c050808300790286094837b014102c603093a30bd22ff431580d8813b06645ff4083801a14b4041406181520184006852d0a56020e17e815480c3210c237847527ae546400d8083013a33fc69f8c5f00c2348204ed519108611bc041847527ae003406180b100360034092806110b20252041c0a9108611d400d93d708de1144006803f025e04dc08f829102360b44bea84bb073e020c06380e50139020e0068779067e23b44a480c30202143442c808304da038209bc0b1001904bea8c812590b2031208fc84308ea006c9eb84510522046c3cc890e82371de44c6898f129221c40b380c2820319842a840e590b20032061c859013902f62cc8ec5029902c642c80dc815300940064093903204da046c69d02a901ae107815680bf017c09240638efa047a024c81902a100e628f806a801b345c01c8b4b0092024c00680631abe15540cd4063834a0032026c67f0291012601c8b4b001a19fc0a4800d0cfe4e7c0054039807207a4006867f0016349c42193d71a0a19840248473180a031c0268d350b0e5804c91807f036206bca6780bd2afa4292026c00d0cfe002c049884300924f5c6828473180a031c3c286612929012600680930cfe002c653808d0fc2301201cc093001a18bc33f87cb060a002c4218039194e0234602847918c6143c9e086a30d4a2ed46a589f1033900e6006867f0236002a006c0931a82003402480a91abe00e418781010b021f940318c6308c601344d1862306da2bec2e58d050ada054a031c101001a02a40248039061e357c049804d13461f942c081e90f96188c126843b2b6653042e5812f2fe606842d193330e46252c2288f80809b02a40d48d5e8073012469380a91abe024c54f800d03d2018c01c804d08d605ca026cabb012618ec00681e918c604fc2c080a91abe01240318413016235043e580c3048e0394ce38bb5088e049402640e598c604fc3f289bd12ae16d42e5852a8187018c01c8399012618ec00681e918c604fc0548d5f08c61f942c08049082602c46a0823b2bce03942238bb52ba226f44db8957138a22e42db9573042e12ec68280c3299903961ca93a1009a5f3c31f974d02f23fb201cc0a90072050a031c0630152357c024800d01261f2c22e8101019a18ec2208193335e2724cd987250e2e65bc6e040398152357c006809308ca039420981010d862724964852f007103960548d5f0092024c072826880c702a403140e581ca05b440c8d410126159c35380a91abe003423286c3139221ac02481e901621e0c6a0817119e202a46af8093153e05d42fe4171832207a46318845027e33140b8919682db02a46af800d0fca01240f480b10666350404980e50322533c0bf816d0c6e06e405d417f8152012400681e90162357c6a08093154a32dc31d81b882db0ccc00681e9299e06440548d5f1a8206c40b68427034606e46b4863f02fd06e6063821502e2432a0d1c0930c762b5c0638821217505fe19981e9299e5604865416d801a02a46af8465066607a46a080930d722b5c6b4863b0c7e4a6a072c0a91abe003423286c3139221ac6a0964b19e2024c2fe843b072a329a054c0e51a82012400681e9012605b45788dfb0c765464707817f08265e7c9d193d70346318c6138d9f0522031c05482472ec2579415890aa815302a4865417f809205b46a080e51bf65464707809315e218ec4218451001a07a43e58cc7088226ac0c999af179a239ca588c2705ca35243a6875d0eae339c705863f0a2a592ca4c856701521384045812b0f62367cc0781b31d9a031c1a190a90a8a430c1b786d30c361b04866416da96205b401c883f0ee230149eb8d052a32024c42185d90c76114400687cb0ce6031c6538193335e) (q (ReplayFast.packedGroup 6 0x243f6813f07b645ac147847f265a0c6cc96401f802a038c00d80310322001c21d8041014a037404a84551eca550a00ac031032201049eb855501b2042448a898b01ee5464062400f90b2002c020803118be1c4c6508d210e863442004c0411a8e00c422f812108aa317a003c009000e01cc26240098016001c17e8817030a201a003c00904b600b40f4800f003e00ac004800f000e1b3cbb4802304c24d140ea80f9283a02fca0f8014801f0024007802383160942007c02d000e06b4004813500565da436781ab001e182c9a281d5283a005602a800a801f5f9c26083c7050204d2004c00900fe208c0194009800e0024019806510320104c94800e801300cc01d8331000e00cc0d381ab005a06b409a802b006a0bec01183e9002a07a401d86090082169c09885372a7216ac3b781f1001208a404e87ef00820f0c0c783bf0612633416b830b03b24c8cb3480e91252408c441833726d2434a004c76f142a08dc207873300121354b394023802a0bf40038033035a00ec304802d0b82024c26b804310061234be996952a7204d200ac033000e06ac0f4803b0c12145440c802d0fde008c6bf81770bca00542a18053006e5c3401e8236806f02dc14991830bc5005628a86091afe20640d682fd035624bc0f480410a6e3f4c28c8053002a00e4b238e330a4a065c5e5941b01d2012c01e83270516040c1db9695161e0c2415e9041080200dc484403b800e145401d81e9285e1c4c0bb835c8077002c00388190062017201bc87b0de61be4652844100f900ce1bc805100fd001e032800700e6032c02f401f807a556409a4007800e007c07f886105fa1224403401f831207a401e80330016007ca0e4033907e002a003c25b00ca001a016c037019600dc026800b00620bf440b8041004200cc016806100c6025c021801b007611fc47889231de624da031c05102d1018617e80210092096c021855502d2128403740338016013401b93d72c421e4c056402b806600aa01bc04d001600c440b805d00c200dc26040618016205c01893d700be1b3c212405f85fa0de424e8fce80bb0bf412d8066809b002c020803132520134421404180ee01ac02e80df103601ec035805d0766037c1dd810d2802010202ec05d0151010602084fe80bb018c020825b00ba061440c8e0d00bd01761cb96cd00da018c020825b00d6383403c84c50a821334211833500ba01a40304079823a38340db97db117a13145908ac531be0fbc35d808e808301b402097cf00ef01b403580630152383403b8111030501dea6080a88083091c036806b00c601e403b80972e1a533c02081b5025604740b08fce80f3018c054806d005e3834235818280ef018c036802f00d6006c03c8077016a020203bc06300da00bc009807680f35b34031806d005e01ac00d981d00f102060ac801680ef018c00d807700f22c0400b8089084e026203cc3211f9d01de03580630036025cb8681b500ae048c01340758e8a034c0f081e31fb101ae03580a880e30264044406b80c601b40358e0d136901ae03580a880db018c002406b80c601ac0368005084e0622036c25b000e56cc0068941010101ae0318447005d018e17e80630cfe641409d80a90bbe5672032c0310015018ec82800a805f00bc0024061803600140038e0d129a0474cd196cd099a1824055405f8196073a029c5bd0072010a026c1e90079010e40c86090259003e008800f0906010c4578f0e804f1fc40fe820f01050046006802700220332022c427011662040a7953e805f06dc009c00d002600bc020816f002600940269498805f051c02080bd027a63ac0ad4013802600bc043800c805f00340178041008a0ae400240458082059402980b92c962aaa017c00d010e017c00d82470a5600bc00b817b03d220640308427008a265c2c79499029602c2030c52b005e05ecb98802f02f65f9c03081b10b5e00bc006974f323e06343ff80711db501860bd81e9019a011404c894d0111017e0178053046101160bd81e90116033403b9554805f017c38584c10d3e00bc0c0815f320a08e4022405f800a56f4295405d80be01741e04041808202a2029c165035a051c066404180a6010412398b88083018c03085e727ae01042b692cf052621d2031c0612e6201849eb8041010a4b3c3df8ef080c314ac029c05327ae0102029d2cf009b1ec40464007836e001a00bc06301450016003800505fa02340544007803600140038133002e206440b881b001a01342b38307019a58640be4017903203ac03289d6800f0014003852a8027013400640078036001c0bd818105fa014a003c005000e004c2ef80a8802714ac00240118062005a003c005000e1a7c003801105fa006c03a801308950046a3d8610800f1c2c002c25b0022006c00280cb000d0016035806d04b60014b66801100c22ad4065835c80db0bf403580050302014e05089a6800f4b9c057400584b6006c099801b102e206c00880052c3210840be8efb156a2a94204884d01dd001640d80110ab600140298efa800b205c3db8011003628945b685c1000a003400081cf000e0142002c06d15b60012035c0110036096c06592e70895004603c86150b1e161c008815d0c2a1ec4a2f80a88023096c00d817b00d601e412d801b02f618542c386110022033203cc25b00f209e400d40798186) (ReplayFast.packedGroup 3 0x4f2001c2fd00021a740aa80248003009400580010d9e4f5c2124001800e002417e88170002000c11888cb046a4f5c08c87332449001e0048007003225041ae4003801200649eb8007128200048ad800f0006070c3408380801f00249eb915b0062001c06f8941102e0bf400080cb0ca60084401807f00921db4174874b0f0e043cbf285e1019e042a004c005000303cc00380090002002c018803f01be4f5c00781450ae6205c01882fd093e06ec04f849d27ae013c1ae400f8012002c003800100510026005800f0322001c21d8041102e00c406f82fd093e005400d825b108a668c0d980e3013e007c05980c90182))) (q (ReplayFast.packedGroup 2 0x18943368059084e01d2005c00700060004017982d06d6041c00980050082029c018869d0e16238c1b080a90ace016c2e1830700130004009801d008e18943eb4007800214ac00180010e160104017800502825cc440d801b000e009c02b4007800a006c4578091002e011403840038002000c29580250bbe) (q (ReplayFast.packedGroup 1 0xbcc16836b0082029c01881070d3a009400e800900b6170c0f7400b8016000c003801b000200bc1b58041000a029c01880130e165dfc00e80470176) (ReplayFast.packedGroup 0 0x2200340018001000e004c002937d0e16002c2b3823d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38756 : (runProg 6 (evenMask 217) (s38756,get4 s38756 0) p38756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3098,(R Z6776 u111 111),(R u1 Z4 1)⟩,⟨Z717,(R (R Z4140 u32 32) u96 96),Z7425,Z717⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5241 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2319,Z5795,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z172 68),Z3373,Z6910,(R u68 Z172 68)⟩,⟨(R u90 Z895 90),(R Z4720 u120 120),(R Z7724 u111 111),(R u90 Z895 90)⟩,⟨(R Z1601 u96 96),Z5485,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2455,Z6034,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z372 68),Z3579,Z7071,(R u68 Z372 68)⟩,⟨Z1088,(R Z4882 u78 78),Z1088,Z1088⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5602 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2694,Z6298,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z581 68),Z3780,(R Z7235 u111 111),(R u68 Z581 68)⟩,⟨Z1211,Z5036,Z1211,Z1211⟩,⟨(R u57 Z2086 57),Z5686,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),Z6574,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u64 Z3174 64),Z6818,(R u65 Z23 65)⟩,⟨Z736,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7450 u111 111),Z736⟩,⟨Z1473,(R Z5275 u106 106),Z1473,Z1473⟩,⟨Z2353,Z5823,Z2353,Z2353⟩⟩,⟨⟨Z225,Z3422,Z6941,Z225⟩,⟨Z950,(R (R (R Z4800 u32 32) u78 78) u96 96),(R Z7812 u111 111),Z950⟩,⟨Z1723,(R (R Z5514 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2507,Z6094,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z422 65),Z3620,Z7114,(R u65 Z422 65)⟩,⟨Z1120,Z4930,Z1120,Z1120⟩,⟨(R u117 Z1917 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6358,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z622,Z3832,Z7297,Z622⟩,⟨(R u121 Z1276 121),(R (R Z5102 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2158,Z5722,Z2158,Z2158⟩,⟨(R u57 Z2920 57),Z6674,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3259 u123 123) u128 128),Z6846,(R u68 (R u65 Z63 65) 68)⟩,⟨Z762,(R (R Z4464 u32 32) u96 96),(R Z7480 u111 111),Z762⟩,⟨Z1510,(R Z5309 u120 120),Z1510,Z1510⟩,⟨Z2377,Z5855,Z2377,Z2377⟩⟩,⟨⟨(R Z280 u78 78),Z3469,Z7014,(R Z280 u78 78)⟩,⟨(R u4 Z984 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1779,(R Z5550 u106 106),Z1779,Z1779⟩,⟨Z2602,Z6164,Z2602,Z2602⟩⟩,⟨⟨Z514,Z3677,Z7148,Z514⟩,⟨Z1151,(R (R Z4982 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u104 Z1966 104),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2747 117),Z6434,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z655,Z3878,Z7339,Z655⟩,⟨(R u90 Z1336 90),Z5135,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5750,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6729,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3317,Z6885,(R u4 Z154 4)⟩,⟨(R (R Z810 u78 78) u96 96),Z4596,Z7639,(R (R Z810 u78 78) u96 96)⟩,⟨Z1571,(R (R Z5438 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2410,Z5970,Z2410,Z2410⟩⟩,⟨⟨Z329,Z3531,Z7049,Z329⟩,⟨(R u53 Z1027 53),(R (R Z4861 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1816,Z5586,Z1816,Z1816⟩,⟨(R Z2660 u123 123),Z6238,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z544,Z3729,(R Z7185 u111 111),Z544⟩,⟨Z1175,(R Z5008 u120 120),Z1175,Z1175⟩,⟨Z2022,(R (R Z5650 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u53 Z2763 53),Z6488,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z671,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7395 u111 111),Z671⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨Z2275,(R Z5773 u106 106),Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z6752,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3102 u123 123),Z6782,(R u1 Z8 1)⟩,⟨Z721,(R (R Z4318 u32 32) u96 96),Z7430,Z721⟩,⟨Z1429,(R (R Z5245 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2328,Z5801,Z2328,Z2328⟩⟩,⟨⟨(R u1 Z176 1),Z3382,Z6915,(R u1 Z176 1)⟩,⟨(R u90 Z905 90),(R Z4742 u78 78),Z7750,(R u90 Z905 90)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨Z2461,Z6046,Z2461,Z2461⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3585,Z7078,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1100,(R Z4889 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2707,Z6312,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z589 68),Z3787,(R Z7254 u111 111),(R u68 Z589 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5044,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5704 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),(R Z6590 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3205 u128 128),Z6822,(R u65 Z28 65)⟩,⟨Z743,(R (R Z4442 u32 32) u96 96),Z7456,Z743⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨Z2357,(R Z5834 u120 120),Z2357,Z2357⟩⟩,⟨⟨Z248,Z3428,Z6967,Z248⟩,⟨Z961,(R Z4825 u78 78),(R Z7830 u111 111),Z961⟩,⟨Z1734,(R (R Z5518 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6121,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3639,Z7124,(R u65 Z430 65)⟩,⟨Z1124,Z4957,Z1124,Z1124⟩,⟨(R Z1946 u40 40),(R (R Z5622 u32 32) u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2732 53),Z6374,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z639,Z3839,Z7302,Z639⟩,⟨(R u90 Z1315 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2189,(R Z5728 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z6690 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3265 64),(R Z6853 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z780,Z4512,Z7508,Z780⟩,⟨(R u90 Z1533 90),(R (R Z5418 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5860,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨Z302,Z3488,(R Z7028 u111 111),Z302⟩,⟨(R u4 Z990 4),(R (R Z4845 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2608,Z6182,Z2608,Z2608⟩⟩,⟨⟨Z519,Z3686,Z7156,Z519⟩,⟨Z1157,(R (R Z4986 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1990,(R (R Z5638 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z659,Z3882,Z7358,Z659⟩,⟨(R u90 Z1340 90),(R Z5156 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z5757 u106 106) u120 120),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z2951 57),Z6735,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3327,Z6890,(R u68 Z160 68)⟩,⟨(R u65 Z843 65),(R Z4608 u120 120),(R Z7657 u111 111),(R u65 Z843 65)⟩,⟨(R Z1576 u32 32),(R (R Z5442 u32 32) u96 96),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2414,Z5986,Z2414,Z2414⟩⟩,⟨⟨Z334,Z3539,Z7054,Z334⟩,⟨(R u117 Z1056 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),(R (R Z5590 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6254,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z551 4),Z3737,Z7192,(R u4 Z551 4)⟩,⟨Z1179,(R (R Z5017 u106 106) u120 120),Z1179,Z1179⟩,⟨(R u104 Z2060 104),(R Z5659 u120 120),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2787 117),Z6506,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z705,(R Z4013 u78 78),Z7402,Z705⟩,⟨Z1381,(R (R Z5222 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2287,(R Z5778 u106 106),Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z6757,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),Z6789,(R u1 Z14 1)⟩,⟨Z725,Z4352,Z7435,Z725⟩,⟨(R Z1445 u96 96),(R Z5258 u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2345 u111 111),Z5809,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3388,Z6928,(R u65 Z206 65)⟩,⟨Z935,(R Z4748 u78 78),Z7774,Z935⟩,⟨(R u65 Z1694 65),(R Z5505 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2470 64),Z6058,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z395 1),Z3591,Z7095,(R u1 Z395 1)⟩,⟨Z1108,(R Z4896 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1900 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,Z6322,Z2716,Z2716⟩⟩,⟨⟨Z599,Z3801,Z7274,Z599⟩,⟨(R u57 Z1248 57),Z5054,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),(R (R Z5713 u106 106) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2848 117),Z6614,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3209,Z6827,(R u65 Z32 65)⟩,⟨(R Z753 u111 111),(R (R Z4450 u32 32) u96 96),Z7461,(R Z753 u111 111)⟩,⟨Z1495,Z5291,Z1495,Z1495⟩,⟨Z2361,Z5838,Z2361,Z2361⟩⟩,⟨⟨Z254,Z3445,Z6977,Z254⟩,⟨Z968,(R (R (R Z4829 u32 32) u78 78) u96 96),Z968,Z968⟩,⟨(R Z1760 u106 106),Z5531,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6130,Z2560,Z2560⟩⟩,⟨⟨Z453,Z3645,Z7129,Z453⟩,⟨Z1128,(R Z4969 u106 106),Z1128,Z1128⟩,⟨(R u104 Z1951 104),(R (R Z5626 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2738 117),Z6394,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z645,Z3862,Z7315,Z645⟩,⟨(R u90 Z1325 90),(R (R Z5121 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2207,(R Z5734 u120 120),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z6704 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3270 64),Z6865,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z784 u32 32),Z4552,(R Z7564 u111 111),(R Z784 u32 32)⟩,⟨Z1553,Z5428,Z1553,Z1553⟩,⟨Z2402,Z5867,Z2402,Z2402⟩⟩,⟨⟨Z310,Z3495,Z7037,Z310⟩,⟨(R u68 Z1006 68),(R Z4850 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1797,Z5565,Z1797,Z1797⟩,⟨Z2613,Z6206,Z2613,Z2613⟩⟩,⟨⟨Z529,Z3712,Z7168,Z529⟩,⟨Z1163,(R (R Z4990 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2001 u40 40),(R (R Z5642 u32 32) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2755 53),Z6468,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z663,Z3886,Z7375,Z663⟩,⟨Z1349,Z5171,Z1349,Z1349⟩,⟨Z2250,(R Z5762 u106 106),Z2250,Z2250⟩,⟨(R u121 Z2974 121),Z6739,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3339,Z6901,(R u68 Z164 68)⟩,⟨(R u65 Z854 65),(R Z4658 u120 120),Z7665,(R u65 Z854 65)⟩,⟨Z1593,Z5456,Z1593,Z1593⟩,⟨Z2418,Z6002,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z345 4),Z3545,Z7059,(R u4 Z345 4)⟩,⟨(R u117 Z1064 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z6262,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z560 4),Z3754,Z7197,(R u4 Z560 4)⟩,⟨Z1185,(R Z5025 u120 120),Z1185,Z1185⟩,⟨(R u104 Z2071 104),(R Z5669 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2806,(R Z6522 u111 111),Z2806,Z2806⟩⟩,⟨⟨Z709,Z4080,Z7412,Z709⟩,⟨(R Z1392 u123 123),Z5233,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2292 u106 106),(R (R Z5784 u106 106) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3057 64),Z6764,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3148 117) 121),Z6802,(R u1 Z18 1)⟩,⟨Z731,(R (R Z4372 u32 32) u96 96),Z7442,Z731⟩,⟨Z1469,Z5267,Z1469,Z1469⟩,⟨Z2349,Z5815,Z2349,Z2349⟩⟩,⟨⟨(R u65 Z213 65),Z3415,Z6935,(R u65 Z213 65)⟩,⟨Z942,(R Z4765 u78 78),(R Z7788 u111 111),Z942⟩,⟨Z1706,(R (R Z5510 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2493,Z6074,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z402 1),Z3596,Z7108,(R u1 Z402 1)⟩,⟨Z1116,(R (R Z4908 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),(R Z6338 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z615,Z3808,(R Z7290 u111 111),Z615⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5092 u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2151,Z5717,Z2151,Z2151⟩,⟨(R u64 Z2877 64),Z6634,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3220 64),Z6839,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z757 u111 111),(R (R (R Z4455 u32 32) u96 96) u120 120),Z7470,(R Z757 u111 111)⟩,⟨Z1499,Z5297,Z1499,Z1499⟩,⟨Z2366,(R Z5848 u120 120),Z2366,Z2366⟩⟩,⟨⟨(R Z275 u78 78),Z3460,Z6992,(R Z275 u78 78)⟩,⟨(R u4 Z976 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z5540,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6154,Z2585,Z2585⟩⟩,⟨⟨(R Z466 u26 26),Z3671,Z7137,(R Z466 u26 26)⟩,⟨Z1137,Z4978,Z1137,Z1137⟩,⟨(R u104 Z1962 104),(R (R Z5630 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2742 117),Z6414,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z649 u78 78),Z3874,Z7333,(R Z649 u78 78)⟩,⟨(R u90 Z1330 90),(R (R Z5125 u32 32) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2217,Z5740,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z6716,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u64 Z3278 64),(R Z6878 u111 111),(R u4 Z147 4)⟩,⟨(R Z806 u78 78),(R Z4586 u106 106),Z7601,(R Z806 u78 78)⟩,⟨Z1567,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1567,Z1567⟩,⟨Z2406,Z5954,Z2406,Z2406⟩⟩,⟨⟨Z322,Z3503,Z7043,Z322⟩,⟨(R u68 Z1013 68),(R Z4857 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨Z2639,(R Z6222 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z538,Z3721,Z7179,Z538⟩,⟨Z1169,(R Z5002 u106 106),Z1169,Z1169⟩,⟨(R u104 Z2009 104),(R (R Z5646 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2759 53),(R Z6481 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z667,(R Z3976 u78 78),Z7388,Z667⟩,⟨Z1363,Z5184,Z1363,Z1363⟩,⟨Z2264,(R Z5767 u106 106),Z2264,Z2264⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z6745 u111 111),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3353,Z6906,(R u68 Z168 68)⟩,⟨(R Z885 u26 26),Z4676,(R Z7682 u111 111),(R Z885 u26 26)⟩,⟨Z1597,(R Z5472 u106 106),Z1597,Z1597⟩,⟨Z2423,(R Z6018 u111 111),Z2423,Z2423⟩⟩,⟨⟨(R u68 Z365 68),Z3550,(R Z7065 u111 111),(R u68 Z365 68)⟩,⟨Z1070,(R Z4878 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,(R Z6282 u111 111),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z566 4),Z3763,Z7206,(R u4 Z566 4)⟩,⟨(R Z1203 u32 32),(R Z5032 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5676 u120 120),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u53 Z2810 53),Z6554,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z713,Z4116,(R Z7420 u111 111),Z713⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2299,Z5789,Z2299,Z2299⟩,⟨Z3072,Z6770,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3099 u123 123) u128 128),Z6777,(R u1 Z5 1)⟩,⟨Z718,(R (R Z4202 u32 32) u96 96),Z7426,Z718⟩,⟨(R u90 Z1422 90),(R (R Z5242 u32 32) u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2320,Z5796,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z173 68),Z3375,Z6912,(R u68 Z173 68)⟩,⟨(R u90 Z899 90),(R Z4737 u78 78),(R Z7727 u111 111),(R u90 Z899 90)⟩,⟨(R Z1602 u96 96),Z5488,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u64 Z2457 64),Z6038,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3581,Z7072,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1090,(R Z4886 u78 78),Z1090,Z1090⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5603 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2700,Z6302,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z583 68),Z3782,(R Z7245 u111 111),(R u68 Z583 68)⟩,⟨(R Z1229 u96 96),(R Z5038 u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),Z5692,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),Z6582,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3183,Z6819,(R u65 Z24 65)⟩,⟨Z737,(R (R (R Z4432 u32 32) u96 96) u106 106),Z7451,Z737⟩,⟨Z1474,(R Z5276 u106 106),Z1474,Z1474⟩,⟨Z2354,(R Z5824 u120 120),Z2354,Z2354⟩⟩,⟨⟨Z228,Z3424,Z6942,Z228⟩,⟨Z954,(R Z4810 u78 78),(R Z7815 u111 111),Z954⟩,⟨Z1724,(R (R Z5515 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3633,(R Z7115 u111 111),(R u65 Z424 65)⟩,⟨Z1121,Z4936,Z1121,Z1121⟩,⟨Z1924,(R (R Z5619 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z6362,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z623,Z3833,Z7298,Z623⟩,⟨(R u121 Z1277 121),Z5114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z5723,Z2159,Z2159⟩,⟨(R u57 Z2921 57),(R Z6678 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3260 u111 111) u123 123) u128 128),Z6848,(R u68 (R u65 Z64 65) 68)⟩,⟨Z765,(R (R Z4466 u32 32) u96 96),(R Z7483 u111 111),Z765⟩,⟨Z1520,Z5310,Z1520,Z1520⟩,⟨Z2382,Z5856,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3470,Z7018,Z281⟩,⟨(R u4 Z986 4),(R (R Z4839 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z5551,Z1782,Z1782⟩,⟨Z2605,Z6170,Z2605,Z2605⟩⟩,⟨⟨Z515,Z3682,(R Z7149 u111 111),Z515⟩,⟨Z1153,(R (R Z4983 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1968,(R (R Z5635 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6436,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z656,Z3879,(R Z7340 u111 111),Z656⟩,⟨(R u90 Z1337 90),(R Z5144 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5751,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z2946,Z6731,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3319,Z6886,(R u4 Z156 4)⟩,⟨Z811,Z4600,Z7641,Z811⟩,⟨Z1572,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1572,Z1572⟩,⟨Z2411,Z5974,Z2411,Z2411⟩⟩,⟨⟨Z330,Z3533,(R Z7050 u111 111),Z330⟩,⟨(R u53 Z1032 53),(R (R Z4862 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,(R (R Z5587 u32 32) u96 96),Z1817,Z1817⟩,⟨(R Z2661 u123 123),Z6242,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z545,Z3732,Z7186,Z545⟩,⟨Z1176,Z5011,Z1176,Z1176⟩,⟨(R Z2029 u111 111),(R (R Z5651 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2784 117),Z6494,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z672,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7398,Z672⟩,⟨Z1373,Z5217,Z1373,Z1373⟩,⟨Z2276,(R Z5774 u106 106),Z2276,Z2276⟩,⟨(R u57 Z3010 57),Z6754,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3103 u123 123) u128 128),Z6783,(R u1 Z9 1)⟩,⟨Z722,(R (R Z4320 u32 32) u96 96),(R Z7431 u111 111),Z722⟩,⟨Z1430,(R (R Z5246 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2330,(R Z5803 u120 120),Z2330,Z2330⟩⟩,⟨⟨(R u1 Z180 1),Z3384,Z6917,(R u1 Z180 1)⟩,⟨(R u90 Z908 90),(R Z4743 u78 78),(R Z7763 u111 111),(R u90 Z908 90)⟩,⟨(R u1 Z1663 1),Z5496,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2464 64),Z6050,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z387,Z3586,(R Z7079 u111 111),Z387⟩,⟨Z1101,(R (R Z4890 u78 78) u120 120),Z1101,Z1101⟩,⟨(R u53 Z1881 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2713 u120 120),Z6314,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3789,Z7261,(R u68 Z590 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5048,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z5705,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),Z6594,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3206 u128 128),Z6824,(R u65 Z29 65)⟩,⟨Z745,(R (R Z4444 u32 32) u96 96),Z7457,Z745⟩,⟨Z1481,Z5284,Z1481,Z1481⟩,⟨Z2358,Z5835,Z2358,Z2358⟩⟩,⟨⟨Z249,Z3430,(R Z6968 u111 111),Z249⟩,⟨Z964,(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z7843 u111 111),Z964⟩,⟨Z1735,(R (R Z5519 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3641,(R Z7125 u111 111),(R u65 Z431 65)⟩,⟨Z1125,Z4959,Z1125,Z1125⟩,⟨(R Z1948 u40 40),(R (R Z5623 u32 32) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2735 53),Z6386,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z640,Z3840,Z7303,Z640⟩,⟨(R u90 Z1316 90),(R (R Z5118 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z5729,Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z6692 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3266 64),Z6859,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z781 u32 32),(R Z4514 u106 106),Z7518,(R Z781 u32 32)⟩,⟨Z1535,(R Z5421 u106 106),Z1535,Z1535⟩,⟨(R Z2398 u78 78),Z5861,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z303,Z3489,(R Z7031 u111 111),Z303⟩,⟨(R u68 Z999 68),(R Z4846 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,Z5558,Z1790,Z1790⟩,⟨Z2609,Z6186,Z2609,Z2609⟩⟩,⟨⟨Z523,Z3707,Z7163,Z523⟩,⟨Z1158,(R (R (R Z4987 u32 32) u96 96) u120 120),Z1158,Z1158⟩,⟨Z1995,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z6458,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z660,Z3883,Z7366,Z660⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨Z2242,(R Z5758 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z6736,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3331,Z6897,(R u68 Z161 68)⟩,⟨(R u65 Z845 65),Z4612,Z7658,(R u65 Z845 65)⟩,⟨Z1590,(R Z5450 u120 120),Z1590,Z1590⟩,⟨Z2415,Z5990,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z335 4),Z3540,Z7056,(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),(R (R Z4866 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6256,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z554 4),Z3738,Z7193,(R u4 Z554 4)⟩,⟨Z1180,Z5021,Z1180,Z1180⟩,⟨(R u104 Z2061 104),Z5662,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2788 117),Z6514,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z706,(R Z4028 u78 78),Z7407,Z706⟩,⟨(R Z1389 u123 123),Z5228,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2289 u106 106),(R Z5780 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),Z6760,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),(R Z6790 u111 111),(R u1 Z15 1)⟩,⟨Z728,(R Z4356 u120 120),Z7439,Z728⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨Z2346,(R Z5812 u120 120),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z207 65),Z3390,(R Z6929 u111 111),(R u65 Z207 65)⟩,⟨Z938,(R Z4749 u78 78),(R Z7779 u111 111),Z938⟩,⟨(R u65 Z1698 65),Z5506,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2473 64),Z6062,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3593,Z7103,(R u1 Z396 1)⟩,⟨Z1110,(R (R Z4898 u78 78) u120 120),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u120 120),Z6330,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z602,Z3803,Z7283,Z602⟩,⟨(R u57 Z1250 57),(R (R Z5060 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R Z5714 u106 106),Z2140,Z2140⟩,⟨(R Z2857 u120 120),(R Z6618 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3211,Z6829,(R u65 Z33 65)⟩,⟨(R Z754 u111 111),(R (R Z4452 u32 32) u96 96),Z7464,(R Z754 u111 111)⟩,⟨Z1496,(R Z5294 u120 120),Z1496,Z1496⟩,⟨Z2363,(R Z5839 u120 120),Z2363,Z2363⟩⟩,⟨⟨Z257,Z3446,(R Z6979 u111 111),Z257⟩,⟨Z969,(R (R (R Z4830 u32 32) u78 78) u96 96),Z969,Z969⟩,⟨Z1761,(R Z5532 u106 106),Z1761,Z1761⟩,⟨Z2576,Z6134,Z2576,Z2576⟩⟩,⟨⟨(R Z461 u26 26),Z3647,Z7133,(R Z461 u26 26)⟩,⟨Z1129,Z4972,Z1129,Z1129⟩,⟨(R u104 Z1952 104),(R (R Z5627 u32 32) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2739 117),Z6402,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z646 u78 78),Z3866,Z7316,(R Z646 u78 78)⟩,⟨(R u90 Z1326 90),(R (R Z5122 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2210,Z5736,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6713,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3272 64),Z6867,(R u68 (R u65 Z117 65) 68)⟩,⟨Z791,(R Z4556 u106 106),Z7567,Z791⟩,⟨Z1564,Z5429,Z1564,Z1564⟩,⟨Z2403,(R Z5869 u120 120),Z2403,Z2403⟩⟩,⟨⟨Z315,Z3498,Z7038,Z315⟩,⟨(R u68 Z1008 68),(R Z4851 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z5570,Z1802,Z1802⟩,⟨Z2623,Z6214,Z2623,Z2623⟩⟩,⟨⟨Z531,Z3713,(R Z7170 u111 111),Z531⟩,⟨Z1164,Z4991,Z1164,Z1164⟩,⟨Z2003,(R (R (R Z5643 u32 32) u96 96) u120 120),Z2003,Z2003⟩,⟨(R u53 Z2756 53),Z6474,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z664,Z3890,Z7379,Z664⟩,⟨Z1353,(R Z5174 u120 120),Z1353,Z1353⟩,⟨Z2254,(R (R Z5764 u106 106) u120 120),Z2254,Z2254⟩,⟨(R u121 (R u90 Z2976 90) 121),Z6740,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3341,Z6902,(R u68 Z165 68)⟩,⟨Z859,(R Z4660 u120 120),(R Z7670 u111 111),Z859⟩,⟨Z1594,Z5463,Z1594,Z1594⟩,⟨Z2419,Z6014,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z346 4),Z3546,Z7061,(R u4 Z346 4)⟩,⟨(R u117 Z1065 117),(R Z4874 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,Z6266,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z561 4),Z3756,Z7198,(R u4 Z561 4)⟩,⟨Z1186,Z5028,Z1186,Z1186⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5670 u106 106),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z710,Z4088,Z7414,Z710⟩,⟨(R Z1393 u123 123),Z5234,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2293,(R (R Z5785 u106 106) u120 120),Z2293,Z2293⟩,⟨(R u64 Z3069 64),Z6767,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3149 117) 121),Z6806,(R u65 Z20 65)⟩,⟨Z732,(R (R Z4422 u32 32) u96 96),Z7444,Z732⟩,⟨Z1470,(R Z5268 u106 106),Z1470,Z1470⟩,⟨Z2350,(R Z5819 u120 120),Z2350,Z2350⟩⟩,⟨⟨(R u65 Z214 65),Z3417,Z6936,(R u65 Z214 65)⟩,⟨Z944,(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z7791 u111 111),Z944⟩,⟨Z1712,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u104 Z2495 104),Z6082,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z415 65),Z3603,Z7109,(R u65 Z415 65)⟩,⟨Z1117,Z4918,Z1117,Z1117⟩,⟨(R u117 Z1911 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2723 53),(R Z6340 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z619,Z3809,Z7293,Z619⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5093,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2154,Z5718,Z2154,Z2154⟩,⟨(R Z2882 u40 40),Z6638,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3221 64),Z6840,(R u4 (R u1 Z38 1) 4)⟩,⟨Z758,(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7471 u111 111),Z758⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨Z2367,(R Z5849 u120 120),Z2367,Z2367⟩⟩,⟨⟨(R Z276 u78 78),Z3462,(R Z6998 u111 111),(R Z276 u78 78)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨Z2599,Z6156,Z2599,Z2599⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3672,Z7140,(R (R Z488 u78 78) u106 106)⟩,⟨Z1138,(R (R Z4979 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u104 Z1963 104),(R (R Z5631 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3875,Z7334,(R Z650 u78 78)⟩,⟨(R u90 Z1331 90),(R (R Z5126 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2219,Z5742,Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z6719,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u64 Z3281 64),Z6879,(R u4 Z151 4)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4588 u106 106),(R Z7602 u111 111),(R (R Z807 u78 78) u96 96)⟩,⟨Z1568,(R (R Z5434 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2407,Z5958,Z2407,Z2407⟩⟩,⟨⟨Z323,Z3505,Z7045,Z323⟩,⟨(R u68 Z1015 68),(R Z4858 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,(R Z5582 u120 120),Z1813,Z1813⟩,⟨Z2645,Z6226,Z2645,Z2645⟩⟩,⟨⟨Z540,Z3722,Z7180,Z540⟩,⟨Z1172,Z5003,Z1172,Z1172⟩,⟨(R u104 Z2010 104),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2760 53),(R Z6482 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z668,(R Z3994 u78 78),(R Z7389 u111 111),Z668⟩,⟨Z1367,(R Z5189 u120 120),Z1367,Z1367⟩,⟨Z2267,(R Z5768 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3000 57),Z6746,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3355,Z6907,(R u68 Z169 68)⟩,⟨Z887,(R Z4696 u120 120),(R Z7685 u111 111),Z887⟩,⟨Z1598,Z5473,Z1598,Z1598⟩,⟨Z2424,(R Z6020 u111 111),Z2424,Z2424⟩⟩,⟨⟨(R u68 Z366 68),Z3574,Z7066,(R u68 Z366 68)⟩,⟨Z1076,(R (R Z4879 u78 78) u120 120),Z1076,Z1076⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5599 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2679,(R Z6284 u111 111),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z574 68),Z3775,Z7216,(R u68 Z574 68)⟩,⟨(R Z1207 u32 32),Z5033,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5683 u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u53 Z2817 53),Z6556,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z714,Z4118,Z7421,Z714⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5238 u32 32) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2310,(R Z5792 u120 120),Z2310,Z2310⟩,⟨Z3076,Z6772,Z3076,Z3076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3100 u123 123) u128 128),Z6780,(R u1 Z6 1)⟩,⟨Z719,(R (R Z4204 u32 32) u96 96),Z7427,Z719⟩,⟨(R u90 Z1423 90),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2321,(R Z5798 u120 120),Z2321,Z2321⟩⟩,⟨⟨(R u68 Z174 68),Z3376,Z6913,(R u68 Z174 68)⟩,⟨(R u90 Z901 90),(R (R (R Z4738 u32 32) u78 78) u96 96),Z7737,(R u90 Z901 90)⟩,⟨(R Z1603 u96 96),Z5492,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2458,Z6040,Z2458,Z2458⟩⟩,⟨⟨(R u68 Z377 68),Z3582,Z7073,(R u68 Z377 68)⟩,⟨Z1093,(R Z4887 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1864 68),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,Z6304,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z586 68),Z3784,Z7248,(R u68 Z586 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5041,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R Z5698 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2822 53),Z6586,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3203,Z6820,(R u65 Z25 65)⟩,⟨Z739,(R (R Z4434 u32 32) u96 96),Z7453,Z739⟩,⟨Z1475,Z5278,Z1475,Z1475⟩,⟨Z2355,Z5829,Z2355,Z2355⟩⟩,⟨⟨Z242,Z3425,(R Z6943 u111 111),Z242⟩,⟨Z956,(R (R (R Z4813 u32 32) u78 78) u96 96),Z7823,Z956⟩,⟨Z1726,(R (R Z5516 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3635,Z7116,(R u65 Z427 65)⟩,⟨Z1122,(R (R Z4953 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1942,(R (R Z5620 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z6366,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z637,Z3835,Z7299,Z637⟩,⟨(R u121 Z1279 121),(R (R Z5115 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,Z5724,Z2161,Z2161⟩,⟨(R u57 Z2922 57),Z6682,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3261 u111 111) u128 128),Z6851,(R u68 (R u65 Z65 65) 68)⟩,⟨Z767,(R (R Z4468 u32 32) u96 96),Z7484,Z767⟩,⟨(R (R Z1521 u26 26) u32 32),Z5311,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2388,(R Z5858 u120 120),Z2388,Z2388⟩⟩,⟨⟨Z289,Z3471,(R Z7019 u111 111),Z289⟩,⟨(R u4 Z987 4),(R Z4840 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5552,Z1787,Z1787⟩,⟨Z2606,Z6174,Z2606,Z2606⟩⟩,⟨⟨Z517,Z3683,Z7150,Z517⟩,⟨Z1154,(R (R Z4984 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1975,(R (R Z5636 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R Z6438 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z657,Z3880,Z7349,Z657⟩,⟨(R u90 Z1338 90),Z5147,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2239 u123 123),(R Z5753 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2948 57),Z6732,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3323,Z6888,(R u4 Z157 4)⟩,⟨(R u1 Z814 1),Z4604,Z7653,(R u1 Z814 1)⟩,⟨Z1573,(R (R Z5440 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2412,Z5978,Z2412,Z2412⟩⟩,⟨⟨Z332,Z3534,Z7051,Z332⟩,⟨(R u53 Z1038 53),(R (R Z4863 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨(R Z2663 u123 123),Z6246,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z546,Z3733,Z7190,Z546⟩,⟨Z1177,(R Z5012 u106 106),Z1177,Z1177⟩,⟨(R u104 Z2057 104),(R (R Z5652 u32 32) u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u117 Z2785 117),Z6498,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z676,(R Z4004 u78 78),Z7399,Z676⟩,⟨Z1375,(R Z5218 u120 120),Z1375,Z1375⟩,⟨Z2278,(R (R Z5775 u106 106) u120 120),Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z6755,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),Z6784,(R u1 Z12 1)⟩,⟨Z723,(R Z4332 u106 106),Z7432,Z723⟩,⟨(R u90 Z1435 90),(R Z5254 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2342 u111 111),Z5804,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3385,Z6923,(R u1 Z186 1)⟩,⟨Z913,(R Z4744 u78 78),Z7764,Z913⟩,⟨(R u65 Z1689 65),(R Z5499 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2466 64),Z6054,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3587,Z7080,(R u1 Z389 1)⟩,⟨Z1104,(R Z4891 u78 78),Z1104,Z1104⟩,⟨(R u53 Z1885 53),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2714 u120 120),Z6316,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3791,(R Z7262 u111 111),(R u68 Z592 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5052 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5709 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2846 117),Z6602,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3207 u128 128),Z6825,(R u65 Z30 65)⟩,⟨Z748,(R (R Z4446 u32 32) u96 96),(R Z7458 u111 111),Z748⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨Z2359,Z5836,Z2359,Z2359⟩⟩,⟨⟨Z250,Z3441,Z6974,Z250⟩,⟨Z966,(R (R (R Z4827 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1736,(R (R Z5520 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6123,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z436,Z3642,Z7126,Z436⟩,⟨Z1126,Z4960,Z1126,Z1126⟩,⟨Z1949,(R (R Z5624 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z6388,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z641,Z3854,(R Z7304 u111 111),Z641⟩,⟨(R u90 Z1317 90),(R (R Z5119 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,Z5730,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6694,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3267 64),(R Z6860 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z782 u32 32),Z4520,Z7535,(R Z782 u32 32)⟩,⟨(R u90 Z1544 90),Z5424,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5864 u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z304,Z3491,Z7032,Z304⟩,⟨(R u68 Z1002 68),(R Z4847 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1791,Z5559,Z1791,Z1791⟩,⟨Z2610,Z6194,Z2610,Z2610⟩⟩,⟨⟨Z525,Z3708,(R Z7164 u111 111),Z525⟩,⟨Z1160,(R (R Z4988 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1998 u40 40),(R (R Z5640 u32 32) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2753,Z6462,Z2753,Z2753⟩⟩,⟨⟨Z661,Z3884,(R Z7367 u111 111),Z661⟩,⟨Z1346,(R Z5161 u120 120),Z1346,Z1346⟩,⟨Z2243,(R Z5760 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z6737,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3335,(R Z6898 u111 111),(R u68 Z162 68)⟩,⟨(R u65 Z849 65),Z4616,Z7660,(R u65 Z849 65)⟩,⟨Z1591,(R Z5454 u106 106),Z1591,Z1591⟩,⟨Z2416,Z5994,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z339 4),Z3542,Z7057,(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),(R Z4868 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),(R (R Z5592 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6258,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z555 4),Z3739,Z7194,(R u4 Z555 4)⟩,⟨Z1181,Z5022,Z1181,Z1181⟩,⟨(R u104 Z2065 104),(R Z5664 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2789 117),Z6518,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z707,(R (R Z4070 u32 32) u96 96),Z7409,Z707⟩,⟨(R Z1390 u123 123),(R Z5231 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2290 u106 106),(R Z5782 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),(R Z6761 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3136 117) 121),Z6791,(R u1 Z16 1)⟩,⟨Z729,Z4364,Z7440,Z729⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨(R Z2347 u111 111),(R Z5813 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3412,Z6933,(R u65 Z208 65)⟩,⟨Z940,(R Z4750 u78 78),Z7780,Z940⟩,⟨(R u65 Z1700 65),Z5508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2476 u40 40),Z6066,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R u1 Z398 1),Z3594,(R Z7104 u111 111),(R u1 Z398 1)⟩,⟨Z1113,(R Z4901 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1905 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u120 120),Z6334,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z603,Z3805,(R Z7284 u111 111),Z603⟩,⟨(R u57 Z1251 57),Z5072,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2147,(R Z5715 u106 106),Z2147,Z2147⟩,⟨(R u64 Z2868 64),Z6622,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3218 64),Z6835,(R u65 Z34 65)⟩,⟨(R Z755 u111 111),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7465 u111 111),(R Z755 u111 111)⟩,⟨Z1497,Z5295,Z1497,Z1497⟩,⟨Z2364,(R Z5843 u120 120),Z2364,Z2364⟩⟩,⟨⟨Z264,Z3456,Z6980,Z264⟩,⟨Z970,(R (R (R Z4831 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨(R Z1762 u106 106),Z5534,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6138,Z2581,Z2581⟩⟩,⟨⟨Z462,Z3649,(R Z7134 u111 111),Z462⟩,⟨Z1134,(R Z4975 u120 120),Z1134,Z1134⟩,⟨(R u104 Z1954 104),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2740 117),Z6406,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z647 u78 78),Z3868,Z7328,(R Z647 u78 78)⟩,⟨(R u90 Z1328 90),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2212,Z5737,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z6714,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3275 64),Z6874,(R u68 (R u65 Z118 65) 68)⟩,⟨Z793,(R Z4558 u106 106),Z7576,Z793⟩,⟨Z1565,(R (R Z5431 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2404,(R Z5871 u120 120),Z2404,Z2404⟩⟩,⟨⟨Z316,Z3500,Z7041,Z316⟩,⟨(R u68 Z1010 68),(R Z4852 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,Z5571,Z1803,Z1803⟩,⟨Z2634,Z6218,Z2634,Z2634⟩⟩,⟨⟨Z532,Z3718,Z7173,Z532⟩,⟨Z1165,(R Z4998 u120 120),Z1165,Z1165⟩,⟨(R u104 Z2004 104),(R (R Z5644 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2757 53),Z6478,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z665,Z3891,(R Z7380 u111 111),Z665⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2256,(R Z5765 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2977 121),Z6743,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3351,Z6904,(R u68 Z166 68)⟩,⟨Z864,Z4672,Z7671,Z864⟩,⟨Z1595,(R (R Z5469 u106 106) u120 120),Z1595,Z1595⟩,⟨Z2420,Z6016,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z351 4),Z3547,Z7063,(R u4 Z351 4)⟩,⟨(R u117 Z1067 117),(R Z4875 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5596 u32 32) u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2673,Z6278,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z563 4),Z3757,(R Z7199 u111 111),(R u4 Z563 4)⟩,⟨Z1189,Z5029,Z1189,Z1189⟩,⟨(R u104 Z2078 104),(R Z5671 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2808 53),Z6534,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z711,(R Z4106 u120 120),Z7418,Z711⟩,⟨Z1394,(R (R Z5235 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2294 u106 106),(R Z5786 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),Z6768,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z6814,(R u65 Z21 65)⟩,⟨Z733,(R (R Z4424 u32 32) u96 96),Z7445,Z733⟩,⟨Z1471,(R Z5270 u106 106),Z1471,Z1471⟩,⟨Z2351,Z5821,Z2351,Z2351⟩⟩,⟨⟨(R u65 Z218 65),Z3418,Z6937,(R u65 Z218 65)⟩,⟨Z947,(R Z4777 u78 78),Z7792,Z947⟩,⟨Z1713,(R (R Z5512 u32 32) u96 96),Z1713,Z1713⟩,⟨(R u104 Z2498 104),(R Z6090 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u65 Z418 65),Z3611,Z7110,(R u65 Z418 65)⟩,⟨Z1118,(R (R Z4924 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u117 Z1913 117),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6342,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z620,Z3823,Z7295,Z620⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5095,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2156,Z5719,Z2156,Z2156⟩,⟨(R u57 Z2916 57),(R Z6642 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3237,Z6844,(R u4 (R u1 Z39 1) 4)⟩,⟨Z759,(R (R Z4458 u32 32) u96 96),Z7472,Z759⟩,⟨Z1508,(R Z5303 u120 120),Z1508,Z1508⟩,⟨Z2368,Z5850,Z2368,Z2368⟩⟩,⟨⟨Z277,Z3465,Z7005,Z277⟩,⟨(R u4 Z980 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,(R Z5542 u106 106),Z1770,Z1770⟩,⟨Z2600,(R Z6158 u111 111),Z2600,Z2600⟩⟩,⟨⟨Z493,Z3674,Z7141,Z493⟩,⟨Z1146,(R (R Z4980 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u104 Z1964 104),(R (R Z5632 u32 32) u96 96),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z653,Z3876,Z7336,Z653⟩,⟨(R u90 Z1334 90),(R Z5128 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6727,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 (R Z3286 u32 32) 64),(R Z6881 u111 111),(R u4 Z152 4)⟩,⟨(R (R Z808 u78 78) u96 96),Z4592,Z7623,(R (R Z808 u78 78) u96 96)⟩,⟨Z1569,(R (R Z5435 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2408,Z5962,Z2408,Z2408⟩⟩,⟨⟨Z327,Z3527,Z7046,Z327⟩,⟨(R u68 Z1016 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,(R Z5583 u120 120),Z1814,Z1814⟩,⟨Z2646,Z6234,Z2646,Z2646⟩⟩,⟨⟨Z541,Z3725,Z7181,Z541⟩,⟨Z1173,Z5004,Z1173,Z1173⟩,⟨(R u104 Z2013 104),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2761 53),(R Z6484 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z669,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7392 u111 111),Z669⟩,⟨Z1368,(R (R Z5209 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2273,(R (R Z5770 u106 106) u120 120),Z2273,Z2273⟩,⟨(R u57 Z3001 57),Z6748,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3359,Z6908,(R u68 Z170 68)⟩,⟨(R Z888 u26 26),(R Z4716 u120 120),Z7701,(R Z888 u26 26)⟩,⟨Z1599,Z5476,Z1599,Z1599⟩,⟨Z2426,Z6022,Z2426,Z2426⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3575,Z7069,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1081,(R Z4880 u78 78),Z1081,Z1081⟩,⟨(R u68 Z1859 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,Z6286,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z577 68),Z3776,Z7229,(R u68 Z577 68)⟩,⟨(R Z1208 u32 32),Z5034,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5684,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u53 Z2818 53),Z6562,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z715,Z4120,Z7423,Z715⟩,⟨(R Z1418 u26 26),(R (R Z5239 u32 32) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2316,Z5793,Z2316,Z2316⟩,⟨Z3092,Z6774,Z3092,Z3092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3101 u123 123) u128 128),Z6781,(R u1 Z7 1)⟩,⟨Z720,(R Z4240 u120 120),Z7429,Z720⟩,⟨(R u90 Z1424 90),(R (R Z5244 u32 32) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2326,Z5800,Z2326,Z2326⟩⟩,⟨⟨Z175,Z3378,(R Z6914 u111 111),Z175⟩,⟨Z903,(R Z4740 u78 78),(R Z7738 u111 111),Z903⟩,⟨(R Z1604 u96 96),Z5493,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u64 Z2460 64),Z6044,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3583,Z7077,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1095,(R Z4888 u78 78),Z1095,Z1095⟩,⟨(R u53 Z1874 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,Z6310,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z587 68),Z3786,Z7253,(R u68 Z587 68)⟩,⟨(R Z1231 u120 120),Z5042,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2121 121),(R Z5703 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),Z6588,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3204,Z6821,(R u65 Z27 65)⟩,⟨Z742,(R (R Z4438 u32 32) u96 96),Z7454,Z742⟩,⟨Z1476,(R Z5281 u120 120),Z1476,Z1476⟩,⟨Z2356,(R Z5833 u120 120),Z2356,Z2356⟩⟩,⟨⟨Z243,Z3427,Z6944,Z243⟩,⟨Z958,(R Z4819 u78 78),(R Z7827 u111 111),Z958⟩,⟨Z1729,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6118,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3637,Z7118,(R u65 Z428 65)⟩,⟨Z1123,(R Z4956 u106 106),Z1123,Z1123⟩,⟨(R Z1945 u40 40),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2731 53),Z6370,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z638,Z3837,Z7300,Z638⟩,⟨(R u121 Z1280 121),(R (R Z5116 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,Z5725,Z2162,Z2162⟩,⟨(R u57 Z2926 57),(R Z6689 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3263 u111 111) u123 123),Z6852,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z779 u32 32),(R Z4474 u106 106),(R Z7486 u111 111),(R Z779 u32 32)⟩,⟨(R u90 Z1531 90),Z5312,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5859 u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z301,Z3472,Z7020,Z301⟩,⟨(R u4 Z989 4),(R Z4841 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R Z5555 u120 120),Z1788,Z1788⟩,⟨Z2607,Z6178,Z2607,Z2607⟩⟩,⟨⟨Z518,Z3684,Z7154,Z518⟩,⟨Z1155,(R (R Z4985 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1977,(R (R Z5637 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z658,Z3881,Z7353,Z658⟩,⟨(R u90 Z1339 90),(R Z5149 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5755 u106 106),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2949 57),Z6733,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3325,Z6889,(R u4 Z158 4)⟩,⟨(R u65 Z840 65),(R Z4606 u120 120),Z7656,(R u65 Z840 65)⟩,⟨(R Z1574 u32 32),(R (R Z5441 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2413,Z5982,Z2413,Z2413⟩⟩,⟨⟨Z333,Z3538,Z7053,Z333⟩,⟨(R u117 Z1053 117),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1822 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2665 u123 123),Z6250,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z548 4),Z3735,Z7191,(R u4 Z548 4)⟩,⟨Z1178,(R Z5014 u106 106),Z1178,Z1178⟩,⟨(R u104 Z2058 104),Z5655,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2786 117),Z6502,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z677,(R (R Z4012 u78 78) u106 106),Z7400,Z677⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨Z2285,(R Z5776 u106 106),Z2285,Z2285⟩,⟨(R u57 Z3012 57),Z6756,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3116 53) 57),Z6788,(R u1 Z13 1)⟩,⟨Z724,Z4344,Z7434,Z724⟩,⟨(R u90 Z1436 90),Z5257,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2344 u111 111),(R Z5807 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3386,Z6924,(R u65 Z202 65)⟩,⟨Z917,(R Z4746 u78 78),Z7772,Z917⟩,⟨(R u65 Z1692 65),Z5500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z6056,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z392 1),Z3589,Z7083,(R u1 Z392 1)⟩,⟨Z1107,(R Z4895 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1887 53),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2715 u120 120),Z6318,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z595,Z3792,Z7268,Z595⟩,⟨Z1235,(R Z5053 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5712 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2847 117),Z6610,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3208 u128 128),(R Z6826 u111 111),(R u65 Z31 65)⟩,⟨Z752,(R (R Z4448 u32 32) u96 96),Z7459,Z752⟩,⟨Z1487,Z5289,Z1487,Z1487⟩,⟨Z2360,Z5837,Z2360,Z2360⟩⟩,⟨⟨Z251,Z3443,Z6975,Z251⟩,⟨Z967,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z967,Z967⟩,⟨Z1744,Z5529,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6124,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z440,Z3644,Z7128,Z440⟩,⟨Z1127,(R (R Z4966 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1950 u40 40),(R (R Z5625 u32 32) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2737 117),(R Z6390 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z644,Z3861,Z7305,Z644⟩,⟨(R u90 Z1319 90),(R (R Z5120 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2198,Z5731,Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R Z6702 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3269 64),Z6861,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z783 u32 32),(R Z4540 u120 120),(R Z7561 u111 111),(R Z783 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5427 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5866,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨Z309,Z3493,(R Z7034 u111 111),Z309⟩,⟨(R u68 Z1004 68),(R (R Z4849 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1796,Z5564,Z1796,Z1796⟩,⟨Z2611,Z6202,Z2611,Z2611⟩⟩,⟨⟨Z526,Z3710,(R Z7167 u111 111),Z526⟩,⟨Z1161,(R (R Z4989 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2000 u40 40),(R (R Z5641 u32 32) u96 96),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z662,Z3885,Z7373,Z662⟩,⟨Z1347,(R Z5168 u120 120),Z1347,Z1347⟩,⟨Z2245,(R Z5761 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2973 121),Z6738,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3337,Z6899,(R u68 Z163 68)⟩,⟨(R u65 Z851 65),Z4620,(R Z7664 u111 111),(R u65 Z851 65)⟩,⟨Z1592,Z5455,Z1592,Z1592⟩,⟨Z2417,Z5998,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z340 4),Z3543,Z7058,(R u4 Z340 4)⟩,⟨(R u117 Z1062 117),(R Z4869 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,Z6260,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z557 4),Z3741,Z7195,(R u4 Z557 4)⟩,⟨Z1182,Z5023,Z1182,Z1182⟩,⟨(R u104 Z2067 104),(R (R Z5668 u106 106) u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2805 u120 120),Z6520,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z708,(R (R Z4072 u32 32) u96 96),Z7411,Z708⟩,⟨(R Z1391 u123 123),Z5232,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2291 u106 106),(R (R Z5783 u106 106) u120 120),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z6762,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3142 117) 121),Z6794,(R u1 Z17 1)⟩,⟨Z730,(R (R Z4370 u32 32) u96 96),(R Z7441 u111 111),Z730⟩,⟨Z1452,Z5263,Z1452,Z1452⟩,⟨Z2348,Z5814,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z212 65),Z3413,Z6934,(R u65 Z212 65)⟩,⟨Z941,(R (R (R Z4755 u32 32) u78 78) u96 96),Z7787,Z941⟩,⟨(R u65 Z1703 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2491 104),Z6070,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u1 Z401 1),Z3595,Z7107,(R u1 Z401 1)⟩,⟨Z1114,(R Z4903 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6336,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z609,Z3806,(R Z7287 u111 111),Z609⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5089 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2149,(R Z5716 u106 106),Z2149,Z2149⟩,⟨(R u64 Z2874 64),Z6624,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3219 64),(R Z6836 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z756 u111 111),(R (R (R Z4454 u32 32) u96 96) u120 120),Z7466,(R Z756 u111 111)⟩,⟨Z1498,Z5296,Z1498,Z1498⟩,⟨Z2365,Z5845,Z2365,Z2365⟩⟩,⟨⟨Z270,Z3458,(R Z6989 u111 111),Z270⟩,⟨(R u4 Z973 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),(R Z5538 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6142,Z2582,Z2582⟩⟩,⟨⟨(R Z464 u26 26),Z3651,Z7135,(R Z464 u26 26)⟩,⟨Z1135,Z4976,Z1135,Z1135⟩,⟨(R u104 Z1961 104),(R (R Z5629 u32 32) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z648 u78 78),Z3873,(R Z7329 u111 111),(R Z648 u78 78)⟩,⟨(R u90 Z1329 90),(R (R Z5124 u32 32) u96 96),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2215,(R Z5739 u120 120),Z2215,Z2215⟩,⟨(R u121 Z2940 121),Z6715,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3276 64),(R Z6875 u111 111),(R u4 Z144 4)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4576 u106 106) u120 120),Z7586,(R (R Z805 u78 78) u96 96)⟩,⟨Z1566,(R (R Z5432 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2405,Z5923,Z2405,Z2405⟩⟩,⟨⟨Z321,Z3501,Z7042,Z321⟩,⟨(R u68 Z1012 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5572,Z1805,Z1805⟩,⟨Z2635,Z6220,Z2635,Z2635⟩⟩,⟨⟨Z535,Z3719,Z7176,Z535⟩,⟨Z1167,Z4999,Z1167,Z1167⟩,⟨(R u104 Z2007 104),(R (R Z5645 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2758 53),Z6480,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z666,Z3892,Z7381,Z666⟩,⟨Z1361,(R Z5179 u120 120),Z1361,Z1361⟩,⟨Z2258,(R Z5766 u106 106),Z2258,Z2258⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6744,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3352,Z6905,(R u68 Z167 68)⟩,⟨Z877,Z4674,(R Z7679 u111 111),Z877⟩,⟨Z1596,(R Z5470 u106 106),Z1596,Z1596⟩,⟨Z2421,(R Z6017 u111 111),Z2421,Z2421⟩⟩,⟨⟨(R u68 Z361 68),Z3548,Z7064,(R u68 Z361 68)⟩,⟨(R u117 Z1069 117),(R Z4876 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6280,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z564 4),Z3759,Z7200,(R u4 Z564 4)⟩,⟨Z1195,Z5030,Z1195,Z1195⟩,⟨(R (R u104 Z2079 104) u120 120),Z5673,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u53 Z2809 53),Z6538,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z712,(R Z4108 u120 120),Z7419,Z712⟩,⟨Z1403,(R (R Z5236 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2295,(R Z5787 u106 106),Z2295,Z2295⟩,⟨(R u64 Z3071 64),Z6769,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3173 64),(R Z6815 u111 111),(R u65 Z22 65)⟩,⟨Z734,(R (R Z4426 u32 32) u96 96),Z7449,Z734⟩,⟨Z1472,(R Z5274 u106 106),Z1472,Z1472⟩,⟨Z2352,Z5822,Z2352,Z2352⟩⟩,⟨⟨(R u65 Z219 65),Z3420,Z6938,(R u65 Z219 65)⟩,⟨Z948,(R Z4781 u78 78),(R Z7800 u111 111),Z948⟩,⟨Z1715,(R (R Z5513 u32 32) u96 96),Z1715,Z1715⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6092 u111 111),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3613,Z7111,(R u65 Z421 65)⟩,⟨Z1119,Z4926,Z1119,Z1119⟩,⟨(R u117 Z1914 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z6350,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z621,Z3830,Z7296,Z621⟩,⟨(R u121 Z1274 121),Z5097,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,(R Z5721 u120 120),Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z6648,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z6845 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z760,(R (R Z4462 u32 32) u96 96),Z7479,Z760⟩,⟨Z1509,(R Z5307 u120 120),Z1509,Z1509⟩,⟨Z2376,Z5854,Z2376,Z2376⟩⟩,⟨⟨(R Z279 u78 78),Z3467,(R Z7006 u111 111),(R Z279 u78 78)⟩,⟨(R u4 Z982 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1773,(R Z5548 u106 106),Z1773,Z1773⟩,⟨Z2601,Z6162,Z2601,Z2601⟩⟩,⟨⟨Z512,Z3675,(R Z7142 u111 111),Z512⟩,⟨Z1150,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1150,Z1150⟩,⟨(R u104 Z1965 104),(R (R Z5633 u32 32) u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z654,Z3877,Z7338,Z654⟩,⟨(R u90 Z1335 90),(R Z5134 u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2230,(R Z5749 u120 120),Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z6728 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u64 (R Z3287 u32 32) 64),Z6884,(R u4 Z153 4)⟩,⟨(R Z809 u96 96),Z4593,(R Z7624 u111 111),(R Z809 u96 96)⟩,⟨Z1570,(R (R Z5436 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2409,Z5966,Z2409,Z2409⟩⟩,⟨⟨Z328,Z3528,Z7048,Z328⟩,⟨Z1018,(R (R Z4860 u78 78) u106 106),Z1018,Z1018⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨Z2649,Z6236,Z2649,Z2649⟩⟩,⟨⟨Z543,Z3727,Z7184,Z543⟩,⟨Z1174,Z5005,Z1174,Z1174⟩,⟨Z2016,(R (R (R Z5649 u32 32) u96 96) u120 120),Z2016,Z2016⟩,⟨(R u53 Z2762 53),Z6486,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z670,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7393,Z670⟩,⟨Z1370,(R Z5212 u106 106),Z1370,Z1370⟩,⟨Z2274,(R Z5772 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3002 57),Z6749,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3372,Z6909,(R u68 Z171 68)⟩,⟨(R Z890 u26 26),(R Z4718 u120 120),(R Z7702 u111 111),(R Z890 u26 26)⟩,⟨(R Z1600 u96 96),Z5480,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z371 68),Z3577,Z7070,(R u68 Z371 68)⟩,⟨Z1082,(R Z4881 u78 78),Z1082,Z1082⟩,⟨(R u68 Z1860 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,Z6294,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z580 68),Z3778,Z7234,(R u68 Z580 68)⟩,⟨Z1209,Z5035,Z1209,Z1209⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z6570,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z716,(R (R Z4138 u32 32) u96 96),Z7424,Z716⟩,⟨(R Z1419 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2318,Z5794,Z2318,Z2318⟩,⟨Z3094,Z6775,Z3094,Z3094⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38756 ok38756)
