import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s30330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90170020102166) (lf 90117)) (node (lf 8486322021408760414342) (lf 1144031962022789206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898083468) (lf 125358956118106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 1022435873675477028) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253509) (lf 112159112134700) (lf 990899676335603744) (lf 1253509)) (node (lf 8781442908838841073806) (lf 14362001452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 123159664312398) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 16845930564) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 12214902838) (lf 104465416306736) (lf 3422724115)) (node (lf 11511308765289750364184) (lf 123156980269102) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101305037) (lf 1144037465285181530) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756252) (lf 8117396131735627300876) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1810587) (lf 123158993608780) (lf 120959567364166) (lf 1810587)) (node (lf 127008023044291) (lf 8043699250522946633782) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 1022407285298987028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 114358739402766) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3391851) (lf 122055857782806) (lf 1204359)) (node (lf 12416524455) (lf 125359359041636) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418129) (lf 139653278580836) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 1130525563401519142) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 95666437521454) (lf 91270471270436) (lf 9597722763)) (node (lf 1080961229026295952) (lf 123159664312364) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191327264458147414166) (lf 1035953265466703950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 990910671921840216) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 1080963975053443126) (lf 104465953177656) (lf 83418980840614172431630340)) (node (lf 1564855) (lf 17046683700) (lf 1564855) (lf 1564855)) (node (lf 17114587355) (lf 139653010145404) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 127552744914956) (lf 3416479) (lf 3416479))) (node (node (lf 104463940632718) (lf 119855827861582) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047159881) (lf 963870384137617462) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 1022408384944848918) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 891794094777696276) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3252619) (lf 118757591285786) (lf 1351813)) (node (lf 24741897609229) (lf 125353386279012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823225868432) (lf 112158508171340) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856721) (lf 1130525564072607792) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472331) (lf 1035923580867362862) (lf 108862657576996) (lf 13758472331)) (node (lf 34638441930791) (lf 9371765740242601426990) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 131956428636244) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783927) (lf 639588115048153100) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797335) (lf 14362001413) (lf 8560289150480558047288) (lf 2214797335)) (node (lf 13356277955) (lf 117656066375732) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 990869989521358862) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 117656804573268) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 15034056780) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 1022413882771505178) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 7305739396888977145876) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204805) (lf 3408255) (lf 11140382752) (lf 204805)) (node (lf 91277957943850287122169894) (lf 1144050653720461432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995624981) (lf 1026943874033811532) (lf 51132995624981) (lf 51132995624981)) (node (lf 679987) (lf 1130525564609478712) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 8926167092) (lf 101166210285606) (lf 2214731789)) (node (lf 100617327796375) (lf 981880382318821422) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 8855419057754612645974) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905641107641) (lf 84671790792716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269787) (lf 16643981317) (lf 8117459212916736180292) (lf 1269787)) (node (lf 125907840311491) (lf 1144046255204073524) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1130485979371716622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 8560081961807954444302) (lf 3211553) (lf 3211553))) (node (node (lf 125355399856260) (lf 139646433132549) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 14630469716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 124808529051680) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 8117504222524730900500) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 7010555464011580047382) (lf 548871)) (node (lf 2751782949) (lf 123159933149274) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784527) (lf 14630748250) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 15235055652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1384593) (lf 119855693643820) (lf 13288128544) (lf 1384593)) (node (lf 1450033) (lf 16107044908) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 117656066375758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131109) (lf 1022439174492110918) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 8117459201921619902512) (lf 10134659219)) (node (lf 12416639145) (lf 981884780365135924) (lf 12416639145) (lf 12416639145)) (node (lf 69825364451415) (lf 1035947769384976474) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 7305793435686459179020) (lf 2089087) (lf 2089087))) (node (node (lf 1810573) (lf 1035940073541779532) (lf 118761215164496) (lf 1810573)) (node (lf 1035945575462789254) (lf 963870381587415094) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642341) (lf 1022421578950361108) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 122055320911886) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3539307) (lf 10335027226) (lf 1335435)) (node (lf 15637749925) (lf 15033401349) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540220432) (lf 139653412798566) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114718439) (lf 1022418282294476848) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 11678048302) (lf 96768029491236) (lf 10403045515)) (node (lf 12282388627) (lf 1144034160575987756) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1144050653250650190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 14496325720) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1144014369366392837) (lf 7674737348549831868472) (lf 1237015)) (node (lf 2089151) (lf 123158993141812) (lf 2089151) (lf 2089151)) (node (lf 123710025212113) (lf 1080989263216902244) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211529) (lf 8191020979543525720078) (lf 3211529) (lf 3211529))) (node (node (lf 122058542596238) (lf 125353386082382) (lf 122058542596238) (lf 122058542596238)) (node (lf 15638012103) (lf 1080987068085960758) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1022425977131155478) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 999880487445200916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3449251) (lf 828752495148040224) (lf 188423)) (node (lf 90673421184014633310388236) (lf 1080990363332509798) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728595) (lf 1035940071327039564) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 11812167728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961448974183116652550) (lf 1116988374025961518) (lf 8191345250811324891172) (lf 9961448974183116652550)) (node (lf 34638307680279) (lf 117659421818926) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008925627905540248) (lf 1080989262411497556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9372063017957162926262) (lf 78074720927756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3825410069) (lf 14630821978) (lf 8117450202418946539582) (lf 3825410069)) (node (lf 14161600707) (lf 131956428636212) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022413881831981068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 7674584203072756809742) (lf 3326229) (lf 3326229))) (node (node (lf 8338730055520019054755) (lf 15033491540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 13691224140) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 972862188551864346) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 101165002326036) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335889) (lf 95666571689989) (lf 999895880608120864) (lf 335889)) (node (lf 105015240155303) (lf 11677319212) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132995510293) (lf 8855464088253328293964) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 16845832248) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 15033475124) (lf 108862791794726) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1144009971320078382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1080987070233444438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521802424) (lf 990868890009731084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 155037179535370) (lf 1089660) (lf 114362363281476) (lf 155037179535370)) (node (lf 1026930679425286276) (lf 12214452278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1022425976594284558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 8117396132835138928654) (lf 3326241) (lf 3326241))) (node (node (lf 88858040197222780681601030) (lf 123159664697430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 16107044948) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 124809468690464) (lf 2056395) (lf 2056395)) (node (lf 3211609) (lf 8191345242015231868948) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 8117423158830949711894) (lf 286739)) (node (lf 3288670245) (lf 1035947770123173978) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 16107962480) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523751535) (lf 1022421580158320678) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646761) (lf 126452897726508) (lf 14496235552) (lf 1646761)) (node (lf 11215841098488869093392) (lf 981896874993221676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1117012562409111630) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 1022435876628267088) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403111059) (lf 100064484294710) (lf 114361021104176) (lf 10403111059)) (node (lf 136901614297241) (lf 639028) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195735) (lf 1035953273654001764) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 8117459182130410602508) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966546583) (lf 112159112527948) (lf 127557308317776) (lf 14966546583)) (node (lf 5436416071) (lf 963870381587464246) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 1022435872601735188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 82473304375316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3441009) (lf 8117360110635189665818) (lf 1597603)) (node (lf 8560118009301034123428) (lf 139653010219134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178579145) (lf 16644014200) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 936845486160740400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624369291) (lf 95666571952174) (lf 101166076067876) (lf 13624369291)) (node (lf 64324987297813) (lf 1144040757645852716) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865689) (lf 1144031961552699476) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 14764761180) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238889312262) (lf 13691297868) (lf 8117504242315940200504) (lf 10256777044238889312262)) (node (lf 17114325167) (lf 139646433083444) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095064) (lf 1144039658134405220) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326217) (lf 8117243010447808053262) (lf 3326217) (lf 3326217))) (node (node (lf 19327623192) (lf 136348368306254) (lf 19327623192) (lf 19327623192)) (node (lf 14564335817) (lf 9371981917422762115126) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 1022438071759241238) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 8117306064141126238228) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3391869) (lf 990882084149297184) (lf 1237127)) (node (lf 26941189349415) (lf 126452763689062) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698602707) (lf 1008923977966075980) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 1022424879901212728) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11745239183) (lf 1144009971319816197) (lf 127554355527716) (lf 11745239183)) (node (lf 93696104703966975552176150) (lf 136351119769646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1117015867454455960) (lf 126452159529044) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164280) (lf 7231790286609372577804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 1835143) (lf 8117540274411494113342) (lf 5973155865)) (node (lf 46734412161093) (lf 1080989262411497524) (lf 46734412161093) (lf 46734412161093)) (node (lf 134705812644037) (lf 1022431474018287628) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 90169483231246) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 126452763508820) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 14630469710) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 15234973722) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 8191210134026410508308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 119855827861509) (lf 936849882931986464) (lf 598057)) (node (lf 131403519221903) (lf 963865983540641836) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974708232082422267924) (lf 1035940072803582028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 1022435875420307518) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 131948911951877) (lf 122056931524646) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1008926174976098350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9371981935014948159574) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8117306059743079727116) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 17046741118) (lf 120959433146436) (lf 14698111115)) (node (lf 43435608825923) (lf 15033876534) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407143297191) (lf 1022435872199081998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 8117423154432903200782) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 1035945571099918422) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301325) (lf 119861129461846) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 1022408385884373028) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 7674539171474529533974) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 108861718052886) (lf 1204357)) (node (lf 7046832169) (lf 119855089664005) (lf 7046832169) (lf 7046832169)) (node (lf 44535523156041) (lf 126459138850916) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 1022431475763118118) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 8926494764) (lf 15570108448) (lf 1812045835)) (node (lf 11879702673) (lf 1144026463994478636) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415255) (lf 126458870415438) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 13959454800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 123157517230134) (lf 122057602613296) (lf 1220629)) (node (lf 1564735) (lf 1835060) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1080990369439416422) (lf 15101321431) (lf 15101321431)) (node (lf 1148555359906676926) (lf 118756651761676) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12819030159) (lf 9060384846) (lf 122060555403356) (lf 12819030159)) (node (lf 5973286981) (lf 8043744286519220420662) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205353373736) (lf 15234924564) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 738671705165398036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3359091) (lf 8117459189826991996954) (lf 303109)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353737) (lf 963882476215320652) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 1022435874480783408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797105876965343236) (lf 981880385204600878) (lf 104464611000356) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 95663149187118) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 119855089664084) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 15235530846) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1105998) (lf 118759604551736) (lf 14429905047)) (node (lf 1515697) (lf 136347495596084) (lf 1515697) (lf 1515697)) (node (lf 1859683) (lf 9372063008604333998182) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 738668406630514702) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 9060712526) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 13690847308) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 15234940950) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227975) (lf 7674638249566820237332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204807) (lf 3506557) (lf 855775192826560544) (lf 204807)) (node (lf 34637904994319) (lf 131949717749765) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 8412697194487219961932) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 1022431476971077688) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 1089588) (lf 96768163708966) (lf 1140973581)) (node (lf 105015777091735) (lf 8043699246124900122670) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 1144050653250650196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 81373255860236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393365) (lf 15436128358) (lf 120959030493246) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 1117019159478976564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 8560036925811680657422) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414891845003001860) (lf 136347495596039) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140365) (lf 16643981390) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 124806918242336) (lf 1941707) (lf 1941707)) (node (lf 3391829) (lf 7674737328758622568468) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253511) (lf 8925904940) (lf 12348489760) (lf 1253511)) (node (lf 131403384938639) (lf 1144014369366392876) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 117653516222542) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 12751495230) (lf 2056403) (lf 2056403))) (node (node (lf 936845489248256140) (lf 8321925125) (lf 8191183127821809025072) (lf 936845489248256140)) (node (lf 66524279136297) (lf 981880384600621102) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 1026943874973335642) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089211) (lf 7674638245168773726220) (lf 2089211) (lf 2089211))) (node (node (lf 1269909) (lf 112159246368844) (lf 114362497499206) (lf 1269909)) (node (lf 98531217785703672605851654) (lf 12214829110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 15234875406) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 107761669537806) (lf 3309863) (lf 3309863))) (node (node (lf 127005875298467) (lf 117656066375685) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 136353804124246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1022424878559035428) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 855766396733489174) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 7305658333195195957270) (lf 155653)) (node (lf 8486322024707362447494) (lf 1144031961552699399) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 52232238784583) (lf 126458467762266) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315497005) (lf 1022438072698765348) (lf 7315497005) (lf 7315497005))) (node (node (lf 1384581) (lf 8926117932) (lf 1044942872669356064) (lf 1384581)) (node (lf 8781505959783715651726) (lf 14630469676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65427317907479) (lf 1026938369496236110) (lf 65427317907479) (lf 65427317907479)) (node (lf 9224480056518695862450) (lf 1022431477910601798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 12214919222) (lf 7674728336952530599984) (lf 5570207763)) (node (lf 94300641405253634983526424) (lf 9371972905825460846638) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123160135155916) (lf 8486529214475047567450) (lf 123160135155916) (lf 123160135155916)) (node (lf 1711436586065690716) (lf 8191183108030599725068) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1220749) (lf 123158993625164) (lf 8560289158177139441734) (lf 1220749)) (node (lf 963880284776317062) (lf 1008918478931460150) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755045) (lf 1022408384810631188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 118756785979406) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3441003) (lf 127553416003606) (lf 1335431)) (node (lf 15637749927) (lf 125359359058020) (lf 15637749927) (lf 15637749927)) (node (lf 12396716465226540220488) (lf 131956831289446) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194343) (lf 1044959919260631078) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 819750798618968110) (lf 7305703376888051138596) (lf 10403029131)) (node (lf 1466419) (lf 1080981565829988396) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 125352647884878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 1022438076188426328) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645284720644) (lf 100063880069125) (lf 7969876246530466807864) (lf 10182981059645284720644)) (node (lf 17114325175) (lf 112155421147188) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 8855473108646722584676) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 666610812324053006) (lf 3514795) (lf 3514795))) (node (node (lf 122056126677134) (lf 15033475150) (lf 122056126677134) (lf 122056126677134)) (node (lf 13490512069) (lf 9371909859828724056118) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1130494776001740822) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162431) (lf 936830091722489876) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1613957) (lf 3375481) (lf 120956614574106) (lf 1613957)) (node (lf 26941055082509) (lf 1144039658134208517) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 1144026463994495052) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057856689) (lf 1044959919931719728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758505101) (lf 1080959575597105157) (lf 8117504231320823922724) (lf 13758505101)) (node (lf 34638441930775) (lf 112161863598126) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 15033401428) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 6493893502061884063756) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 14362386518) (lf 122058139484216) (lf 3825410071)) (node (lf 13624713411) (lf 1144031961552699444) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 124803965255692) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 999877188910317582) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 119855693643860) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 126457528238156) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1022421579353014298) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 7674674278363839266836) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335877) (lf 3441023) (lf 828759092217905184) (lf 335877)) (node (lf 97318524510375) (lf 139646433460229) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076869) (lf 1080987069562355788) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 1044959920468590648) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 5637570567) (lf 8117423167627042734118) (lf 3288473613)) (node (lf 105015642742935) (lf 123156979892270) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 9150566962934502342742) (lf 122610379350171) (lf 122610379350171)) (node (lf 136904835801273) (lf 792710503452639244) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 155032951603210) (lf 16644087928) (lf 8560181070686570725444) (lf 155032951603210)) (node (lf 125907840344261) (lf 1144050653250650164) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 124804099473422) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 96766553096206) (lf 3244321) (lf 3244321))) (node (node (lf 125355601207428) (lf 139646903238740) (lf 125355601207428) (lf 125355601207428)) (node (lf 100344827885064449117683724) (lf 1835092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 124809065988128) (lf 1958059) (lf 1958059)) (node (lf 3473751) (lf 8191291198819703324692) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 96767089967126) (lf 155659)) (node (lf 3288670247) (lf 1026940570734198874) (lf 3288670247) (lf 3288670247)) (node (lf 52232104534087) (lf 139652607492186) (lf 52232104534087) (lf 52232104534087)) (node (lf 131957302001868) (lf 16845668388) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1646737) (lf 15033491500) (lf 990906273405468704) (lf 1646737)) (node (lf 62125695688749) (lf 16643981356) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 1144031961552699470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 1044959921408114758) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 100064484245558) (lf 8560181059691454447664) (lf 10403094675)) (node (lf 12416639129) (lf 123157516566580) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451407) (lf 9371981937213971415130) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529118) (lf 8117450174931155845132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120956615032972) (lf 1080976069815566412) (lf 8191345275000580702288) (lf 120956615032972)) (node (lf 1035945575395639430) (lf 981884780365332534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227497) (lf 1022425976996937748) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 127552879132686) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7305649328194964455450) (lf 1597579)) (node (lf 12416589993) (lf 15033475196) (lf 12416589993) (lf 12416589993)) (node (lf 12396716465226540187664) (lf 136355548954736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911023) (lf 1022421580829409328) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 7010591500505180471332) (lf 11476787339)) (node (lf 100067571941522) (lf 131956428636204) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 139646433460302) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 15235481688) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 1144014369836744758) (lf 8117459206319666413624) (lf 10256632912558071889926)) (node (lf 12819292335) (lf 1144026463994478644) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 9372026978707803340900) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 8559955861018387841038) (lf 3227913) (lf 3227913))) (node (node (lf 999903581216882830) (lf 126452763508814) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14027399365) (lf 1144037462869262390) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 1130512368188047382) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 9932374036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3187075) (lf 855774093314916384) (lf 319495)) (node (lf 11068532857727317475340) (lf 1080990363466727526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 1117004865827668044) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 16845766704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9961593089371192508422) (lf 95665833492485) (lf 8560280132286187012132) (lf 9961593089371192508422)) (node (lf 30239992635415) (lf 119858445107246) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 1117018059967332436) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 5972893717) (lf 14630469639) (lf 107764890763326) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 15033401396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1022418279878557708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 8117306060842591354894) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 125353251864660) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 139651667968076) (lf 44535388921925) (lf 44535388921925)) (node (lf 909355) (lf 1022435873004388378) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 7231979442191768993812) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598033) (lf 9060122629) (lf 11811553312) (lf 598033)) (node (lf 97318524477583) (lf 918829986595848236) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327672045589) (lf 9150611993433217990732) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 125353251864628) (lf 114360350015526) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 963865983540953134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 123159664623702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9187586568371679461560) (lf 9395503116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269907) (lf 1015815) (lf 8117540277710028996676) (lf 1269907)) (node (lf 1026932878448541828) (lf 12214501430) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 1130512367651176462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 8191183109130111352846) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 1026938369496236039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 16643981396) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 127558583386144) (lf 2056363) (lf 2056363)) (node (lf 3227993) (lf 120956211920916) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 104463671476246) (lf 548883)) (node (lf 3825541157) (lf 1080983766262743130) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 16644833400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767374980) (lf 131950321729580) (lf 999920069864292384) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 123158993141804) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653084887) (lf 119855089664078) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 1022438075651555408) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 118759067680816) (lf 12013723795)) (node (lf 16711622825) (lf 688180) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 1080989269927788644) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148555360443678942) (lf 108861046964236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12819062927) (lf 1144026463994478597) (lf 120960775323736) (lf 12819062927)) (node (lf 5973286983) (lf 981884780365381686) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487820840) (lf 1022438071625023508) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473717) (lf 6789095454835348815892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 96767358402586) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1035953267547095140) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 139654620758136) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 1022431476434206768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 95663149137925) (lf 7674701308757696561188) (lf 7453250302387237781643)) (node (lf 11363446580124630417428) (lf 1144046255204073516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691760790363645214744) (lf 123159932780628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986667575) (lf 15235514460) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 13691314252) (lf 8191291218610912624696) (lf 12282175639)) (node (lf 1564857) (lf 117653516222516) (lf 1564857) (lf 1564857)) (node (lf 123709958095056) (lf 1080990362728530022) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178765) (lf 82472901722126) (lf 3178765) (lf 3178765))) (node (node (lf 19327623184) (lf 136348502523982) (lf 19327623184) (lf 19327623184)) (node (lf 15638077641) (lf 9372026953419035902006) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 1022439171270885398) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293509) (lf 90169885884436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3416479) (lf 999889283538255904) (lf 1368199)) (node (lf 26941189349391) (lf 126452897906790) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 963882478765523020) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 1022425979412856888) (lf 974965) (lf 974965))) (node (node (lf 11745222795) (lf 1144009971924451374) (lf 6789194543922755797030) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 11677958190) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1144040757645852756) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 7674512144379207122956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 15301640197) (lf 8191327250706466537534) (lf 10268893333)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644005) (lf 1022435872064864268) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 7305658328797149446158) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 126452897726548) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688525) (lf 1835086) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 124805575901216) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 8560145015501272629268) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 9060712453) (lf 972878680487821344) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 981880382318559276) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 9371981929517390020684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 1022438074443595838) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 131950321729588) (lf 127554489745446) (lf 11879456909)) (node (lf 1515577) (lf 8412697177994545545262) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 1117010363654537302) (lf 51133398294605) (lf 51133398294605)) (node (lf 1024123) (lf 8191093036038052151308) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 17046683655) (lf 122058944790596) (lf 14698111123)) (node (lf 47834058006599) (lf 126456051843126) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 1022439170734014478) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 8560145012202737745934) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 1080981567239487574) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323533) (lf 15034138710) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 1022413883442593828) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 8117261029244364079126) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 114359276273686) (lf 1335429)) (node (lf 7046897705) (lf 119855693922394) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 131956697071716) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 1022435873809694758) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 9060712492) (lf 7231871364596804927524) (lf 2885787659)) (node (lf 16174686383) (lf 139646433083436) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 131956428636238) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 15235416144) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801122323) (lf 1026920779524898870) (lf 127555160834096) (lf 46732801122323)) (node (lf 69823216672815) (lf 16107044916) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 126458870595686) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 8191345237617185357836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966513807) (lf 117656670355534) (lf 127558113624156) (lf 14966513807)) (node (lf 7047028805) (lf 1008923976489680950) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 16845537300) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 792714901499150356) (lf 3473719) (lf 3473719)))) (node (node (node (lf 565253) (lf 3391859) (lf 108861986488346) (lf 565253)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353681) (lf 981896874993238092) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 990888681689284656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017446539126980612) (lf 1026916381478387758) (lf 107763145932836) (lf 81000834017446539126980612)) (node (lf 11363716796102272647188) (lf 981880382318608430) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930391) (lf 1144034160575987796) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 16846143582) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 688133) (lf 8191345261806441168952) (lf 7896026202252887867526)) (node (lf 12752191664) (lf 8322187316) (lf 12752191664) (lf 12752191664)) (node (lf 827491) (lf 1144040757646032998) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 792711602964267022) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 139646433083397) (lf 2885984291) (lf 2885984291)) (node (lf 6107537483) (lf 13690896460) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 16845553686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342663) (lf 8117360107336654782484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335879) (lf 3539325) (lf 891803990382395424) (lf 335879)) (node (lf 61026184060943) (lf 131950321827952) (lf 61026184060943) (lf 61026184060943)) (node (lf 981902380672499858) (lf 8486484170782192386124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 1022435875017654328) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 112159112134708) (lf 7674674288259443916838) (lf 2214731791)) (node (lf 101717107859607) (lf 1008918478394589230) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 139646433460308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775325369) (lf 7674521151578461880332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877013) (lf 15436144742) (lf 122058542137406) (lf 14563877013)) (node (lf 97926681115941660810297348) (lf 126452159529012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 15234859020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 91268994875406) (lf 3244315) (lf 3244315))) (node (node (lf 125905424130211) (lf 136348502523988) (lf 125905424130211) (lf 125905424130211)) (node (lf 59928820162573) (lf 1015886) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941675) (lf 124807320944672) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 8117459186528457113620) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384583) (lf 100064484048940) (lf 12751192096) (lf 1384583)) (node (lf 131404458745999) (lf 13690830892) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106488855) (lf 15033073742) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 15235268670) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 139646432870405) (lf 8560118009296671146032) (lf 1204243)) (node (lf 66524279119913) (lf 1026943872020545582) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977997) (lf 1035951074228093018) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056411) (lf 8117360102938608271372) (lf 2056411) (lf 2056411))) (node (node (lf 14832328853) (lf 112155823800325) (lf 118760544075846) (lf 14832328853)) (node (lf 98531217821732469624815622) (lf 139650191573046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 16845488142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 8117459183229922230286) (lf 3375405) (lf 3375405))) (node (node (lf 127005875364007) (lf 117656670666838) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 14362312790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1022425978070679588) (lf 7315693645) (lf 7315693645)) (node (lf 3211615) (lf 990874387567869974) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 8117315072439892623382) (lf 90119)) (node (lf 8486322024707295297670) (lf 1144031962157006934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523106831) (lf 131956025983066) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177957) (lf 1022439172210409508) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646725) (lf 9060384812) (lf 13153894432) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1835052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 1080981565829988430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1022435875957178438) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 918834384642424837) (lf 7969876242132420296752) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 9371981913024715604014) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 9371972930014716657754) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 101164465455116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832279693) (lf 1026932874152804428) (lf 122059079008326) (lf 14832279693)) (node (lf 1035937878814244998) (lf 918834387863830582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642343) (lf 1022413882368851988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 8191345238716696985614) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597575) (lf 3457387) (lf 792718200034033690) (lf 1597575)) (node (lf 11879653541) (lf 126458870685798) (lf 11879653541) (lf 11879653541)) (node (lf 12396576851988690042896) (lf 136354877866086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114734831) (lf 15235072038) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 819750798753185838) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 3691421747) (lf 1144031961552699436) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1144039658134208590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 1022439175700070488) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 100064484622390) (lf 8117450199120411656248) (lf 10268876947)) (node (lf 1564847) (lf 112155823800372) (lf 1564847) (lf 1564847)) (node (lf 1144037465621479638) (lf 1035953266943115364) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3383707) (lf 6789068429939049660430) (lf 3383707) (lf 3383707))) (node (node (lf 122058542629014) (lf 15033491534) (lf 122058542629014) (lf 122058542629014)) (node (lf 14027399367) (lf 8486484158687564480566) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 1130500273559961622) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211583) (lf 972858889278324756) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1105927) (lf 3408249) (lf 127553684439066) (lf 1105927)) (node (lf 11068262641749675245580) (lf 1144039658604183652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1080987069898621072) (lf 123158993207372) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 11811971120) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918813498284261508) (lf 1080959577006932014) (lf 8191291207615796346916) (lf 918813498284261508)) (node (lf 31339772698647) (lf 11677581358) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 139653010145364) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781943) (lf 7674485122781442850828) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893719) (lf 14362402902) (lf 127555697705016) (lf 5972893719)) (node (lf 14161584323) (lf 123159932780596) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022407284762116108) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 9529720846) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 15033475156) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 131955086458956) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 1022425977399590938) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 7969822183543728963604) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598021) (lf 3473791) (lf 936845484885409824) (lf 598021)) (node (lf 105015240155307) (lf 139646903238780) (lf 105015240155307) (lf 105015240155307)) (node (lf 51133264076821) (lf 123158993535052) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 12348842040) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 117656670355508) (lf 104464745218086) (lf 5435957261)) (node (lf 135801968320663) (lf 1035923578652573742) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 981902374833176662) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 882782497342226444) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1270064574753816586) (lf 16644104312) (lf 108864805060676) (lf 1270064574753816586)) (node (lf 918844288368394372) (lf 139646433460276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1022407284896333838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 7305739393590442262542) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 981902375437156438) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 15301640276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 124809334456352) (lf 1859787) (lf 1859787)) (node (lf 3490135) (lf 114359142055956) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 8117396137233185439766) (lf 286731)) (node (lf 3825541159) (lf 1026940570868416602) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 15302656100) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 1022413883576811558) (lf 1957999) (lf 1957999))) (node (node (lf 1384601) (lf 125353251864620) (lf 13959299104) (lf 1384601)) (node (lf 62125695688745) (lf 1015852) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110882003) (lf 123159932780622) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131061) (lf 15235334214) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 100064618463286) (lf 108863462883376) (lf 12013707411)) (node (lf 16711622839) (lf 1144014369366392884) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 9372063002007264231514) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529086) (lf 8191237151226128269324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111055) (lf 1117004866834595916) (lf 120960238452816) (lf 10403111055)) (node (lf 1646665) (lf 123157516763190) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 936830092997951508) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 675621310113693716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3375473) (lf 90170288537626) (lf 1335443)) (node (lf 15637815465) (lf 15033491580) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226405969936) (lf 16107143280) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 1022424879364341808) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 918829990555516974) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 31339638579221) (lf 15033401388) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 1080981565829988436) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 16846094424) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 1144014369366392839) (lf 8191246182614638837816) (lf 10256777027746147745798)) (node (lf 140200551833775) (lf 117653516173364) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890961617) (lf 1117018060235931748) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 81373390077966) (lf 3260681) (lf 3260681))) (node (node (lf 158331889188880) (lf 126452897726542) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564270277) (lf 8486529194683838267446) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 1022431474689376278) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 7231862348601457147924) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3219847) (lf 891802890870751264) (lf 581639)) (node (lf 11068532859376786243596) (lf 1117019160351539302) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 112158508220492) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 1022421581366280248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723237347941498886) (lf 95666438111278) (lf 120957285662756) (lf 81605370723237347941498886)) (node (lf 34638307581975) (lf 15033810990) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1080990361923141716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 666609712812425228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 14630838362) (lf 108864402407486) (lf 3825475609)) (node (lf 1613893) (lf 139653010145332) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1130507969470382092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 8191093037137563779086) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338083) (lf 125351037140999) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921869) (lf 688206) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 1022438072027676698) (lf 811083) (lf 811083)) (node (lf 3178833) (lf 7969849205141493235732) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335897) (lf 100064618266629) (lf 855785088431357984) (lf 335897)) (node (lf 131403519221927) (lf 95662746484780) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632900) (lf 8855473095452583051340) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 1022425979815510078) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 125351036878855) (lf 118758396592166) (lf 9731956877)) (node (lf 9076626847213796245654) (lf 123156979941422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1144037465016746070) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531562716496056) (lf 7231862344203410636812) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269899) (lf 1106044) (lf 118760409858116) (lf 1269899)) (node (lf 1026932878649892996) (lf 117659958689846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288199) (lf 936826794463068174) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 8560117990604973473806) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 1026938371845161046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1015892) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1859616) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 122055723565076) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 107762206408726) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1117012563281772634) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644899552838074382) (lf 1835132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 1130512369261789222) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 136348368306220) (lf 14764703776) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1080976068271767596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 1144034160575987790) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 1044959922079203408) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 981884783251111990) (lf 8191345257408394657840) (lf 14161207443)) (node (lf 16711622809) (lf 14362001460) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 125359358967908) (lf 15101321435) (lf 15101321435)) (node (lf 1148555360443678910) (lf 8191291194421656813580) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14966546575) (lf 1144026464464650316) (lf 122060286967896) (lf 14966546575)) (node (lf 7047028807) (lf 100063880314934) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 1022439171136667668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506485) (lf 7674539170375017906196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106501) (lf 3482023) (lf 7674674281662374150170) (lf 106501)) (node (lf 3154485291) (lf 1035953267681312868) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556881) (lf 17046683772) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 936845487771353136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 95666572001326) (lf 8117423166527531106340) (lf 1155085)) (node (lf 11363716797751741530148) (lf 139646433460268) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900403601495359512) (lf 1026940568519524436) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 16846127196) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429659287) (lf 638981) (lf 114361557975096) (lf 14429659287)) (node (lf 1564849) (lf 15033073716) (lf 1564849) (lf 1564849)) (node (lf 123709958062288) (lf 9372026979807314968678) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195149) (lf 8117261024846317568014) (lf 3195149) (lf 3195149))) (node (node (lf 158331889188880) (lf 8322138117) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638143177) (lf 9372062982216054931510) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 1130525562327777302) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 7674593213570546450452) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3441021) (lf 11006148640) (lf 1630343)) (node (lf 34637904994343) (lf 1144040758115811430) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1130512370469748792) (lf 958547) (lf 958547))) (node (node (lf 783705509597364358) (lf 100064484048948) (lf 8117360117232259432486) (lf 783705509597364358)) (node (lf 101717107957927) (lf 139649654702126) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 1117024657037197396) (lf 52233044189211) (lf 52233044189211)) (node (lf 113643491687329514818043960) (lf 8117234002149041668108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416393367) (lf 15301910628) (lf 118760007204926) (lf 12416393367)) (node (lf 55531042086981) (lf 1144039658134208564) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1022438071088152588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 7674593210272011567118) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 131950321729620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140421) (lf 15435874382) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 124805710135328) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 8117450179329202356244) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1106053) (lf 139647037456389) (lf 990893079265738784) (lf 1106053)) (node (lf 105015105904783) (lf 139646432870444) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 1130524465500487742) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 136348368306228) (lf 7674674293757002055728) (lf 14026940557)) (node (lf 31339772813353) (lf 8486484154289517969454) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 9372062999808240975958) (lf 68725718605909) (lf 68725718605909)) (node (lf 1040507) (lf 7674593209172499939340) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 17046757502) (lf 127556503011396) (lf 14698111115)) (node (lf 56630687948871) (lf 131953610063926) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 1130525561790906382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 104463134605326) (lf 3227943) (lf 3227943))) (node (node (lf 100617059360931) (lf 1080981567373705302) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793800333) (lf 126458199326806) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1022418281489170468) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 84672461881366) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 118757322850326) (lf 1597573)) (node (lf 11342766245) (lf 1144034160575987717) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434569) (lf 136354743648356) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 1022438072832983078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812062219) (lf 139646432804869) (lf 7305658340891777351716) (lf 1812062219)) (node (lf 16174686377) (lf 117653516222508) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 15033401422) (lf 135804116066455) (lf 135804116066455)) (node (lf 16645005540) (lf 13959651408) (lf 16645005540) (lf 16645005540))) (node (node (lf 10182836929063844724740) (lf 1035927978913873974) (lf 8117423177522647384120) (lf 10182836929063844724740)) (node (lf 174826577117230) (lf 16643981364) (lf 174826577117230) (lf 174826577117230)) (node (lf 140202699612375) (lf 131956428734576) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 120955675049996) (lf 3162371) (lf 3162371))) (node (node (lf 14966841495) (lf 117656804573262) (lf 127558247841886) (lf 14966841495)) (node (lf 5973352521) (lf 8486466144289054965814) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 124804636344342) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227961) (lf 828743699054985236) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155205) (lf 3424627) (lf 114359544709146) (lf 1155205)) (node (lf 95668988559498) (lf 125352647884805) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898653896) (lf 1026932871938031692) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 1022438073504071728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797121270329483268) (lf 1026916381612605486) (lf 7674737337554715590692) (lf 9887797121270329483268)) (node (lf 1499191) (lf 123156979679278) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 125359358771284) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 15571116136) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1089620) (lf 8560280143281303289912) (lf 1253401)) (node (lf 1597507) (lf 139646433132596) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1117024657305698416) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 828740400520101902) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 139646903238734) (lf 3422871587) (lf 3422871587)) (node (lf 6107553867) (lf 117661435084876) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 124804904779802) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375437) (lf 96766955749396) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598023) (lf 3359103) (lf 990883183660941344) (lf 598023)) (node (lf 34637770743823) (lf 1144046255204073477) (lf 34637770743823) (lf 34637770743823)) (node (lf 48933972369477) (lf 9150566957436944203852) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 1022438074040942648) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 8926117940) (lf 8117396146029278461990) (lf 3288473615)) (node (lf 135802102669479) (lf 918829989817319470) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 1008926177660452950) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641238745) (lf 82472767504396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 16107217008) (lf 127556100358206) (lf 14564139161)) (node (lf 97926681115943860034904068) (lf 1144040757645852724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8707908163813707907236) (lf 16845471756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 7674638246268285353998) (lf 3277083) (lf 3277083))) (node (node (lf 92370051022980) (lf 8322187269) (lf 92370051022980) (lf 92370051022980)) (node (lf 51132458639373) (lf 17046683726) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 124807723647008) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 8560181044298291658772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 360453) (lf 891820483057057824) (lf 1646727)) (node (lf 7010555477762724118670) (lf 639020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232641470487) (lf 8322187342) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 16845881406) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 139646903238708) (lf 101166881374256) (lf 1543675923)) (node (lf 66524279119897) (lf 1035951071275302958) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 1080987070501879898) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347548) (lf 96766418878476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269901) (lf 963882479369502796) (lf 8191345269503022563398) (lf 1269901)) (node (lf 98531217821735768226848774) (lf 918834384776822838) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1022401787740766228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391789) (lf 108861181181966) (lf 3391789) (lf 3391789))) (node (node (lf 6715398561535624495238) (lf 117656804884566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854109071898132620) (lf 139652339056726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 936838889090973732) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 999881586956828694) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 91269531746326) (lf 155655)) (node (lf 1384489) (lf 123159933132890) (lf 1384489) (lf 1384489)) (node (lf 61029271347279) (lf 136354072559706) (lf 61029271347279) (lf 61029271347279)) (node (lf 16175177933) (lf 1044959919126413348) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253521) (lf 117656670355500) (lf 1044943972181000224) (lf 1253521)) (node (lf 8781505959233624260750) (lf 15301640236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 1117010363385823310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 1022438074980466758) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422740499) (lf 918834388467810358) (lf 107763951239216) (lf 3422740499)) (node (lf 11511308765289616048152) (lf 9372026949020989390894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 9150621008329054142554) (lf 52232909938767) (lf 52232909938767)) (node (lf 1711436585663037532) (lf 7674701295563557027852) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1810581) (lf 1035940073407561804) (lf 127556637229126) (lf 1810581)) (node (lf 8486466154191170060422) (lf 9371864823832450269238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 1022418280415428628) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 120955809267726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3506539) (lf 828746997589868570) (lf 1204363)) (node (lf 12416524453) (lf 131956428808304) (lf 12416524453) (lf 12416524453)) (node (lf 101553901283135817486237712) (lf 15436054630) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 16845684774) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 11678031918) (lf 8117360116132747804708) (lf 13624254603)) (node (lf 12282388643) (lf 123159932780588) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1144040757645852750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 1044959922616074328) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 100064618840118) (lf 107764488110136) (lf 83572884127876)) (node (lf 17114325167) (lf 981896874993221684) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212121) (lf 9371981942711529554020) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 7674512145478718750734) (lf 3178761) (lf 3178761))) (node (node (lf 122058542629006) (lf 125353251864654) (lf 122058542629006) (lf 122058542629006)) (node (lf 14564270279) (lf 981884782647132214) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 1022418280549646358) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244351) (lf 990873288056242196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 122887) (lf 3424633) (lf 792723697592205344) (lf 122887)) (node (lf 11068532859376786292772) (lf 1144039658738401380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609772716176) (lf 1026932871938080844) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 15235153968) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 1080959577141149742) (lf 114360215797796) (lf 1171471)) (node (lf 34638307680295) (lf 11677630510) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867454570696) (lf 1035953265466703956) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577650871) (lf 8117206980551277395980) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797333) (lf 14630469637) (lf 7969876249829001691198) (lf 2214797333)) (node (lf 13624729795) (lf 126458870415412) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022408384273760268) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7305649321597894688782) (lf 3293461) (lf 3293461))) (node (node (lf 12013854883) (lf 15033073671) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 136353133035596) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 1022431474957811738) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 8117396136133673811988) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204817) (lf 3506559) (lf 990888681219162144) (lf 204817)) (node (lf 97318524510351) (lf 139647037456508) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 8486529206778466173004) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 15235219512) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 119855693643828) (lf 8117459196424061763622) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 95665833754670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 9371927891819419615318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 936825693675978764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 155037179535378) (lf 1015813) (lf 8191291225207982391364) (lf 155037179535378)) (node (lf 8412634141899923931268) (lf 112162400469046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1130494775464869902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293473) (lf 7674674275065304383502) (lf 3293473) (lf 3293473))) (node (node (lf 56628540203047) (lf 981902375571374166) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939107644646129676) (lf 15435874388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 122052435230752) (lf 1859755) (lf 1859755)) (node (lf 3178841) (lf 118757188632596) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 101165136543766) (lf 548875)) (node (lf 7046766631) (lf 1035947769988956250) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 15436873830) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211047) (lf 1022418281623388198) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646745) (lf 126452763508780) (lf 990910671452045344) (lf 1646745)) (node (lf 62125695672361) (lf 17046683692) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 1080983764853276750) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 16845946950) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 100061195714565) (lf 8117504237917893689392) (lf 14161191059)) (node (lf 136901614297257) (lf 13690830900) (lf 136901614297257) (lf 136901614297257)) (node (lf 1576312102422495310) (lf 1144034160576266330) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 14093884496544902398014) (lf 107761535320076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819062935) (lf 112158508154885) (lf 122059750096976) (lf 12819062935)) (node (lf 4899528773) (lf 1080963973643878454) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 1022431474555158548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 6789077440436839301140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3408241) (lf 8117315074638915878938) (lf 1597587)) (node (lf 15637881001) (lf 139653010202750) (lf 15637881001) (lf 15637881001)) (node (lf 123709085556937) (lf 139654083887216) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 1130512369932877872) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 95666437734446) (lf 8117396144929766834212) (lf 11476885643)) (node (lf 31339638464533) (lf 126452159529004) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 117656066375764) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 1044959922884509788) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 1144014369970962486) (lf 108863999754296) (lf 84023517546404981246148614)) (node (lf 17114325175) (lf 15033024564) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 9372063007504822370404) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 7305586271203111387150) (lf 3293449) (lf 3293449))) (node (node (lf 158331889188880) (lf 131950321729614) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012101) (lf 9371972910223507357750) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 1022435872735952918) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227973) (lf 7674584206371291693076) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3375485) (lf 936838887815544864) (lf 1171591)) (node (lf 1433647) (lf 1117019160485757030) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1144026463994544204) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 882806688678707256) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9961593105863934074886) (lf 95666572329006) (lf 122056797306916) (lf 9961593105863934074886)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 1117019159478976596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164312) (lf 6051198665889813790732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 1835141) (lf 114361960628286) (lf 5972959257)) (node (lf 55531042021443) (lf 1035953265466703924) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1022425976460066828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 8560027918612425900046) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 125353386082388) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 14362001486) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 1044959918455324698) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 8117423157731438084116) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 9060384773) (lf 891813885987192864) (lf 598041)) (node (lf 105015240155279) (lf 95663149137964) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400632852) (lf 9150621000632472748108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 936853182742134846) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 126452763508788) (lf 120957419880486) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 9371909855430677545006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1026938371106963542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121530463204868280) (lf 7674584201973245181964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1794203) (lf 17046683653) (lf 8191345268403510935620) (lf 1794203)) (node (lf 1630279) (lf 119858981978166) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022431474152505358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 101164599672846) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553286) (lf 1035945570965700694) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306960662733) (lf 17046683732) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 2056224) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342681) (lf 127553281785876) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 8117459187627968741398) (lf 1138821)) (node (lf 3825606697) (lf 1117012563415990362) (lf 3825606697) (lf 3825606697)) (node (lf 1712209) (lf 17047486590) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 936839988602601510) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 8321859589) (lf 14898937888) (lf 1006739467)) (node (lf 11879702697) (lf 112158508154924) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 125359358771278) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1130531063778312272) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 981884783385329718) (lf 120958090969136) (lf 7748434236364146507923)) (node (lf 1116994424628641944) (lf 14630469684) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 140202833862871) (lf 1144039664711090276) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443547838) (lf 114358605185036) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14966841499) (lf 8926167118) (lf 8560289170271767347292) (lf 14966841499)) (node (lf 5436416069) (lf 1144014369366638646) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 84672327663636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3539313) (lf 8117396139432208695322) (lf 172037)) (node (lf 3020251171) (lf 1080989263955099748) (lf 3020251171) (lf 3020251171)) (node (lf 132505178579089) (lf 112155823816780) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 1130517867491098672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887652990688889487364) (lf 963865986829303854) (lf 8560145024297365651492) (lf 9887652990688889487364)) (node (lf 11363716797751741530132) (lf 11677368366) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601361141784) (lf 1035947767908483156) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712130791) (lf 14898978910) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1089614) (lf 8117540271112959230008) (lf 14429642899)) (node (lf 12819308721) (lf 125351037141044) (lf 12819308721) (lf 12819308721)) (node (lf 123709823844560) (lf 1117019159747559526) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244301) (lf 84671925010446) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 8926494798) (lf 158331889188880) (lf 158331889188880)) (node (lf 1663051) (lf 1144014369366966326) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1044959918186889238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 91269397528596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139271) (lf 3473789) (lf 828753594659684384) (lf 139271)) (node (lf 26941189316623) (lf 1144040758250029158) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1008926176989364300) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 936849884207251512) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 425989) (lf 8560081975002093977638) (lf 1187857)) (node (lf 105015777091751) (lf 918829986730311726) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 136347764326484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496542763149099064) (lf 8191020978444014092300) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563877015) (lf 15301927012) (lf 8191345265104976052286) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 1080990361923141684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705543946405) (lf 1022439170599796748) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162395) (lf 8117315068041846112270) (lf 3162395) (lf 3162395))) (node (node (lf 88255274378863047984037892) (lf 131950455947348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 16107044942) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 124806381305888) (lf 2056429) (lf 2056429)) (node (lf 3375445) (lf 107762072190996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187975) (lf 95666437472300) (lf 999900278654697504) (lf 1187975)) (node (lf 105015105872015) (lf 12214255660) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 1144026463994871884) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 1044959920871243838) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 136347495333895) (lf 8117396151526836600880) (lf 14027202705)) (node (lf 66524279136309) (lf 9150566940944269787182) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 1144031961553010774) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 8117315066942334484492) (lf 1007707) (lf 1007707))) (node (node (lf 10403094669) (lf 112159112151116) (lf 8117504250012521594950) (lf 10403094669)) (node (lf 98530627489893313900199942) (lf 136351656640566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1044959917650018318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 7674728318260832927758) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427555) (lf 1117010364258517078) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 131955757547606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 1022421580024102948) (lf 7584194605) (lf 7584194605)) (node (lf 3473755) (lf 828744798566613014) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 120956346138646) (lf 1138823)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418185) (lf 15301836900) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 1022439172344627238) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885902347) (lf 139646903238700) (lf 8560036937906308562980) (lf 2885902347)) (node (lf 16174686353) (lf 15033073708) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 139653010145358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 16846028880) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 1080963973643681797) (lf 8560145035292481929272) (lf 10182981044251920580612)) (node (lf 12819292335) (lf 1015860) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1144046261780856944) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 122055186694156) (lf 3260675) (lf 3260675))) (node (node (lf 14966841487) (lf 119855693643854) (lf 14966841487) (lf 14966841487)) (node (lf 7047094345) (lf 8855401025763917086774) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 1022407285433204758) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277113) (lf 855765297221861396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3473779) (lf 8117540254620284813338) (lf 1220741)) (node (lf 26941055131661) (lf 125353252061284) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 1035940071326990412) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507191877809) (lf 1022439173015715888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940491) (lf 1035923580733145134) (lf 8117459195324550135844) (lf 9731940491)) (node (lf 31339772796967) (lf 100067235512366) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 126458870415444) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 16846225512) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 1106004) (lf 120958627840056) (lf 1677910037)) (node (lf 4765294659) (lf 123159664312372) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1144050653250683000) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 936826793187606542) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 117656670355540) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 119860458373196) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 1022407285701640218) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 7231952420594004721684) (lf 3440973) (lf 3440973)))) (node (node (node (lf 139269) (lf 3383707) (lf 999890383049900064) (lf 139269)) (node (lf 34637770711055) (lf 1144046255673950320) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 9371927886321861476428) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 1022439173552586808) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 5637570565) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 135802102669463) (lf 963865983540903982) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350227) (lf 8412697199984778100822) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905641238713) (lf 7674539165976971395084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878684850667668) (lf 16107233392) (lf 7674737355146901635140) (lf 972878684850667668)) (node (lf 125907571876035) (lf 1117024657037197364) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 1022398488803180558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 8117360104038119899150) (lf 3178785) (lf 3178785))) (node (node (lf 1026913085091496068) (lf 8926494804) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 14362001492) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056431) (lf 124807857881120) (lf 2056431) (lf 2056431)) (node (lf 3408215) (lf 108861583835156) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187973) (lf 1089580) (lf 936856480001851424) (lf 1187973)) (node (lf 8781505959783715651750) (lf 688172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 139646433132622) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 15235317828) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 139646432870407) (lf 8117423173124600873008) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 1080987067549089838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 123159933059162) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 7674674273965792755724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328845) (lf 963882479503720524) (lf 8560280150977884684358) (lf 14832328845)) (node (lf 127008023060679) (lf 918834385179476022) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 124804502126612) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 8117504219226196017166) (lf 3440941) (lf 3440941))) (node (node (lf 8486285992611741450374) (lf 1144031961552699397) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 15034171482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 1022431475628900388) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 10066591766) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c02785eb00a60a04028866f0cf60bb47348e4b1b7635ec71388a5858a095c452529181fa04b275dc6fb0df2024c2608d018a4a3aec37c8d01193f4a4464f850719d94a46284850b1901340637d86f919bb3404646850d19b933fe67f8c6509e6330a947c1ad23e747cc39a528d898a4a2e21d8092a5132de461a831b15a54a1e4ab85b11176151c0f18a8d163e074c705479990921e62942c697107b212441e86628f1f214c3c747eb90821faa941c75f24ff212c39d5279835e47663f58ebf90821d8a3f1c6af090a1f8c2b34e7d8a0e32aa68bc4f318ed337e3e78c89909a1cd24adc95b0a1232224adcce50a1a324a4abc8bb148e177c325864912ae01040218ebf1c161524740495781ee199c33786e70456255c33b85df0126479c02a857712b632d675f8e270aca3a3a523c66f0bbe199c2d78649141b0ec437249578cde199c372815d0dcd22ee333866f11761b9c3749279183e177c5238a0d0c9a19bc33386e90dce16bc4ab4a218e6a21343a64a0d8b5e16c45068eb50a5a2882506c6fb141a32d2510d2831441283637d84f525062832523ca470cce19bc45d86e70b4216bc374927900f2131426081571b761bec37c852507123aec7478c830902337a523c6f924f2199c33788bb0dce16c42d786e91a2e1be45238a450bbe131493d926f08761932506ca0d1416024a641c5090a16320a4abc957098a3032510ca211446024a4abc95712aa49ba3b3c78b036e1ff43b348bba4fe16842d79279183e17ac2ef833306720c541868e7d0c9a392c94191d9250a389c13f825511754a164ab91c8a5071bec37c84370876325c68b8c61247633e2396c72d023e20ac3a251fd80e647f43f64cb5996a32f427b8433188d4a0639588410fa149fe2ef927d8672192a3b6c8410ed949ee5228a47012549e633785df0cce1694325927786721b9a93ac0f1012549ce0ae8092a4e30a6c19d4c898a163222937c29f053a024a37ed1a70d22170c37e526d88a20d241c152658df613ac27485e124c949ae37c86bd0c521c523f0c8490fc149a60ae822b24cf03dc049479b8f36204e41a8812a353146c8d452658ce61c6a3e2c84f10be1f12907c53d241d498e35486170e1549862f2867d09d9497e1ba8566a4bb0ebc049525b8ebe1d5e4258756a4b31d9492bd1fd00e549563b1879d90821e723d0c7fd0f41132e30884caa4a7184438552518c4e1932412c8250ba1493e3128712a49b189c13f521f8d7e1c4a8a9c46522a521463488b388e431c8442847f3883618e2392c6f7077617fc90f44cb8dee132c39287f28fe349343f047258fe21c2c3928653109e1bf2918c85f0fe11fce37b84db09b2172491846558c4a1c62265c6f310ba21843928721109e1fcc26d84d90b86195437e44c7898e023c26544a78d8e04e417844a1894e19cc250470d8c3e1bd4356831b0e1949364248862a4971bd437e920524931bd435486170e1915ae29e856aa48f17fc383c6910e0d4916111821d0ab5490e2a0854503fd49068d5870aa47f1c9440f85d0a47b146429a47f98ba2213c42f881e8e471c8c3fc523b8bfe13dc8dac50b0dea48ec37e884f0e4a1fc442e91b4a477142c1de861d0dea194c32a870b0886135a91cc8530fe548de1e183bf006548d6385844388861fca919d21310c548c632c870aa45f150c2a28032a45b114428f84eea4571aac286870aa453215c3e0c8350f81489e31b922590a2214c41750ab843608548555223a34620b2910c44d09e6135a90fc8610e421fcc42e8725109e13dc37e865509ad4876308921b8dea1c3290cc6090bdd485e363813905d54816902885ca42b1a0425447858f0a484e4248810a423218c385482190421742907c3750ad51f8e40988350fc548362e887f7106a2092905c44b0909482622886c70a3e04e4254470b8dea1c2a903c7f1240b217c427520383fa18ac10052018212049a8ffc05303fa18ac8ed51fd90561cb28fdc341070947e6020821d037e077a8fbc14701fe04740d891f58e8647ce426876082d31144274416782d2002c0b351f181c206b28f7c10f021a1a0a8d0c6c5234147b601f81590125478e2b783a923c5421e2a085710bdd420e02a91eca0fb41f4843838f210541f61ca839b20f947b61a38382a33f467c1c491eb87460e941fb51e9807a0fcc06251e380a6478a8f3c0530442024a272c4e50bdd47964268786a3c708040188386a3c30e9422251df80aa0ea404951dda13218cc846476b909a1daa8ebc05323ad476e10e8053037e08028ecc0530442475e100801b01254756029821f0405474e0078005000201cc1bb87270f6f212c3db51d18df21ad48e551cf885e024a8e6c51b0a61472e31683270e29472618983150125471e1d98092a38b021c26441758f861744391882682e705cc0ba8032a38704cc0d444438e42218221ec43d0116110a8d7c53b0d2e17f48d751c18272128a8dfc53f0ab146f63a788410e7d46ee1448246a3731bec1e084eca36f04e40d251b58dea18741de870b0cb2135a8d9c3ad0dc946c634986010dfd46be0e9854ea35b1bd43f887f30e4a1c8442788610dfa16fc38551ab8ba22184410c853104146a637c83290e31469e37b844d09ea135a8d2c34107461a6c1b451a390be21728d0c5410c5607ec2be519f868e0e2a2dac6c10e3516ce2d980910b69) (ReplayFast.packedGroup 6 0x487e37c921ea3ff08748ff520380a6480a922c53f2489480601f9200a3f701548fd522b8c3a48aa916c6fb245905a637d8168a3c7088c8f151e981ea47a28e5c6f9239507f602981fc83ff014c0ff420180a60802102c05304090e1e02a8386871701541c5438580aa0e121c1c05507050e2602a83888e2f1be438b47158df21c5238cc6f90e311c4e37c87128e371be438d45b58df216d2101c053040513ae37d84ea89d31bec27444ef8df613ba273c6fb09cd13b637d84ec839315140e440d5809e03522bec5410af904ee028813a818b00f40624127807e049a2adc53f0ab5157e29f855e8af715042bd45798a8215e22bbc5410aed15d62a0857483bb01040ee41e38082078a0efc04103bd078602081e086cf010c1b3436580860d921b5c04306d50da6021836886db010c1b651b18de646c22aec53f0ab9158629f8560a5531bcc95451d78de6475a4abc60512ad498637d9260a487014c92151a58086469238ec71d00294afe075839108554af605685eea577079c2c290f2a573446c88986cd21f94ade1c3854306921a0a95ac683022e4ad222ac45308aa00ca95ac5e725691fa60a5803b0fd14ad62f280b3245d4ace174819d05d94ac630b8568a55f0d1c1c252ad8cd219c4372426584ca098c17452ab809e014c14052a98dee3022953c69b0b4a1b9294cc5fd03a6091a8ebc6f70dea343a8e0c0550941256628c91c086230c444ac4ceb993a143467551b3a32e43242a4916e8ab31a6c8d98558a3771ae4251866b0dd11bbe09a84c10d72128425183a506920e12376c6ed0cca1bba829c9170a6d0d2e1d383ad0695245e26189169f53055c0aa86e89d1f13042524959861e024a42ec6bb0b620c3c373481fa0a63ea41579076900f3e8c79184051f41102e35d831102660baa03ac07512d2010c4ab887f1d1e255403f8083010234042d0808523ae0a6c313857f23a20c9413f82330d1e14ec30086270de623644ac89711202074c3548617054a153494c8937100e217c41a880d103e21743c98a470ad2174415a840b05821c42747c07505360c34710c31f06751e0629e861b0d624aa203ac07511b11bfe35d8e2080eb010c4ab89550bbe01d443f929b0dfe229c74792a68dff01d443f88a712d208d40e98901061a180434986f30dfe215c41a878123760cea953c04103a642e2747c31b12e101d646c804312ae255445392a710fe006c03a8083057a07f40e98db500823a3c4ac52a983ce15a2953c32112014a9649884f912794a8e335848f0dd14a8634785f90a761bcc400878d109e153c15d84690e094a7e34785f9253b1bcc37f4db58a8236d294dc6b51c5d4a6629d88010ef61534123857f0512192a94bc8350f014a1e0e990b0a50300f40218433080147961de91a68e031bcc3804db58b421adc6da51d98b42452e311864a8f9720d43e54ebf8a121c2a3f4c4670fd13aee15586829d5b0ad440388350f253a3e0f390a09cc32014424877e9cab178c3264e418412388a6b3cd6700e538be31287149c4f19b43328e21861a0c841744e15861a382e190833a9b6b188c2bb4da58d7212ec3724d018c4e0a6c3254a2b861a1aec37349578a7e255a408c81110921f224abc69b0b4a156245dd15d2296152485c46f1a36a220a2efc5df007a010c4ab88bb0df217a468086470de210cc1ff84f1145636d46d2889e9b6b17e437d8da5110646d444446f1926225a42bf86f11279369601e80411b4936ae41a88069b4b392c70582431ab934062ef803d0086255c2bf88bb0bd20fec4b4893d12621bc634785f90a761bc41aa84f90a96201442488550e091cee023884b0e76032a62bc7650369291e30b85668e57210439580728ed31f540d787a90ed110ae215928100e519e6402884910a917ae0aa80928bbf22ec4ab85eb0cf2177c3268a470df61be43378667053e49bc8e486e909821314680426984d207fa48ec491092e06a248cc1b523b212d23f3c7e70e97212c3a54917898a024a452c8130fed19e62d0857f0a76013c02a88a50dc6245c48c86789077214c41d866292333a7c74784051af519e633c805100aa19bc252899d1d5a11ec747491780a236ea452c05300a21bec37c867b0cde199c37482ed114a36ec48b82c51cd1245e0298e26914b12ac4978917123a243430b850b123212ec489844f06ea1f8a2f5c8bb250e255c5238c570cde199c45286e90c8e17ac8e4472d8e5a01ca6d1c1af1aeb3afc3a745eb9d5a392c33c866f0bd6177c028804f00a601546dd8d7b1c4e0a0474784a504ae11ec45b47e99ad6047c3f48743909a1d0a62bca471176255c94388a501ea10ec21b8c568e6b1cd48f282949ad70e6425b4c578a8e3ab462b8d5c9acf32243944d618ec606da62bc6fb06da140c7408eb508c60f7462248a58a8e1bec45280f5087610dc1b685031d6a3a046ae83dd2526315a452c6e30c8e16c42f585df1d76131429584bb251a477c028804f00a60a046b388a51b4a36d46b08dab04ae103445848a5809e22946b58da31ae922966b380510cde19ec02982ed0bbe17ac02782811c2a368c73088a51c81368e2408da29c2b0144337867b00a60bb42ef85eb009e0a0471788a51ca9368e37d86f9133a281428589e69acf014c02780511ace368c70a8e21090210344ce5295996613e462b529389ee13d46224ebb9d76)) (q (ReplayFast.packedGroup 6 0xbbe1f483f30bdd0b9e177867505cd270e4cb850b13854ede4098662a72f03b49cb53b58aaa0da29d9c1c303bd4ec629684c8a75f125c980476d8eda1cdc05b53ad81fe047a9d5c74d0e86047a9d4c00b01714e9e3b88746a747025c9d1473d99121cf29b9c11d26e604b29d1c0cb27461cf29d2c10502ca04b43a7875aa747322405c53a1813202dc0b287570e654e7e33f867105d94e7611281dea44f489c382539b8d760ba292ec04324b94e662aa836ca72f02840625395900a1b429c9c5090b912ce634a86970d122ce265cc44f089632e29c8c5bf24354e3e40c8842a71b0414095538b81ba036c8325389813a032a9c3c0e901be3cea882c39d072e4412214c037007600e47d64423884601ac2145385873a3a529c1ce851c361594753538188ca047a3fec7290ffa16629bfc44f089632ea9bec6010d224a7266cd37d16c72d8c34c8cd8a6fb1a2c3468b3ca6f71a0425148538746214a9bcc80510c54dde8df836310a54dd608e93738e861d329b8c21524ad1c063438700a5a71a4496953538bf64d4a9b7c34908b54db61dd83e6a6d72d2468981d315554da6350870ea6cf07ec178536583a61a5c2a65363854a20f29b0c44d0d424c4a9afc6850e094d763488700a6b70bcc17553598d4620f29abc2a703fd4d5607080bc8f3717fc3cd44d9889a13629a9c3550a9d4c4634d9310a6a3173426b534f8d264b4a9a6c5ff18c54d2e35a8716a693028401943278c5a0c9a9a3c6b70af94c1634d9304a68b0a94349933ea68712b42434a958bfe4afa3cdc60115290b3e35881e70f021e6c16753418d5a4c6a99fc53d0d6220f24acc62112b14cf640c884ea6770e7c99cc0e9266f49640d65335812202342685333854a2c6a998c44f089a32b2997c22104054cb62e3870a864f0c9c38d532b8e861c9a994c08709a14c9e225846ca64b0f0427f84eca6471f6c402883d08de0ab436945c98d421a1c2e4532190c24c7e3908704a63b17e43478704a6371134989528d87824a3298cc4fb0a654c4635b9310a62f1a0c98ac34506c946b635e86290e2517268d684d70b86172438292050e154c4e34884f50dfa46b426b88610b921c2a988c59d260715d42bd85d30c56491498181fca61f481494e530d8c5615d2985c1c303b94c263ee8858a60f03c414153058d6e167437286e709560c4c242836f0aea15ec2e99203260706fc2ad530186820e0a97fc4f50bf246d297ed08d25f742242028f44a5f3088c0fe52f788ce3fb297ad23909ad4bce1ab87a900e54bc61d383a90dc94bbe42092ed8d9e4bae4068842a5d34244844847b1ffd15662d5855886c718241b191be9d1f0d5474752e78e422112972c22f0b6d4b8e34485830da14b86394877903d14b7e14182850472080296ec4850fc21fd296dd2bf09b54b6684c90910d9a41e296bc583148f17ec5234e8f89e63a3c41152d590c248e4411485f90be4672969c6010e094b4628085368dfb48e439086fca59f1ad438952cb8d5e21949658862a59b0a6414b8092a597204c3f08829090a15fc964c4ab0dd91c66193862d0e314b1e2a5846d0fba2022962c5ff0e094b0e35f91caa58317fc27b92a3257f481c38252b18f961fda951c44f09ee4a461dd84d6a51b13ec273525f844a078a910c22d0b6d470e226919f877a135a747c46d0fb61fd23c5c7290f160a52523c3550a95256611a882490bf450c366919490a70d041c3484d895a1b3a411c3bb1045212e02692be9093140429846ef80f21bba3f1c53d0fc5211e21c928c8dfb1bcc37e45598a7e1562420c6af24bd20fe02a919e907314f495848358d8e2562419c673254520ae0249290905314f4523426980a609a2413c6b91d1d208e37b922090370c848e1454b8a76152a08ec0370239159e29e856683af00e40eb41d9807207620eac03903a90d6601d835886af00ec1ab435b80760d6a05dc035017502de01a80b6817300d405c40bd806a02f2097c049025d04b6024812c82630124098412b809204aa090c0370241032602380c8819b011c06640cb808e032a067c047019d07ae02581ea83db012c0f641e9809607a2091c03702450d7601d835c83df012c0f7411f806e047a1bcc04d06f10dee026837a86ef01341bb437d809a0df2387c6f50e1d15a629e85688efb214c3be47d990a61f62401c8531005206642f8822901b217c4064015905600523d8c82b0f611dde41587768edf20ac3b747ff9056206a3c4c82b0f111f4e41587d28f73210440c47af90821eba3bac8410ee91d3e420874e8f5721043dc47838f561e0a3f2c7ff0fc91f763ff87dc8f871ffc3e14825906a209240ec8351065201642488468f2321243c847db90921f6a3dac84910091ea63d487b48fdf1ea43f747d58f521f523ddc7a90f751ff63fe881c8f171ff43c547798ffa1de23b8c7fd0ee11eb642687ac8eb321343ac471d90961c723d1c84b0f451dce42587728cc720fc33148239072198a2e8c8290ba11cc641385d08e5f208c2e840738e6201ca394c72f00e51c9e39480728e3f1c9c03940158e3e0052382c6f30e091c0e37987028e231bd438844db8dee136a26bc6f709ad136637b84d889bb1bdc26e454d8a7615322a7c53b0a9d4abe02a92ae8697150c1a5529b8df24a6a717c6f91c5d4a063039280a4db015493646558df21952927c6f9249d) (ReplayFast.packedGroup 6 0x37c2a35c0e101d23542a34c3f506d5519e05080d4a8cb5194721820b1c45519610c820f1c19518e0ae83a709a1518632392e4a8bf03fc3f44ccf8a7e150466a8c49999616046674c47989631242c18c46a8bb04b43f384b296bf16045af545b81c2026494780b69cb314fc2a2884a9a23396468885891a3139662c185851a25394672c8e5107ae352a6eec5491bb951660a0812ca8af01340248da8a8ab19c433e85410a860e1425254519d7a3aac3668e66a89b0ed42dc53ef8a7e151411481dea58f17ec1aa92c6a7a339fc2338eaaa5e337742338de2a56f14fc2a18368a3fb322405b436787d60eac1b351f98b023a967038d97055e398a744c53f0a8201f403d85b6941b03d49e849d981ea10fa4e6c5af0c9123de338866907662832476c6710cd24bc2425c22703bd165e6ec8dd3055e35fa2b9ce891d4a11ec6d94571880a212a2abc53f0a821276047808d0b6d126e07b844486ff1844350921a80af012402b8f3285c347f425941c78ba6176c141405d838e0aaa02dc157092e04ea02cc3a70999015e0258f5b00b20b6c7b78057009a3df49008f2d00ba3e0c0ab8497074e13348d2869b0dba3de48fc805b1f1501769008f2d00963d6c02c82db1ede015c0268f7d05c2119c7bc83a300b90b860258f5b11c60abc7a891f90aa61a6c7c586cd13b101769008f2d00ae01341bf8f7c80b3015c0268f7d05c2125c7c1805d24023cb402c8f7906ff46941a0835b0aa2126c7c54059a4023cb40268f7d05c2125c7c1847500ae012c7ad846711c601642a391f91ea215241578f8b1ede1b7c9f2435b86820da202ec04d1efa0b8424b8f8308ea012c7ad837f07520e8c8ed8f8b1ef23d442a4805908ce480479640598012016402e84b306b60b963d887ec85c3015c0258f5b009a3df48f18f8b05c23e0c24e808f01220e8c09d8f79005a04241008f2d05ca119c2cb89d8893b0b847c1804d1efa012c7ad91e31f16127409d815302aa3cb47b786ed0d9a276423393011ef1127602b804d1efa00bc0168109070e3cb4172849b80ae012c7ad93e51ede1b344ec88f708ce0abc7bc8f510aae0da2172c04d1efa012c7ad85710cca469434d944d1ef23d44233854913990b860268f7d00963d6c8f18f8b00ae055c1d3813b099a04248d286e10d363cb47bc8f6f23f2016e7a882af0a9223b202bc04b1eb601347be8d7b1af2015c0ab8497074e133402d813b005e4fbc2b9838680b7014417282e105b61b9c2b792b680af3d140258f5b009a3df46bd8d7900b6126c24e868305c2071c02b8201040a087c1108a3b864a0cea02bc04d1efa11d47c1804b1eb615bca288f8b00ae165e36693e51edd0d260da87610e86047202bc05700b2017448c405b9f06012c7ad804d1efa015c02c805b0692158c2b7857328a23e2c2cb82bd05b63dbc36689eb860a1e746b045979af235ec9f7804b1eb601347be805700b2017402d93e51ede1b344ec813b011e054c79681b508ce1d8c7bc87b90682165c2a3836886933e0c0258f5b009a3df46bd8d7910a63de4a2a834923b6478c7a8855f1f1615244e689eb095a28ea1a4c2e505c21a0c1a4838aa8ab515c8f1945502aa1bb2a2bc2e505b61ba2a2ac13b23c600b4376945384420802a28c56f0ae61b92900c1532401513e0df81dca89b077c8fc82290aed4be62be92f90ae9512e2b08229237d4ffe34493fea893191431f85ee8357014402781aaa88f0f0427d84eaa88b472404985b10dd94c4e226850b2625510e356921aa7f74fec42154418782139aa1fc02d03bd50f631185a10c9150ee987870aa87350e437684c3098a1946937864f8ca2174c3275439887614ac21c91c90dd950de30384330c91210629e8840a86b1c14a19d20709b950c63829207233d50be382942da5ce1b3aa15c2a50d662062a14c5670d9e0dbc255849ea5df184c29e858525dd2036406884ea84f215c40e86349d7f1aac75f54258e424a72a11c57f0c6950862c486cea5ef45cc97b91948f8b1f14382541f8a2205a2a0ec51125191e1e0718291016e32243c3445f8f22201441e82b708be1b4aa0dc6c30ae950662cd86230c91505e25e8534a82b189490f5413904a198aa08cdab0fed503e2a583e1281b1f0c404540b8a261c4aa04c22903c5501e1d7836ca80b21943e5840ea8070dd43f154018afe0a2431b5395a72a218a401c5890a9a200c36853ff8b12152a401c80310894ff68d1921a906f1e0c41b53fba3461c2a911d2230e152a9e2d880750125045654f8aa709ea2ab2089c113022a4fe636e86d90d054fde12f81e8a7eb036c0d653f3855e07529f8c13b27df04540898682a7db18ac13f53478ba617841fd44018b6e4d1c2de43f9880217641fc476981d21da421253eb823a0bfc3a3c7a10e8d4f0e1c7833f023e4f0c1ab53e98aca07aa9f3c0e91ac14f960aa822105b60c5a9f1c74b02554f862ed85ed07f94f7e93c84b2a7bb18142dc53db8a5a19329ecc7bb0ea91c6e314871aa7af0d5c3d48738a7ab44342068f62a7a703dc22353d187e2111a9e7c0f508894f36095801103d14f2e11686eca79305bc27453c787520e229e2c5d30bc20ff29e1c7a90e914676319919ca78302440448444a77f16041ac53bd8dc616ea39dc09d0e75489e2f99226a7770e5439552158d8e04e490a84a6a7731b1431581fb0aed))) (q (q (ReplayFast.packedGroup 6 0xd92ac2c34306c9560e03987d508494c4634d859d26220e8e2ad855f07460d043048364ab031a9425686d2aaff056c093557d80aa0e0401953ed844207fa9b3c1fb27d944de36293669a4f16146935125a26e3f1c233912499eb113426e4cf180a2013c0d44ca99a1a32a42838cf4994f342c6788507194d55eea258091075e07742ad55798d46183c2c2856925d61b4291bc3f907fa010c91b52ef8d164bbaa25c5612896077297acebf089e142497a8860aaef07ec36293b905d215fc17986d0a80318ac13f94010aed49b62bf8636a1074ee48d083a924da420c27655758512193aab9c5f90d1e1532ab8c5152adf13f4ab6d56b02e613a42758459078e00caab5c457078a139a8e7c54113a648ba21ac435239d55a611a9298aacf12ec2288834aacb4684a6b93b8a83b1144a0e52db877613dc96d55638ba6199438a556182de13baaafc235051646c494c885b8f06216aaaed30f24354a2e21c928aa8db1624a3654a98a7a52a2553c5af154d4c862f99320aaa317ccaa8552b828e54aa172c39905c91f3e07287cea75b0e3c9d651f5828e47d29f5c14927d554e60a89538a64f1a4499354cd820a53328a9c6a122a552de07094b6aab705040d753778c124dda747c6951d1d47de01b91f6a88718a4a2141238292048a126c1490499528e06f94a2a94f037ca53549d828a5272a41c0ef290555660a3811ea74703649d153e9841e4fa29f9c21327e54ef611793bca82f1464a0b46fd89ea1bf2971c6a325c5555e1d684ccaa8f1af4aa3554182ae5502a71c22f29c54ffe2f893feaaab056409348418c322102a0cc60528314e2e06f938aa70f03ac9c3479b8be61e6a41cc6a9107120ae09f882a90531aa44144269843e09a2a42c0ef2909015e023805686b70e8c1ad546781da519aaa9c3ad256d1c6e35e871a8bbf175c2ef51ff837e47fa8fdc3a323f5510e35e92f8a6434c84a215551a61e510aaa7c6b5249d55362d38362aa970f0427f84eaaa93169434d8a2aaa8f148c38d5545876a1342939c22b24e515e63158578aa8708940ee5541893204eaa9fc36529ee0da2a9ec3b10999205e3d68816aa770e941c455398d9a0c12a9bc6c30af554d6048808f03fa00b409d55338d36156a95ec0ef01aa521495e5399875e4e629c0c0ff02964e02a98c03b0f5e1cac0048356800700040018164aa5f47cc8f84123855e048aa96c257290154ae23491f4aa5300941b451c781e20352058c22d238d02be05880af0bdd549e1e494d4aa4b03dc11686470541548e1f694d4aa4303c421f551f8bfe0eec27b83e085cb0b941ab551d8d7e38ba993c4f9264d546e1dc83e0aa33489431c55178cd619cc374483389421ae4419849eaa2b150c2a0867d0ce2127ca89c3a507090a16005812a84fb0a142f1827caa2314f4307923eaa1f16749dc55058d765412a86c5a10dd9542e228851d09cd542633682eaa5df1abc25692eeaa0f181c116864724ba0fdaa82c30d05d5454e343943a9fa3454c7e85503875a0fdaa80c5210e2d31d607e8c74a97b0e5c19f840329791f3ea5784030f9d53fe64494bea9fb18142ad54fb87b253e604b80d9017153de304855a86ef100c1bb54f580760e5c92b4019804200640ad83b101254a3e94780b8a9e70e9c04954a3813a528aa55c03501d20504a5554f18db61b848f754ef809a4cdaa76c7b706f9539601794e4a9d70264a6754e9813203946b394cea9cf4b9c36a54e5892e0e0a172c2e50965538e0ae86e3062d53862b794df87520e12a6ec3af06d1536e1d28382a9b3057437183b50999535e1d48382a9ab0d041d18364a9a70fb421f54d1875a1322a67c0e507ae02e2a5fc099017152d60a394be8f9f1f443e787ab191252d41bbc39106ed53360a094cb9b4604b2a64c22f01251e863d0875298eb04fc9d58c74a98f03641eb84092745531604b80d90195530e2d286050c95495692a8304a9830e9c1c154bf81fa47d2a5ec48106ed52ee11491dea96f32243d694b6a9731b0438b54b787ba0d5ca5ac00f01714eee02693baa96700640108092a963070c15554af8722100c21247478e8e048aa56c3dd017152ae0249336a95320ec407856aa75b013419f92f2814f051c9d640a5814a029c2f754a78812032a9dac3af2769529612f80c8a89f0874a2754a3880a032aa50c0890122031401583648e5b00dc39652958d0e4a72949c34506d533fe9498cfe9a2f345c6874cffa52a33fa949d29319fd527e07f84692785527623d812c87d303d41f480a70189093607f82af0239091612285c50499526e025872929331e8417f5497811a02441b49495805e049aa49c039028a01241d09370a92305040828da30255523e1c4838b011600ac06a51c581164712a46c20903720762a45c22f044e156aa44c0e7266d521e30383fea90b02ac13380d4a3eb06bc8fa811ea6030e8c98051c781ee471aa41c26b03fe00a406a5481813a0322a3fc47b1b6d51f6054922ea8f70144029939ea8f305b4917547781b635baa3acd7f0296378aa36c585198d02f61eb80e50179333e09f8c7581fa04aa5a8c54116a2333c1aa8c7518df16046374b518b12160c636835519992d3e29f8541169e2d4c2c28b509c8351b47208e06a8e7053c0a38d90a8e3038404c80b6a8df14fc2a2939c96bf056c2684b5996be2d62a36c215041e) (ReplayFast.packedGroup 6 0x590660b8c15150a180473c82a716e21a9c3458bd30c3a486c43087212c6e1c12961c60525854c863089320ac7f148432a562789fe4a4a38dc5210e3539e6b1392a90d16551c3538c1517fe113427a963d182e39e49c8563d889a3054353868b24d6303c9ac87f50b9a54745f9963ba3ca2f4ab13d547054a2c62afec6cb2c4d551e1538b708b9b11343458c15182213d42f9870510aa213c41e93592462173460795fd09ad4ffe345858927fd0afe3458c1517fe304427a85f30e0a215440282bf2b0256d45f99547181d0afe3458bff09ea30442f98705109e48c442b88130cc20afcae08c0f0e3614148cf8bd2a2470ee489152d78d164b5ab1cc223040558de2789292a7231bcc41d883d10c221549c856358b0a159ab19c6a124a5580e3088ebeabb715042d98ebcaba3112caed557585e60ceaaa5c7d9101d510620b9574a4a30a6c928535b8642485a991c4ad0fc508ee11d8286a587166c32552118c420ee491f51f786160cea847c3bd2ba1420e14d827c854f0a9c60a503f9aea04c2153c321054d372627f94408f4b187c8a942a78d96580c26382a726b61a2c8418bf30f4a372427f8bc12a163a8642791a324562f4a6e4c16f095a112c35086f30d163a8481f908f1b92542c42a87db264647dc2374dc9ac2a58d436292108f4b4d6c15386a10d96580c263963317e6112c84184ad02de134c37982bd0d16093c96184ff063a2c645e087a52a161d6442a81671b924c8a961d35b054e1b2cb0184c717e6420c2569192a10713c427c8bf302de58d436290832c2a48465e086a12a964c94282868125864842b1acbc12a964c9428286810ce64b0c431922b24c632629c8d3910e0958ce36596032c4f131c5f984ad22a9584634584b105fa1b4a0b8c171078e13ba153c2a7182d580e9ad851f236f05bc8db52c388961f84402934325865602a31c58326c915ae30b856aa6b70a9c9b052c382524d6a153c323054e49acb169626854f1b0436582a7094e148c09c8681242a518c17342a7a5861b0436582a705b60c2c29195472c2e022cb0842a7a586580c291954702720a9cb0b808903fd520e10f9482ac63087c150562f89ea2ffab16c6c1064638ba632cc65193a106c68e562b8d8e114409c851f0945542e27c92c485530a9c154529382de05a21a1c343252613ba90fd50b0bc2487a0b4c51f02d158a635096152ab9589e9778c10a8c7518c2515235a46a208ab12cfeb2326119c8b856238d9611d425684c72271588628591c2ac3f142498d561d8c3e486ab0ac61f2c29586e30885f32ab94ff69fe884eac33110c8cf52e38b064b8c9758838ac2f06a40d280a901a9585630e8ae2a6c32ffc60b93610a162f4a9b0cbff182a4d8460b40bb812e036405d5613875a1342b08c4d12c1f128c250845307095836a3381a2a5df2fcc5e992ef181d147635f851d0e2d582e2918716ac13117c42a521f8a3a487ab03c16f2a9558161d5836cab7b03f409f95bcac070cbc90b56018c5215d2affc3ad06d905d60ba951aabfb141438d55af808601042b04e8f889a3a3a274c077006506ae27e851509d219cc34095e5065606acad782e8abf7112c9a155f98d9e118c2a555f78a7a18641de8824abeb166c9dc53598a7a4d62aedc4ad1006576c23655f3895611b292cc1af00964962af8c0e704324cdaaf7c4f909ea317a217c3fd085e0ffaacdc5e50d05511e0b784fd0a2a511cacd55ed8232062a3c2c6910de6112c3c255eb882e14baaf4c12903ca0bc28f2c50723c950060fb9400abcf15241ac55e5807a00fc0c555e389ea1362af0c4c5097604ea67ac4f519e9512e34d944aabbf0e7c39555dd86aa546aaedc57f069a46faaecc6b70ae9575e0a4846eabab19b433a86eaaba70ee441255d18c422092ae7c4030acd4ffe367845d27fd57362bf93b8ab97014c02a857c8eef07a43bb87509a67183c69955c9869a1572ae3c09103fd57160b0959ea4cb113493255c387760f92ae0c60f0b0a1a8c2b440cb819656fe94181aea51f0264070928eab7b4dd409555bb81fe04721a4c0ff028e0d22adcc037007611caadbc7d10f5e0d62adac5850d461b42ad9c6130c6d1e1629e87849d7700bc0188ebaab63106ca8d463186aa1a5429d83bb09e617d46d587c1104a291c31883e0ab5f07d4ab855ad865644daad5c813108156a606880f8ab4f17f42a5540da81a4db2ad2c16f0a2a13a2ad1c53d0c3220929b6c4f326d9567e28c91b685530aa401948038d16200aac0c68b2b011f0e309959e8f2b1f0c3ca55a186d20fe2426c1fb05d1200e352884c8cb703a4a66454d8bee074c2c488030a9a196c756559f883618d2acec51502de511aacdc51502de06940d392012b334e5c0c547858d5e20f2130c2610f0a15a2acbc1e505e60ba22dac16f0b695646085812688bf1a2c22f53e7875a0d92892c4f32b213efe39593e69a7b3efc69e9124a4cb0ef426e45b58a2613f4932432d8c5a0cb42da53438d4a4d0a217c42f06d14d8e3539362ab2b03cc0625593895a33da891c60310493efe892846508d2448a69ecfbf08c63f123f9c6130fe534ce2c286369a5334f469485831a6534de2c48d369f9b11a47e65591889a5642401c5f1100556461dd84dcab1f174cac6c5e107ed0d0e1a1836aab170eb41b455898c2a18daac3c59d0d6e15daabdd44b2af6)) (q (ReplayFast.packedGroup 6 0x493ab53c6ad0e215a96226835509e611cab51c66b0cca1464254537581fa04fc9ba569f89fa14ca914c5f109f20d54914950aac3f1aacb0f5699889a13d4a185229a45256c2b4ac4f9148e19e4382508f8de614ec27a908f10ae4c72ae7d5cf0c6956aead587f6ab830a8419d4d2d865234b2acbc855100a215c40986a30d0a19b433285692b2e1b42a64d125240e542a426c66d0cca2132a5cc6430bdd51b6973950aa8171894a05462d8c5a1c52a10c6a325da20e29cac6a30be61614a17480d8be657044068704a4d30ec424d4dc98c3a142c3854c03877a300a696c51b0e2d335628d832e999b19acad24c498d424e54b194ae98c2618545744c29999233542c18ccc984f51b46244c258b0a160469645598d3615621f3c5a50c9d090612083e68ab3189435a855898470e9c1c345598c0a1694a6192a70ab2192493486e69833101480d4c0f87665322601c61d25e92fd630892f497cf1aac92941b3984e06cc6074bd5829a4cda5e1c329253506cea108c290a3606cc6128b7386524d2a0d9d4211852146cb4c8c230be65a545fa86a50d0e0ca48d487170ba61784332867317aa06cc5e196871806139c278870317ce21543ed8805183106cea108c290a360cbc5b98bd506521c5c339969517ea3724601850722b606cc5f3432f865e52e2b4cd4212ce230a2a10d69517ea1aac5f394212c3e300aa10cbe72b3a2f0ca85884f23465a629c8c30d0d761ba260cc4ad28424e4460c5699ad2a2fd49158bd4ad2f04cc18582eaad2b303cb058c292d2e30945ea969f1806142c5f38c27089a5a542e45697ad2e306460786b909764a9cb4c56a18d421c2ab4fd3fd181d5a5e5f38c0f184e5a542fc9696ad3b15fc9b2569b854a1a6441d56999846309c2f98c272d2e5a545f35697ac1630a4b4b93fd18055a5e8da8bd4ad2b13e427a8bc3283a300a75fc80326f23afa9e6c74f0eea4f32b49c09701915a460d78d75199d5a3e370848f0d055a368898fbd08ce441aa06d0852122119c7d54121829603fc090475d948e0d54a064015802a1d740b1568b889e141c8cf5689aae619e498e56878a0e4b02b3bc6072ced5a161dd8824a8c717f4a3155db8a7e576aaf3c39b2bcd54e610d9538aa5b0374a9655a589fa5692b20c6ab2c814d4e34a93528ad71aa42b5550b8d22542a523c695148d4d962fe9364a77b0ed49de484b8386212aa4dc03929353ab62fe936503a63ab2b41c6070c955a062c18d2aacff585c07781a8acfb146c38c567b8276009c06a51a78276009c08880d5034d170e22684f5057e1c142e085c3107a1fd48d356018d7a5802b3cc43307fa0fe49e283bf29ba50da0f9c1f32c7559de219864caa0f181c32495070c9916d619485b49b93144c6e456758a6658a4b30c08f2cc159ce1948654ace318948d4566f8a42140ab36c16f26494b4621992d0acd711342258ce6acd3140475856678b361572b32c4631fad598e043843ea653022c9944175877205d2b30c087088138be1948e2eac171afc194960aacbf1afc28b83290e2d597620b8534acb71464298565982de068ab2bc51728294dce07e93728fe717d43f9565587560d92b29c0e1266d2a5e2fa8a96aca3039c3b38294a8bb0514a2e55d38bfe574ab27c5e107fd50863449420ab1b181c21983b5075a5634a1b52d5a5aa1c42b0cd6430a165862b26c051026a4a2ab25c3a10e55592614d8a3aac8f13c429b5637886658da995c32504fd04869958120ac8b1d2ca2c56438c3a142c38856418c3a14343884ae78c3e2b9ab1fc3250349455e28a85329fa33f448ab563d8bb21784325563b8d8618ac2bb56378c0e4942b14c5312a7a14ca573c61d15cd588e219864eabfb14f49db8780a82f1464a0b8535097249baaf5c5012ba310cc29955c9834606941929466aaa348d42858bdaaa8f05b406981a6aa3b05ac09b81a4a837506c602551b8d9e18d425595ea878703041e183fca8374c4c5eb53ff82a604ea9fec4fd25254e4634595d0854f0a9caa3537d900a1a2c29d937c8b8f11342e3537da7fe20f29b0c62b283539e63618e78a607008498153438ebe06c2961c62325850a9e15383292685171e27a93910b82171c9fe8704a6874d849a18c14a6a31844aa85343854e0ccc194832502de305c9a182a706321a2c22893252c5217fc5e0534397e62c6417b9622a67b17cc382530380f2049a96bc08705413a8629d933d26392aae3008aaa9cf346fca6a93028e37218c38846fd88362f4a2e6c5850d4e484c40295c105821b4228ec50d17a50b260ab9544857f2154427883d24624d420d9c44d0dfa1f7c42286a7095a56041618486836306c403381b2854f39e41538c1516e21bcc750851d17fe113415f86552c7a547428282c917e64d0c3ef92392c750afe60a8ea10a3a2ffc1538b710d4e1bcc15f85cc8a3b1474b1f871a9d43305460b92d717e63a849be8a84a80313e4977d2c5240a48aa96bcc1726c20a9c5b88e7906362b3460a963725ad08e611c9400a5af147c22882a716e21a9c4a789510d1605bc6e48171034a13bc5e0813717a617642f685e1078a17fc962861d0066215c4278dab0f82204c40e91a30e164b5c13f828905361fcc60852d78c3a0a9c5b886a703ca07dc0df8c0f25ae15ac2b48c0d080615fcae4951a9cf357f473c851d2c811c6e608871b25dd) (ReplayFast.packedGroup 6 0xccc19c88d324fa2c14583ce252e6239ea582c53f0a822c14583858116055a062ee85e706725cca69ad7231bbd349e693853f0a8230acb408d34a70b4e141d0839f1d214e169c28ea686cf14fc2a18366ae4737542b28deaa8c3518475e54df8a821514a2954619c4a159474652f1a5e235fa716cebd1cfe15247044d399a7237aa553ce2d1c71295e6cc945f1ba1234eb9586e30a7e150446992e50766305c7449703045e155c92e8537030e0624b914a05a8be3702469c8d328c25ca2469d72b0b5e1b8c2a08b610a8a08bc10094df2e6a2a9c5b0854100a224bc52b88d328aa079c5028e1b1b4211ec7094aa7ae560c5460b85dd0baa193421d8aa6ae6b17742a08b610a8a08bc10085e72e670ccc13f54618a7e15041d99460ae630954723572b8a8214fc2d9822f2e555cbe3c1824aae5b0ed4b8c5727845e5bc2b8cc22d2d8537e66ff8d4507ae37e25b0d7192e4e08bc5b0830d2e575bc4b94c5dd0baa0ce43265727ae322d8493ec5dd0baa49f2b92c5dd0baa1932b7ec53f0a864adc1b585012df95c8e2f285d507f63a6c6ad8e7f2e464f469e88d98ae470f5c62757219a86375c1218dd289d315142a1807f09d14b9e97386d0ae3f095c6ea571d844607fa71ece3d1c06090c6aa571b8426085c6f957178a821514b8b571996c219c433f85410a8a0c84174833b2e2f0a7414d81feae2b19c433486e8ae1f085c0738294a73f15042a18497070d47e62ea85dd0c953776338867f0a8215141758269273d34e66ee8dd296c32d8418685410a7e16cc69c4b6196c20af4a3d970f2e2a47e4b8b8e631b2e5c647528e0704264fac07d80ff245e05b46e757198a7e15140f0571796c25c543348a2b1a4d47e629f8541008223f452291f914a95c562a0853f0b6619fcb7c86feae270abc9f54d3996c219a45158d38ae2300e41099336ad8b17942ea96c4ae1f19c433f920106420baaa5dc22929760ed42004d2f8a8a150c697570d855e3802b85c6710cfe0bac9cf831f2e0938b66c284671c595c267048e470486356ab83ce091cce0abc6cc57058446490ab81c53f0a825c0604580890b6d537e2a0854329bd34e6aed8d278a82349a697c17324c1349e69385890b0234e2693c53f0a82349c69756ff8c66391a65dccb118fe141c65d56fd8bca14fc2ea854307560ff41b556fb8b06576a695c6e9076a48825b0c3210a8214fc5b085b3061a19c433f96f905d12d8629f8d2b0a8234d4b7d830d185639645b085831c0e074c559547d822251f2b7dc53f1a56150469a86710cd21b9c61585831d794bb635186890b064bb42b456f98ce214fc2a086690b66088c37496f7876a16dab7ad3292de70ec422256f187665b0ab77c5db0bc6192ab76c5170e2d5bae07096e9828e06b293ac3b124e95b9e2f991b4adcb498c919856aadbb414483382431dd15b6682a8eeb048641aab51c2a71825596688890c704863c5aa1ac03103f20e129cac5192c2d4e4e3358081010a1294b5184d0a2fb53244bb4965889e4e4a49fc5ff0d0e1614a1392c48c5316bc2d8809286632544255896d066224e48be84bb283a259449f894d2dba1a1c27a931312ea18a4b2b81b3272a257a8bed435009e0154b6c8939128a59644a68507249d3e168c58f85080a45f2b2cc3312b3a2542a1ac951066224e4b2c9435128a141cace894ca86b2544b6c8051009e0cc449c81a302c225b4219895f0be612eca0e8965127e2534343844d077a13d4a1a565992a214b4b6c833112da4664ace894d09ea24faa0ac04f00a25962198c96d0662257c499807700fa505449c84410836015402796e39f0210348bc56e18d0e4e52a0ac33112be24ccb6c807700fa24e420d8441231d0cc61988932a49f463c8c284051f110cc602796d9127201441988975247659644a6433180aa24e4029924f0c521954a0a86c103662514481837521d2079c19888a8adbf01e403e84c8adbb1a8435189750c5206cab50c61d2d415b664a896d90a2a2532b6cd6d9127e13d44b656db80f201f426646298c521af4ae556d99272146c28c851512ea2514601894cad5b1684aec54e58c025ab2a5dc04129753bfe1d394e500b53bd677a8f071dfe0b5c11081fcadaf014402a84a8adab0a9417b845eada705bc91656d188ee11ec81054f380aa53ca452c8a5241d387e2a282051c3d5b3e918865d233d5a5e27b92c4a56313f428a92b0aceb0c84b4b52b1ab3a4a4cb3a4415877a5a2c9588414abdb02d4af656cd8a02304ab65c3a5070d483e357920eab371becacd84eead931aa438856c785161fcab62c0c107fd5b0e2a0853f0b71570e2ff84f72b855ac6b58884eabaf542c33c93528afb17cc94e43478afa15dc1a394d6a41f1864907458d834a02a40d4435386a616342a552f9979a5a2c5ef46d78c464be2258c4b12bae1b5ab5fd6bf07ed50a63519428ad83181c21983c109f60fdab5fc18907f55ae6b5c8a46998b0a9c66256bda20e152485452e7a5ce4a52191c32324d55aee27a931cad7319e4a8556b7909e468cb5ac70d16d15ace18d9320ad63468c3865499842655ca3a9d4990ea5127e28c849e8887110c6e456af9d1e324aafcc5f90d42160c931886510c621846d588050e4257e498e45cf8c3a187c56242418b9e0902b56c235104157a6af4848a989713d427b8c4aad570e4421656a98a36)))) (q (q (q (ReplayFast.packedGroup 6 0x363c6be84050806357c0ca8d948dd71bac73f4dc7976a39fc1b3938502164c1c6a98ded029e00dca3f4d6f9aa637b40a782f31cfe0d9c021853f0a864adc1b5807d07ea51ac731872700e632243ea84251d063544a5f8dc7017253e48e98d6f08f651f46d64e63807200d4a6e4d53a55a4e7ca2b4d4ba8d251aa375c53f0a8651a2085ce7f176a14fc2a18e6302161baca348d588e5b03fc39646eb9cfe2ed4731810b0ce219a4375853f0a860dac1fa8d531a961b34b664e638a7e15141038e63043608540ef8df49cc7081c29f85451cc6084c703c1df1c0d042e6f694791cfe2ed41b39385021637b407080351cfe14fc1ad94ef1d15042e73f8bb506ce042c6f680e1006a51e49c2924329de394a085cded01c200d433886690dd651e473f8bb50a7e150cb6596fb1b220dac1ad83c91d0a4eec39b810aadf71b346098e7f0a7e150c280836aad9737b405a86710cd21baca3c8e7f176a0d9c9c292432d961b34b7e8c12ad973a1410d8ded01c200d473f804d27761cdc01a87270e8614fc2a28543256e0dac04883c90172002c08e81df2e194c1e9218e7e9b9700340f44d71845e4972085c0b929f202646b8810b1b9508062ee85e70a82151411081ff0402479c16b80f7260d5a5610d8e5caae715042a28e591c8237ec100847b05b6367aa6ecd451cb2352aa07c53f0a8216242c28a34896701442594bb59cfe14fc2a194dd1cfe503c5da4daf829e05046d7549b88f60b82a3fd3371bd94ab6026804b1c2536c66d88e86976b17742ea8537255a304c3248bb51d7951e60a78e5b829a396aa3bc0e928ed373e65f858319792d6660982a71669196e6e78e951b6e196c5abcea728fe3a2a5a7c541169e2d643bf858916ad5176082945c96b315045ac8b4ea8c7177429f85d50a8216ccb8c864ca84f3a542028e8aa6e704fc9b9473b82d651e2213c73b084d503e1d592b6a74b135424093a4a44314fc2a0864724414e7e16d94dea69314fc2a194dc9b633a8c23d8db088e7112c23953438a7e150c1b5532ba4fe528a921c54123f547e675e96ff1d351cee39d87cc8ae715cc8fc847708f236a28fcce85090236ba752c73d016d39ee20293a29cef0e9c9cf4e438e964d0a711c0e12999376e338867d1a4f014402a84a49a230384a484bb7809e4d225dac53f0a823442259c109245d042e027810a86a715042a196ca85ff12cc15384b48247087c13592428203026407180b6800f1d8c3ce87610ed61d0c0a4803704260abc091811d060e0bfc003801102060404353868b0e5607540ec88190bfa20041a94bb38a56139a5d7c5fb281d2e5e04b80b6970f17942ea818907ee4e5a5b0c52b09912d7611786e32de12c3606c9692960f03a40d74b058096083c3934ac1829a47c253cc20d058a07a2148c0e70ece0a42496c5dd0baa5c5c49697050c9524b649685d51a024944497c2232de124b614d86710cd224ac3738e212e6524ae18694de91a719c433496f90dcd1dfe2c185811855152e0738037266d0a0e582877f0a960c644698b61050607944978d2712590a0e2a58319160a29e45b085dd0bce15042a28543160e0804b998e2b0122020c14180d300660e14560853f0a960c645828a790a8615142a08b61160e080404185dd0bce38ac14180d30066093c0f0877f11a605ac4958d27160924ae2a085450402081c71597331d4a390c0c1892a960f2c142a5831911a62d844978d271c452c165838541160a1dfa583c5410a8a2d84102853f03c237c45908c2103a62a3a560c77f0a96234c2a08b5d1662349c7318e8b05860dd46db8137168529e62ee85e7009e014c143492b9256373cb9a8d58925f17742f3853f0a825ccc13f829b1a5616ca496ce630582388a495cdf51c0e0b04b998df08eff2d845868b61125e2b044958bb714f208d41448541176214fc5d788d30ce219a40e992990efe1ed4ab994630afe24b2497c92b053624ac4698d2b1cf524b63738bb492572d842a583190a8215144958205160e2b02495c8d30a960c645b086710bba179c2ea866904fe5ccc373864b1cf5152e6ed8e770a96234c33886690dd21b9c5b0892b125e17742ea8bb7125a19342d88847175524b65b0853f1bb62ebc34785f90a9619c433488d30dce15fc2f285d50a862ecc4968b9729ba5a54b5f8b86925b2d842a08bb10c1e14fc5d785f90afe105ca13929e8a972d842a08ddb176214fc5d78bb50b06576c5b08ddb176a39dc2ee85d50c5e47e432697332de2081c114932b16c214fc5d786890a822ec42c18929125a234c7238e671c1238946f68eab01ce05345db85f9253e215c6d5854b0732526c0e9878aa6572d842a08ddb17621a8c29f8baf0d12160c25586cf108a1c8494f8bb69cf72d842a08bb10a7e2ebcb7d8bb49bb7376c73bc3351cf534ae338853f0a8219a469586e69c5715042a2821f0401376eb9188d316c215042a28543064a4cac7268e2b1cee08048ed971b012237dc1c280391cda376c0268395029a5222085c03f0a8a150c054810b006539de2ee85e704fe5ccc73b5735848602643c34d2791a619c42ea86690afe34043738d26ae475c8c56a57338a8215141118200ae6356fc064572b81b656fca4057299b4236dc2b28da8a65717742f3932aae4715042a28b61049e08147128b058366079c56a48d391a63af45b094df2d02) (ReplayFast.packedGroup 6 0x26ba52fc61114ab17cca1d4a45a3622362519c509258128be1dd84f725e9287e3848d971be5286e17b82a50569285601e804314173c848ba83d723212806528888f11de27ee0e9968893ef161451949ef8d0e0abc97349e98a764a124e2c5f30e05270e2ff92da937b149c3894887910e47444b84887910e25c24cbc14d1f89221e443967d1389221e443967d1825221eb3e82a68bdb0dd490545bd8bf2180444644fb812e03647529692894f14ec91f877b25310cb62538d4701260cb44e185051a8e024c00e832b09f604e44438041008648241c295ad13de19b42de96d289f70cb42538d470126265c28689be865b129c6a380930a0a0cb44f144a79a8e024c27d84a70bd9267e4cf8a068bdb14141958139065a06940b7816112e217b44a4850b22f926de34a92c692ef237428588e68bdb26dc2858a1a8b7b4ee42ec85ed0ac24d9c14d85bc894f13ec36381390656351c049801d0082010c4bb86092b5e1574336869b2726538425349778a0a351c04984fb12ee221c25586c702720cac00e832d13d2507425d85bd27720e1425492150d02079490b82f313ee27ec5228a5f137a298452a861325d927ee28589a713564b8c4d849f79416287c5098a0f142a1a542c0942093d3141444381390656007426889ef070a27a24f7d3b903f61b8c17349e98d8e04e4195850509521a041869216933f142c4d14977910e181c4bb807509a125de2809280910f1b1c09c84a32c1e1a04ad644fb9a8e024c0218505065a33344f484fb110e365c4bb8a1f2d8228ba4bbc0430a1a267cb6089a289f7351c0498ccd13d2141419684fb110f2654286897689f7351c0498ccd110e27a400e8505065a55941c18d970b6e27bc27d89f70a1a26ac2c089ae93ef297c2c08a5489f700fc02189f7137a295450f8375145e3f748b184fb08d245fa4fbc5050a1a581c4cf49efa4f614344d349e98a0a0cb44be85051b2e581c4f248e58086365c4f296c113d1221e666832b1a8e024c02080430a0a0cb46c08a0112fa27ec30495af0aba1a6c2bf88e513ee360c4f786172b2e46c44434d819a8e024c666801d0a0a3604284850d2aca01040218dc71c9a1a6c70885609c9b010402185bb0aba384630489769b8f010c30289572b5e5a8c335899f251a25da6c0c505065a265430495af0cd6365c50f928d145d33366a380931b8e3844195801d0082010c282832d2aca3334500899b13f627bc30e84f91b0227cc3028957110e56bc2ae89f71c9a23926c0c9fb0bfe13e430e80410086106ca85893f10ae36044fb4ccd803a0e0cab283c90a0a0cb47318a65137a295427c8375145e33342208a5f083613f48bb4ccd8c0a3334ad74e638a1a24da726c57f2b2e4d3a708c505065a365c50f8df393ca14344cf4d979be614246cb4df39402142c4cd4dc79a8e024c4a18505065a351c0498dc70a1a269c1aa88830082010c46e81d32175371e01f803d1402365c50f8a2f1b7f13f40b7818a9b2f141c4de4d83803a5592401d46d1005360634d881d2846157a6acc355235d353e029804f0bda17841434d47809e0144282832b03513506048808f06b2151ca1f81269a0703bcb1840ab81aa00ac01480ab015a421cae38384976f4fcc9d3824c83e747ec0f99300970f037ca7a4b278d6257f2592d3792b011ece034834d27a11ea659384f516491de601e85450a862eda1aec6710cfa0d742524749803237b21aec3a528a9019e1d8815b0991006607080191b02036c6a081231a8e51ac1378d5900d6353c2b2854103650066034834d00322e1ca3b401981b635e40338018864f13dc1ae4067809e00f4050816b245d00666c0812304de151429f939d003201ac19380671c110c9e2a09729036501ae2a085432a25019e0348d970a92028406b80d51b02013c01e922f024619c433e867f0a7e150433484b3033604dcacd832706a60a0c0338d951b0601ac6c540678142035c06a824f00cd01ae64185651a05019e0348549009e00f4050922f01f6048c033806b01ae062406283c91b7e1ecc3d487790e92047c2348e1d1d0e06e49f44dbf80d20d741ac8469067e3a1a6cbcd811d7a09be1d992208033028406b80d51b020284027803d245e19f433f8129022e09bc72180fb1b02048c027806701ae5164095847506a6006416682c51cda3934a4e822b02b249d4738401981f6384470982c3293a383c70d822b00311dde3bb812a9b03039c7234d658432086c10a8d651c5135161c88fbe976b03fc8fa46eb8722495a32dc39524ad0d9e3a1810b8ec206c2034ce7f2aa639fc9a48e7f176a14fc2a1946900d101b629f854528ca4e7472040698dd6042c32d83670dd601b410a810b040e08646b28069273e35126b2ce591be535162a0854503fe093ca6f82bd024635bc6c08d451b3e3594b4991bd199d35be29f854503bd196e72c8e4080db0d9c375810b1b2e396403680691bda3904a6f82bd05b65a446db43678dd6042c73f8bb506ce37b429f8e5906b639040bd94df05b635bc32d8e591c82537c16d8069040e0854ab98d9f299a36fa6b7cea7042a3802375c6eb1d55352ea7f87268dd739fc37583c926851bae73f8bb506ce37b429f85431a962ed473f8367270a042c9838d6f1aa637b40a782f31b8e1bac7318d5b0e4e3224a5f91d31b1605ec6e251d386ce474c0bd8dd0a3a7)) (q (ReplayFast.packedGroup 6 0x16f603a86070086255c4aa8829126115de19685772c5a25c22bbc57711b216f44b18955065a1814ad78971127a1994a0582a68b7b240415289630d1a16f44ef8693054a24f42dec6a725520b44020804312aa229c4a486050b7a15740d9844d0afe57f22bbc5470f321744b16892510f6244438789070aee17f23ccc08301020af418b88d912c60bdc020928710fd1e0e4ca882913c5092e37982350c36092a2fec2d1124a228c48889151216246c3008235211d17461968970894f27dc2c4858314910f4e8d6851707050f462fe84a6865b0cb44b443cf855e3ef2196c87f05a2229c1e7832d0be61844020804305162364522955f10ae255440e860924da15721e7c2d1114e0cb41e7893d254a240434896b2879f24c449e894f254a0f3c18c83d11286587ca23894887a324f4acf816129922524ab38798879f0cb449e950b109e468c34885f324960dfc90e81b312c61aac4a184bb061a1bb42bf859d2d722552125c5ff0a76074c12591af079e4d3c42b929707a220921e7c3cf07ba5cbc2e8424b8bfe200440587b5247e1e0c42a824b07a64d3a1e8c3d10495212635086d28de3188cb56432d927a0cb44ae86f100ea181c49886f10086255c01f870f061a212443c888d2bae0d547eb82af224d2126378804312ae1c3c18689552a1621543ed84f90d2200fc02195d706aa5ae441481d11fae449c2bf93eb0dda040caf9470f923621ec41488d48e131a4428596988de31c2437886a112c516f630285bc8e132184390950b12622184390935d2d4613c494046f192021c3c378861f0e1624dc19085050e120b4403f922b2c2e04e4472897c8de30b4402188ab115e4c4c37888b88e1f0b44387961d24361874457479985a2020403f8085027258ac9ca84d08e1f0c643878949124213f4b51470faa16213c918961f224a5a8cae28942865b2574168832d114d16f602080432ccd0cb6196870d10c21c84a8585bd0e1e01d430388da8e1f0cb42de870d10c21c84a85804311b61bc6b6096a28b7b1c3443087210d5a0af4040808323621bc418b85bd11291bc638688610e42542c8d880750c0e22022dec863100a1a4401f804305ee1b4c25582a709fa34f2196c9490d5a0b4498988af0d5a4c6c348831b0b8e0a944bb42d18f3225a449e8887065a0b44444931311050b4619688870d5a1aa443d888f127a25a438784f5110e0b44a8785bd0de11c3e3cc8888865b1e644b482d1110e180446e832d0d3e1aac35686a90e1e281c48a89e513a2283a387c8870d521ab4355869f12d224f427a934f109e48c4b10890b127a25a427a88872c42268c168830d063e266c47089aa865b2604387895d12d2180446e89810f3224f434882d1110e1844a1d8505065a281c50f84bb10910cb64b488870c2224f4348860128761e644cf888712d224f498984f5089a46c4041808100fe021430886910c0250ec196885513021bd448582a52cd220f246ec79912d224f444388e709ea46d446e498192d224f444389a7137e4d044c049d5854a27a24c0c9bf134e25a449e82d1110e4c6cb0f869f0d52272c4c0890712fa261c4e8c31f061a23824e5c4f50d2217fc95f8822934f269c3cc899f110d269e44389a70c5e14143cc82d100fe021450f8441097614d24d3c799110e269c509850b135d269e041808100fe02141968969127a0b44443804312ae26fc22684f50a16220c48588870d5a25a437a88d9054a4d3c42a89e9134d26fe3cc89488e1f1c3c168492182de5792475c40d2745238625d884d0dd120a61aa84f908b91e664a7803f007a36fa387c60700e91b3e09c82e688bf184431b445da69e19e48d742d1927a0b44443896912c61a1c040807f0106021422f832d199a57e442791a32d4211742bf93b913551176443896912c6020c040807f010a117c19686a1199a213c8d1870f0632215440288571b560b4434395f90a7621fc37a95a70d9e1174231883d054655dc500445f88be24022bbc03d00860f0427f948688bf258c1688969110e1bd4350887f0a7623648d882f7054a5822168c88712d2258c34386a10dea0204021808314c2333442a8805062e0b444e5891b11d60bdc22f86d285a3333442791a310aa20143cc882914c2221c4b489630d0e01040218d470abe1574332866b0ba6181416888d9199a21544028a61110e25a44b186870d4215dc49086d28aef25a4530808301020c5c6668855110e258c34386a10dea010c480845f8f220bdc152845f056e119c72742d18d4224444e888e113aa15dc17b82a52c660794369850505a212ac0948479094626fa6a3cccd10aa20144b489630d0e221c350857f0da2298446c892185ee2402414c96910fe18044b18687261e3334443896314c21a8437a8855105236044aa482990aa201442b881d1026221c4b4896324920c64931861714c221fc30086870d421b4441488391a8e0bcc16084030c6a49c44904d818a7a0104021857f0b0a1574302892113aa5b544794d4790aa201442b8813110e25a44b192490d0e1a8436888390582242a530c887010201fc0418085065a333442791a324c6020c040807f010a0cb44b18887199a213c8d196a114c2351cafa89aa9a8f258c4438083010201fc042832d199a213c8d196a1134d33364b4887f0c024a544b14a618106020403f8085065a221c4b196332d42) (ReplayFast.packedGroup 6 0x268e21980c325a2245c26284c30b6219424cfc035007600dc78581831fa919e622695b88cc31f6c3c895b90cc20aea2a7c5f9253e19e42a7499b862a1bb22a7c03900761a3c2a74201858a56f2080c0e30416359c0804017802e080239dc0170e7512ce00b84b2932b005c93a4991802e34ba314c0170c51261e00b94f28ab3005c2ac4651802e19424c2c0172c99260600b94168553005c154497d802e55ba4bbc0172af910d600b843492e3005cab64969802e473a4b1c0172ae1257600b928a92ab005c9394173802e05ca058c0170161253e00b94449293005ca1c4455802e11524a1c017259924f600b92b4926f005c8294311802e0c4248bc017122d211e00b88469263005c9374925802e48ba490c01723cd246e00b91de8067005c0194093802e024a48ac1452935241e0f389069223082c10b90da92172b4418d8b76920f483c91996409203005c1d8926691fb050c09548f587da5282479c6b92d1d170e37985c28dd701343754881859a2202477c0e12ab51056283841491d31bcca7245c58bf65772120c5c50481239e1538be291cb184475f48e18d225a62457c68f115d1e0eaa987828a27106c28948dd808e2e1a1a3c5e1068d236e14c95a891b3150470f48d58d2a5a923aec5fb0eb92036343880c803b04fc00e4041874e0102135c26b1a05233606d948091931afcb7648c58c222ba245fc15902b61bb245cc6072cf122be3798ea08b8f1a442e342bf8dee0afa2a6c68d0a9922ae37995d28d2f1a5c75641ab82de06aa453c68d26c518c637b8630914700ec9d648a196a201a244fc34129b522662fa95b0912b56fca53411d842e522200ec0fd023900161eb95310e6e02e4002800f00391bae07486ea91270f5c2e8488fad624b12446c46901fa04fc9e148899dd2422c1eb9080894b015402884510d721292443c8232822291a441c1b9176d220612a820b279921fe93c82fe90f7053c0db45a38b46452a43cc017239121de00b8c0e90a31204a664821875a4eba408c0351a95202e06d8bb48f8f0524070800723e11e867828f210d9a3c623ccc397007603a40a687268f07056c1d684d129e25552387c0e101d23c5a360c30f27351af62b38811081d17f6173935705d517ae343869310a1174607094be8b7b0e5c1cf91628b7700dc01a8ecc8a270ee4309840e894f083416283050f4204c2209c25904ae438a208cf5f1eae09547b842478bee08d4145824687bf0e641ab438780724dc2168c145025909a679e905704ae418a129c017012649cc11686e683ff005c07b80b124e61b9a042c1790341020e8388f3d080a41ba040c62b2a1e561ca27931080ff18142d2953280eb0bac13482ec8087005c02885ea8083125c02d802f070d00fe1618cce807b1a4427a92bf19e9007601d83d7072e4bca00dc3df1f15005e00e85d101020b4401f80410bfa094c9358075003601fc00b88cd115622fc2f9803d11921a8c7f789ef21a1006e02080430abe558c2ae401780ea006c04182d10ba2094c93581ff07be005a03ac5d104a649ac03a801b0086020c04285b70b760cb42e9944a87bf457412f90f280ff1744129926b0bfa007403a84a700fe00f45268581147100f612985d100ea00f203fc9870b02261200bc253002e01fc16880d51ee6006c04182d10ba2094c93581ff002e01fc06a8081007e01047ac8f4f1e5609541578f6106723db2129c3290ba100f603f803d008602149a5832d0ba617849a383ff0a52111200ec25300ea26bc4d1807f010a0f2422085d1010600744d583df136216ec2c28a1487bf1744158c6b51a59094e03f808500ea0f2422082d1007a01040418253118a106c150965910ed094e1298603046a0f7c1dc85d1010201d4158841b14b61bcc8d888572b4646b452442b185620a2c2fe42b18c0608d403f807505a2020c1508621077202141e48441010200fc0208e351f72429471882b11042448c41788570c724a7452d43df80fe01d41688083054202141e484410102010c282851307be104412984130b7a440a129c0751126094c44c45138ba2020403a841b14b6289c34985170a2627ccb438a128b7b01fc0428075079211042e883dd221e146cb3744138ba2010412c82430b791046168803f007a006c0208ed31dde3be4157825904ae3bd21efc07f00ea0b4404182a10c420ee404283c90882005c06a8081007e00f402080431eee3b147a48f2708223d7420983df04860ac43e3931f113117f603a895c8b7b0ca4859425d8bea096412e87f3242220b2129c5f501021bcc34982532539104601e80431eee0f747624253883617d431083b900fe021403a83c90882174400b82d101aa020400d808310ae213c3e5881d0c7218d42bf8253082235b41b792112c0209440ff8f5484a7106c2fa82d1007e006c020808304b2094c12b92111c2e39bc6c68dfd03fa0b5c1578e568aef0a2cab443d3a2e21524866432d8d6a1c52191c2af208d0206474808100ea23cc16888a1065a23f400d8083010a1af435a86c103fe23bc47a85bb25762352040c32d1a5a23f200ec2d100360074042832307a6510a03ac32d010201fc0218083010a23642bb895700ea181c2de962d14ca227c3c1927a8b7b15dc46c887f127a020c168801b03fa36d403a86070086255c02085bd119a249451f8a511322074c0f383552135))) (q (q (ReplayFast.packedGroup 6 0x26ee26189ba93ff113c96e968a93f312ec91e4881910210e421d884710f20a7419d49f789ea578c90392d2932b013c4ca47ab867e1eac3d793bf06f107060e081dc85a304141ce945d054e0b424f9c21b006e05249dd49ef8296053c0a88f9c93d303d41d594d293cb053c9ef49e3872e56dc21247398f761ce24f0c3b30881277e07e945893bb023496b49d183a64a647309352937f42d488e82af1f9d26ee262894314751f7e1ba883b0fbe482a155c029055526d683f83dd1dcd26c635686a90d562e72487c90f151d26be077809293573f247d58f971f6e127c7c845558aaa50224d3c99b134e26ac1578fe307b23fa24d5d13b07b244ca4d3d0c507b243224cdced71e060abc779499381de0cea4c7c05100a60b9a155c027055525ee0298223012523e646b957b06ca23e20e1c1c303c1258630a86130c1e2b924a9cb450a122cfa4a0c6950d322d5249dcaff08362b8a49ac83108bd24a604580910541248e60886fd1781247e819903d0c664112487ca69063629da483c03b007200d47764905982e2b3418d8b7091f3070c2b048f1993e337246fd06d20960abc7cf48d7805e00c415548d1866a0682465c1a32c7e0352461c091011a132245fcfd3055e447a459cb67054a2c3a44ecb17054a2dba44ccb7b054a2c8244bd4670341220621d843910f21bb4323833a90fb0bdc35386d290eb3bac84283d7211921ceae58a4e87030e0470a487196722d4c34c8cca868b0ebc1a2836890df2c8418d8ab6902b03fcb8947ff910235823f3c145072611ec17f41b5858606d46ba88fc8fb3053c17242d1828a12d43f382d08f7f0394a5f47bda99e0f5c9eb4795820a05923c7c53f0d361a0a3c6c21b29311dde01b814701ce1c7a006c20b279a1cfc064800b001a1dda3bec15b29a11dee16181308cf3041423c812c8cc31adc2ce869b0dcd18261d295208b33185cb64458d87765a5c27b9432855316341544567a37a5312052c0a501890e06b3a893084770ecc22340d3865604e48d081fb0c5644dc1c082a901a608ea2a7c28b2b1112de37b9684894b00b40ee449f858a5242239c035007200ec01b8fb11d9e0fd47d64061800228a443e88d70d264d3c42a8061127511c61dd92f486c71ad437442b98d2213d433c930926790ace07a844084930eac2204065887614da030c039006e198202fc841246648aa000c96100c226ac4b081b30a9e018451e853d0d5209244fc800109562774225805f0afe26d4031c61706ea14343f1405f93ba112c37a869b1456248c47c89dd054a1a6440c87d7135d00064b081b300c2153c51e82b90dda0c54189869b1456248c12489f90c2e21cc15989b506ea1e4c4658325000221e44a180d1038e09f48ed9532800328f4000805f00ca018c01d8363131e11c429a85370a2a13c450c968b082a1fdc06487c10e7e22643dc859888e300d401d83ab074a157c78491bf03ba00a48f442b385721bb412482b313f10ae612489f90d3600d401c857f05661ba435d8923136a21043c9880f11961df451d8289048a225a159c2f3061a23e449182a5007200dc4da8841101e1e3c15942498d3612ec35c8da5254e1ba447c85ad14b20bcc186831512460a944398039007600dc28c85310a6a26d42788435131e22643df8791056501864b0854f036600ec03082490562290c43a869b093e16b423889ff09761ae428c86e911f614c429a82cb062a26ec2788929086a0a944c982b90f2a2262238c69b093e15fc158847113c20ac44dd8691007600dc420880f24721f648f28473143a13c428a853088e315fc01d8037095627844dd869108962104aa58470893f0ac429e8a2b12521ac46d289ff11f60a944f0844b0d221bcc01d803710321e343eb82b9259211c215cc039006e0bcc47d869305710f8e8f7957e859f0a941674249836614f415886f3006a00e401d8a4310ea29742d286051a02127c44e89bb11a2264c3008235077248443bd87bd049251041f1406180c224d224fc69b0b4a588caa68931098a266a245c5010a650b2e35d830d0dd219b43768e152cea02c429a40618a9e254c0d986170d52258434d84a506ea143491588651026159c2bf8a2b00c2243c34d86170d52219440985670afe28ac43688610e42218c3f087db0d22112cadc920b2a164b2c27884ab134e2412030c1b312c212941ba86170d5248ac43288130ace15fc43187e10f961434b72849f0d36153c01a80370f26122c0308513059625ec437860906c64ddc8df8f131fbe0fb445f91790c6644344a188b285971f8422582cb0f09018602f806100ca018c2cc88c30f721ffc3b187ed096e0b340da832520f5122e4b081b306ea185c354922b10ca204c2b3857f0a9e000402f806500c600d431789570c0a34042cc8853102a3c4c93f946701923df2165c2cb091512de03080650916122422584b68f270c6c48344a59282127e35484bb093e21bc252931310e1127e25d86b9254e1a6c37482f3061a1b942bf849f0b560c541898617012623c43c986910d26237a478c035006e498c28285350a6203d40c38ed88f2717cc4328861103a1c8431a8705082e591a24fc6170d521bcc29e8039006e247c4788693054a0ae43c9878d102620642b3844906de127a4d7c03b006e12ac25d8471089627e22a7c54f12cd26ae1588a62934f0c5418984350a6d) (ReplayFast.packedGroup 6 0x24ee5b9893b0e320cbc04383292c2e055c8d3500fa2ea0f5c7904b51842608348504a6194c22d42801c52d08793d3e7a7901e9fef051c0a08f909fd30e6c1ca91649f93051c0a68fc89fc718bc21e8f489eff10347bf4b7392762dca7f0c3b107f13b961ec83d51dc93f7606d94b49fab1404263493b8a3624ec2634fc59dd642541ec908c9277146c49d4d8180d24cdc6c0838f1d0524ee49d862f238a5bca764c0db01c23b221e9c11507a62a1a63ad1012016436463a8fbc87a70f4c8cd493b9f8a1b8c35a893b0c5e065c8e5833b045a4714150400da0d63d147df8fff001a41827e2c6b51276065c38a8fc51fa705f40c093c49f8b1ad48e585210c5e230c8e282a11e9124ee28d893a9f733bbc7d88fb89f7f41e47ff82c520c13ee61fc8fb786d200bcabf4fb18d3647bcaaa86e69cff39fca9f4fad8c6645a249dc62f238a5bcc49d4fa3981e3bcc48f8f591f3b06b48f985d09277131c35a86f90c5e472c49d946706521c542ee8f9d02ba1b8418693f103413e7619484c70d6a472c8e288c32b813dc67b8911a9277131c35a91cb238a230cb6f893b0c5e0ca438a9347075a21e4ae045c38d22170a51eca3d1dd524f6334867f0cfa24f27c7d71f1ac53e36744892494c3039c5304f77828205348074f73a046402c319901a9ee343642b2910c96a7174cb274ae596a62b927b6c2cd058a44827b0d013200e0b048074f498a063d227aec0f304a5042e644810a9eb33bf479086331e2d3c2e7858fbc927724ec28d84c69eab03fca954f0b9fde18cc7f2493b8a361ad449d862f118647147854f538d264b027a7c1411e3a36347c3493b9276056c31785210a3610f426483b5030e3d2667f8f3fa31a445c319919a9e770ca419d4f2fa22e3ef423491069e575af488d4f0ba3960a82784d25b02c924ee35a862f2396146c46191c50542146c29086b5239624eca338503031524ee28d852106521ad48e581a102ae132428181a10c5e10f467f918d1276104470a95349caf430c72b8fe0894b39fc11484a49df308a49854ef59e6e36347704ecf81de094a209d4670315104620984111d9e43fa779d1dd20d53b160a18ec48147028c0624eefaaa63b4a271c4e30a053bb602490169dcf069c0d280d502ae29da769c5d50bca0fda768c5d50bca0ffa767c25f21a9249633f867d12493b3608493fe9d8b0b140064a638092298a2dec5bd1cc64cda761c3ad2b093b060488ec0810f022c04384cc9d8302342664ebf87220e7c8854ebb82ae2962756c15d062d3a9611689ae8827104c2084cf586520692633c5890b0a319a5dacbb519e93a861d38388917f22fc85b4e7f838652c43c74e6f806e39b60a393369cc70e6c1ca915e9cc3051c0a68fc29caf0abc8984e4d9c9a3e8a191cf9b0646418a727c73729f134de7dc90f5055e429254bc5f30bee2a5a612cc251a6e3492726d071055e413a71ac6930af927ae0a689ea9c63013402580471ea5387e01b803b006a3b426c1c1dd2766360a607cc0f1c3d298e0268a6299eb33d47c681431f39303e0738c0e9c3f303c07580e31dcd385e01b8039006a3b3a6b3cd670426086c8654e1185860b3486e4dfd85865242065c09d0195249608b89249be7150c75d4dc787624f3a62bc0e900920504a7a8c568b7b03a40d787630eca1cac37585bc9b0300ec0748d809adb01246b64b5381ce2d4a572cae516a52ed60a38bb49b7f050481f81ac9b6b084410b904895cb03ac5724d97a3e24a0ca624d8d812e47c4b988761051647f20e1c1c303c2360e2a286829b030e5c99b474784260abc3a34d6d809a012c8014d67a15e085489e4d6180a6087c0494d4b808e3cc26a3d10d08ea4c0269ec1912065265e4f789969a5f03940748eea9a07025ca534b8781d22e1a67ac149028e04fc7fb4cdd81d244424d7c04f135d33368198efd1126441a51ed079210a28f4814908d0292290a63ac2cd18e90c0e16283029997332c8c8839522f1332e1cf8391230d327e7b193a31df9303e60780e101d23be2607cee301ca41925a8cb511e7603647714bb7976e303c07280df1d81303e77380d91e7d2ede07080e901b63b125dac14d02823e3a5cec04f01da024a5c3c0db1f012d4e9c593871eb92d4607080db1d852ce64d8871095d33d8c8358fbd101640ca44dc5f30bee226a56dc5d70bd20ff23a3c1490e8e0c1a49dc62f12762b6a572c0dd1e7d29de013813a94cb055416d813a8fff05043ff4a63808e3cba530c0dd01c63b0252ec027018904be07e812e922b012448a4a5b874245ea32dc04d0cb52966088813a84b30964b984a518ec25baa3d8c7430f311cb634d91be838f340414d81c686af051c053872d0e8a00243d8835692a7254c5a64a4f809200dc38f8a4d8e96132423a882a94930e9c24b8157099d29161ea949e94870e5ca744a3f8baa17941fd4a3d809a012c82d4a39947243dc10890ae9473084c10b90a6945328a451c82190416437a51cca2921a6083c87d4a29841a086c10b90d6944f438410590fc943f0bbc0624a1d829a5c423f4c21b2bbd1ef610f81fc80271a34624400d84ae0032005c7e908ce002c00987bc9433286450e8f1d07aa3c3a50ec3d707b245c250cd1691e2e0f748c64a159ec610148864a13a49e10242018f7c941f3cb42028fde800b0e5c0024a07826a057a500c6192805)) (q (ReplayFast.packedGroup 6 0x1ebcaf340098432125c7f480e7098253bc7f4903b1e2645942e888110e6e012c00480570f5e43a44ca95e7043a43021bbc13f092a338c24b800d030e12fc23a8cdd0312332c7858147006e303c3e783770c663b5c886804d035e4cdc3af858729d90dde8c89187201e0d940d7833d0ebe1edc1bb4633999618ca66ecce3079206243e7cccb1e16051c01b8f59181e1f3c31991111dae3afa3e7d1910f9e461a319c2190c6653bc8bc4a4f8b160d6209fc00d030200340c384c1097e11d466e8fff0c5e3bcc506813f1dc640947cd882b0e9a322478e8edf297d04fe8148eeb01c616ec7758fab213220ac09f82190e9a1d44527865b19120e6c84494bf2a4e421266ec62f19ba3b8478ec0d72de53b8600681870c5e12fc66e8a0d1dc13c363af87610e9632249d4812c99bb3b6c0738cdc9dc311d47868edd299a3b82786cf0d08ea53340a081ad0ebe1d2c4158f969e1b18bc7fa8ff71f3a3b7e1e4843c9db73bcc23a891f299a3dca73fc105299528864158a21297d398e3af87610e96322473185d11fe220ac7ca4e639dbe3b6c6e3c10528b136d61458a8e9b2f2d4c759441f883e4cda5b9c62f2de92d4e4c88cfe800b0394002489581d222524cbc1471b2d24fe0a38996918b1bdcafb40618d96018233cc14f0cf11dee0a0877a8a9f17dc2a7488d873e398a097c13f025d07fe1d881fe89631a2c2584121806e048241bc7b526f91af630c86bc90230384408454d8c1e24fa1e7c58119f10c9e7708243205905a667f8eb2821b42a482b83cf21f90036006815d021a05e40b481830a9a551426883b1075a0c9a2a6c10d001a060c0bc8169097e1b6c37186e126061534199887901e23fb22a6d1f91e7e0f8c56d8cfe864f0fe47a442598c5e413a086c00d02ba0bcc086954509a20e341d883ad1e7e3bcc60981b12d464a4c3b08b3519662a7c6618fad0f5a1534193410d801a0cccb05810d009e11d425f86e310f20c3407680d101e23d6479f8f0b1de65bac3af874b10564a4c0c58af1022a0634145890520110436086825900190436086800d02ba062c41b954509a20eb41fc816f1fc520de0c5810d01f2003425f86e31e7e05bc8408878821b0034086825982fa0ccc7f6410d801a05741d884d10dc21b8c36d818b02de043441b81a9123a04e44468a6122b23c747f59095222e09647c3488d862633fc1e48c9f19fe2d4c802483786660032086c18b0322043441b4259828e0962086c62f087a0f249e0818b032e1244246819102d605bc006815d0762134437086e30db60c345a990051c963ef4805910d021a223241bca611e9d10760cc833a801b00340c18dc7083a36d40b48475118a0cec1929005106d231684a8feb20863cfc5b98fc901fe55140d681570ebe591480f4837ad463c3220ed60b001a39fc6da8fb715ca20dc84a90470ebe49fc02b918d1fd644fc88b8fc91eee00dc10b841d266d20de6da8fb71fda0c944628169098212fc00680b519fe42040618093040e045457291d700ae3ec48028fc9035a444472290fd1f7a001c01b933b106d3ede25f800d0c5e4f3a7d8d00520d53dde82193891f0d3bb602680471ef539fe51d94669cd33f9474c91351d3a431c00396e89b8f00343178dc69b7743dc15790a696e7039c074910e821b37cc73f400d821a36d40b48cff1d6604346da816919fe00347a4905302b6551435c8eb51f610f4e0268eec821b0034829815b07f22b6c1d692b709a21ae47db400d8c5e10f4317904f20a611d46da81690762056c26886b9211655fc087810d005a0cec19292011c2a18bc9e081fd03ba00346ae93f8801b056c268908b0d961b9c333869b16e6298400683d31eee5b626aeca611b7639a472581431ab9422eaa98ed0a10f1a6c2d686e6a103272451684f51411414e6da818a9fdb068424a81a69b6b414c0c9833a9b1b3fb46da91429af71a1c2be4d5d9aba37bc6c68d7aa0a705bc0be9052a0ff11a47d6506591ce304a829d07102f229845da9053212a3c747c38d8d222d414e0bc847520a606a483283252009159e78e8feb1f0e159c80f44a7a27e407c25390ee8acf159c4155071831e0cea7a7d0951e9e445a64fd11927aa327a832d00b1dfa3ef483589df1aea23ba148c1ad05221d7c10b927f1e0a2c347b75063a202402c16190fca0af402c9b98fbc911b2234883400d801a415c82dd0d92016129c87e5057a00a3d3a829c1970675413e07896f2a08f5ba40d6814d1f8d401608a828b15e32bc45634b5384fa4c3496f920323fe2d4c018953e9f8b0e5499b40bb81760a2c5864259812e09627d6d1751f5a441a3cac09d0f293c6e16182c120092bc657884f516013c567e28f4527463baa786d111206641ac7de80ff01d247d275fcebf0ed13b5e8888403221936d615790ce99c7463c8ce911899533b5ca7c8f28990f3c348c58f1b07ae45ba635cdb5208e084c831490b921630ca633cc6718d526d665489b50a16142464349b5992214346714889936a2222786d04f1e1a0f5478a504f87b20f748b3504b8ba6176c13f4ee5a89e4c2c17449b59dca26d241bc5f7048a20dc31b5049828e3f1a822c225289e4c2c37f503fa44618e2811c5f10bee2a1a637d0951dd60f748424c6b98de31aa80bcc3b09ea31027bfcf7f22ed3ede5b98fb18dba0f8a5b9cfb11f6d284e50996e3249d) (ReplayFast.packedGroup 6 0x1a343458b3a838727245118355130505c604289950c9900260b885e52da600245e1828c801305c435c80090a7e19f433b866926d6070c704417182e20d1426084bf0012147c2478c1082e3124c1a284c1097e05c44e4893082e305c42918499145a28c450489a50e121804445449989260d1426084bf1261124e00481710a46347c64d8cfd19823474555870882e305c41a284c1097e123e19a8cf1126112361db84d685530aa417544378d262cd2006c6070b4a18a421b80c300190d16b05834484972eec5898a7f17ca06cc1258ac6887b2efc5418c0110522c5a20fc5f911c10da62fc8a86868b1ae425f841f02e2193c1f386dd068a123c60a434587ce177c32786070c9a1784b5f834506d238546f9441f883e10f460a85df0d7212fc21f8089091a123e5f18bc116322a144148c0c891b01fc34d895726164c5a20fd62705190efe2d295290c510a3660b8c1517fe2f8c5e98a8504bb180438441718012304209fcf171d323a748468fe5226a1f1c863400d801a0ff2096d4f90e7a2c32042c04f1d9d00361df95a0801300240068339010a04b49cb862f04d604fc24a81950a3e140c67f901f212a44fc82190ef0e1e127a09fc085025a002419a951d067218bc13584752afe04fc0d28bb5030205bc67f88e7094d04fe00483352a3a55fc19c93971326013c2478157031a062c281817101aa04fc4a1412d810a00340964259a9f20974a62412d80120cd423a891d1fda05bc0be818102f204b424a8cff1f0e46048c684050acd0216b058085027f12fc832408580120ce419a80851326013c09f8195031a0a34b0b413f8012003419c8335010a04fc24a84930012013c12c9467051b250c260906484b3002419c83c904b2056c0c38ea509a22b6c7dc42598c5e09ac23a8bb5051a34bc4d582592dd21d7c3b0874b191218ca146d08d1cc61c3c0d6413f9326013c0d2849902ae04e44a18ea5135e0354112802b09a2421cac5890511763032042c28d092212541e48009066a0ce40068475010a06845da817d03022edc09f81ad211a4bec78a42c98be6132a146c28d05910dde35f87168593002419a81a8851b003424b812d94262f4a086c5f32a322712006c62f24d200260068009021a06043a484751ba237b4a668db8821b002408691f9001a18bc034803b2aa611d473b8187087a0f247238ebd1bda366474680e71aca3fa40a38376821b00340c0862f001a00242a08557076a5c0c4bd853f0bba52ec9de81870312399c7128e091ba23664b848882801300340c080088177175c2f483fa801300340c48009017655140ae810d076a00345af828d0a3e04b4281428d801202ecaa2815d06760c94994810d001a068c1468503245a0f1c06a428d801202ecaa2815d076a04345af812c821b002416480bb801a06240068181021a0024371841d001a04340c380bb0b760a3424b805100121b8c26083b50c5e400c07c897b0126081c2d69407147a3eaa05dc10d00121b8c20e80ba852344a47ec82af217902ee146810d092e00340c3849500a2002437184c1076a18bc80180f912f6024c71882070b5a08a4a038fc91c2e2984734841f01750a360868497092a0f24246828d212e422477588eb1e890a36246810d092e00340c3849500121b8c26083b514c20f2402884fb07d602ee7e48c9f01760a3c14682908177387c02b81ad266e1d84644875b071e3de405d8f0e89f73f241e484f1142603e437e84fb12f6024c39b822908e63f2402b8a611a8a39a2246c009021a0664246475ba07652fc7894737842e289a37ed033094b4a3c77e448d8dc60cea086c00d030204321f7cd7513bd02ee3af876124fe322405d412d87922ed423a812d20d63bac0718258825b04b4805837b9dfa388c819412d81ce0dec09681ac86f7039c7c88ff51dba0fbca5f412d8ebe1d2c415812d1e1a0414765410d821a002209fc75f0ec21d2c644813f29f23c34799413f9db220ac76e410d8dc600340c38bb5031218bc23a8e15021a10f41bd86fd0e6d04363718bb50dba130435c86cb08ea0f2439b813f14c235740d18259035a12343b084a51912043477a85d1299a3b7209fcbb5076a03c44ca897b045204fc82d80e7135606b43af87610e9632244158ff5297e3b7239bcc0f06f609640d6875f0ec21d2c64486331f223c3476c463390563fd43df8edc86f7303c80d908d299a40f212ccfab1dd640a45108ffe827f3eac83c8fff20aa3efc15795bc801300245b98259001200340c4813f02ae061c52481392c2613440488f0b1de6051c0c0891f01fe3d6404c8c0f0a06134c7d18fad02ca0f5c3ad8317232244d44f9917884b300340c48259001229240068495030e338c1e484750f9e3bca12cc00d031204fe0068181181e3b6a004c4bf001a18bc09f8495092e0024779843d0c5e3bcc50683c907d6096483e8eeb2132425c84490851e8a10343d58e4e84b309647794377809a1c9c03987ad0f760dea004c62f06ee002421e44fb9e264e8c7be40098c5e12fc0068377141a0f2409f8497092a00248278c9e8013061c1f58e1f092e13040048f211fde461c8ba8147009a0e3ca448207051a0a3c4ca84fb1f150fbe6448a5080130fbc1f5872d030e0f240c0800886f70cfc9df837a8013387c24b8009028e3f247cb8d9b1db23f5c7ef88f30ba20cfc42587371f66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x377c73d8d628413295c104817b0a6d08267008a570ce219a43728e5902b23a442a085452402049c3a48daf01f60c34a298e191c6637040db88930ebe0cdc3a581a11d4a23b46cf812b1b4208241668df69b43384ca4e8e1a9b3f367c1048da09c6701a401d8727266e32246f08dbd29d6350a700ca57030a14da6fac5191d99374e3a48daf1cb537066e982091ba9361670482091c4935263658069007606dc99b87630fd635ac70082091c35224e034803b036e4cdc3b08df11912352471988931b81295e738853702fe1b2c0348a571d551fb67cb86cb00d200ec92b93370fda378c6e18d6a940b01a46f88e39140a3612108cf952e3608446fa4daf9b5e3e4272dc6cb00d200ec99b92571bc637943f68f9a9bb3376472d8de29ad301340238d689d2301a41cb83991d213e6e2318d6a9f3319c433b805302464e7c49e4f97a8e651d2005c6cb00d23a8c7498d9300163552738c0691d560e6436580691d563a6c6cc800b1ab5370e034834d25e1362636580691ce23624a2f8dc29bb305440a78dd89f2b5c6c71447b38cd219c437488790f6627027c8cde3028a367270cc04b009236826ffce19041237fa6f8c211041637c26e7cc13054e373a7c7c56513e1288e6098a230b0628927c5ce2d2e122a1a7b0c5dd0baa3d843254f7f80fa01ecb614da79b4e37640a18d9c9b4f05040a68da69ec35c9c3264f158c7a52e2161cf6105863c52513c21b041a084c84f44e58df61392510ca21144d3db68728f6d20253dde0478091062d022e04594349ecb0fc44ec4f4f8c9e4f743264e85871e0e647424f498c9e188c2dc4f43a3d60e1279ac1c12432078a790cc2f16ea0c6c5674f1d826a06825d8c6a717613c6e109821b21a13c668a28fef055e434278ac2cd21c13bd607494f49dd720cc48d86ec969f576cb838b4e9b6b36d456a4ee59f1e375a76fc29d1dbd3b8e25d91ba9dc300248dd4edf80a226144c04edba4a23b6a76ec2431e0139562ed8e549db7193432786232c713b5e1c9839922c915be2b7971c9c23384478d900c9dab3b540a690489dab41d40a48fa6947f28fc81b4bb18d462ec2251c6650cd6128a767c409271128fe7f98f35206228fc8174ecb871e0e4c8b54ec5a89e3afa73bce771efd3afe7a0905d1ff641d451f90669d3b00dc01c8f989cef100c2048f7a9cd303c48f049ef82720c840d442a982721b1c154493f9ffa41a483b905f147e3d0a260c93f13de1302731c205040600a404480d49c9f1b1c72744c1a0e605240a68fa4897f130425f80929c7f04e471f81a49c9f04e49bd92169c7f04e4195960c9233053c48c4db984520772576cc13054e2bb26d9c04d008e3d926b2c15d09910afe35982be99c33594b1045ed8d5e17b236ac6a510824bac36a410d8516043243ec68d10f9323e37a861f046a49023cbc2af1da91c6e38d850b0a12321238dcc8f0a1a3382169c1e70636185c29e82a50d561c6c41d94a90f2e1204169458d82c2163232ec6130b0a573a32bc235077a1bdc32b86590cba46acb214657877a1bdc8cf96190fee195c4ac471b8c3e0c6c152933f0e35366e30089589aeb10cc30383fc9a030dd442b8d0110a935ce314864e8467141c37b861904652d8e3438b62971748ac5c548a597be2f345638b6b114a4be26b2c72310ce5a82694d2eb2b693096355850925a92f966128d2894b306a452c81a6967705549f844158d421aac5fc423386ea14f4227919f082a2f943fb80c70466204c59d82869abb4c042ba438187020c3470a8321098a130c4c789308e035a8490287009aa31a84b0e48a583ce22926a7c69b0dc9347e28a93189a23113c5934d0190261f84af4920e99bb08d45f24cc18a9a06ca64fc6750dd12f961de920d2d150f1e34989c2878b0f1c1e28d4f00651af61ba86bc80bf15fc02f4b7386421b1477243818d760c8418686e90dda263c33685af07012d1e8258d00967f189c14d94c2967707949074b3588964eda21bc691086d2aae343942d0e012a0e2ff943a94a328f41fb42a999e20aa246cce5f1ae638fc6d98a3f11b12926482915a947f03747624a3d8bb217843244a2d8cea1b9a514c66b0ce61b9a4d5d01d212241048aa9139058626aa510c20d042e4362506c069069a28fa504d0751f4e0abc82849f3844e07724e4c5a90b4e024a488c211042e2444a2790ac938b0eac98a4263875e25ea0e2c1c504c608f24d7c5f3269926ae80e8d111e3126965978b3f0f262d1a4c9c1a703460c8476644b588ee0e4c25a47bb8afe0bcc3dd4983aa2e0c54093491d82de1492475cfcd228d22ee2348fe685d719bc33d82ea91170414a4e46c1aa5e4d5235bc0f72a4a0a84aea821f0d810d1e35b834691071aec2fe40a381ea028a425c6910d1e1a4c59b47cf92524f4a3dfc79303650da630083688f771a343d5c6a127f61b423b3c16f09d91d6e33586730dc91cf604796628197036c065473781ea02921dfc5af077d00362d7800c8dfb17642f0864c8daf01a41a68e091c4a5c1c716948c8c675c3c07387668bf31b0c36b45e980d20f741ea8d508b770e541cd91608acf3ccc12b90068a3f0e441cb916089f713ec83380e31dd113ee07380e11df5132e6b3944f1451129e1d8952089330ed41d8864e89270eb47f0448f80d20e6c1c78e8a83e304e40f882e6868b0c84184833a851b) (ReplayFast.packedGroup 6 0xec19640eb98ce31a2039c0731b8206dc3b287d3085a37fa039c069007601cc99b87d5085a378205fc00b0a7e150461440b388c63aaa033c4631229005e3d98068801701a41a6816901d6019c00b86710cd249dc0058009016603ac0ad83b5099102ce00580eb02b6005c338866901664c0c0ff40b38ce219a400b92770a82150c0058009184605c40b480eb02b619c433480170986021405f888902f2179c2f280b309661d24091946f0dc6369c6ee8e2b020105c6034838f072e3a0a080c0690076361499b40eb802e05a400586710cd203ac777826f24ed03ae0b4800b001203acb6f8d9681d719c433480eb020249f437341018016005c05f8169031613143388669098602142a085430012308c091946f00d200ec371826f0a6622245db819106a637747158d851b0103ae00b83391a5502fe26184c50ce219a47ae801f2b29019e0c18ed0802f02fc0058009002e019c07540bf801605a407583b1002e0024b6f84c902ae02fc034834d1da205f4b628924817f002c004801702d25b7c5a980be81d702fc0b48017001601a41a68ed300125b7c5a940bf82d23aca00bc6710cd2005c05f86e7030639640e140bf8016005c0bc85410a860024611806900761b8c9f78211030617a49008da728ae5c2cb9980bf1bae377c6de8d432e4237541c78100817f515c034803b266e0e3c6d48e531b8a127c70940178016130c26281690a82150c0048c2300d20d34338853f0cd202fc07586e71cb2123c6a9801728ca3acc6cc84690ef201a401d80191cd903ae2ee800b017e14ac967828302d217542f2867d09ce475c26184c5001219c42f386690dc64fbc10480eb2cee16c40b8884700a251ec95582d711b2143428489a081d74fbc10885410a86308c034834d0bba17942f3853f0baa151474497032df24ab4220842f2d8a05f47c6803304fe03ec14080eb1afe165c7728469157103ae00c835300d200ec99b81b7071e1d846c5874308d2556205fc1690a66146c1ae86710cd21b9c72c80bf02fa070a05fc169001617742ea864d00d20d34769835d23f20ffc33886690dce03ac26184c50a82150c0048c2303163854495831306665a0443c8b9d017e13a407d84a71bda01a40d8952b0ebe35f46c58d8f2656357a253cf211ce50ffe034853f13ae262c1aa8a3686bb05a429985dd0baa193400580090dc64fbc74496f91322146c2a0854318464ab410880eb23ae082419d819700d200ec0ce8bb51b0237846bf8dbd148a377a104c5391bca39746c98e031daa006400381b682d3061c0b44009897600220b4c00b041214b400481690ce219a437383ff1c5e0d721ffc1690ce219a4373800b041214b400493ef0312060414186f5076214b42f2867d0a720ffc253956111e238146f48e5f1b2a1f1c6ab44a78a5a129c27f852486bb14b429f854111865bda104c2090ce219a40b486e686a7051c0a68d868413002c1a9818104110d4e2ee853f0baa1504a3782290c9a5bda104c169001608242a0854306a60024611812306b90ffe338867709925b7c0ab893c86bb01a46f68e9b1c1236646e88e6704261ec412643538412002c1da86710cd213142938085031201a474d8eb91af2531c6ad420982d2002c1da85dd0baa1934108855704120024264420982d2234c00585410a8612ec61192ad031208220b4c18102d1070e034834d0a7e3e2a0b4c00b02d214b41d880091ac905a600586e31cb215042a181690012308c6a9818903863e64720820980d200ec6f68e9b1b3237446ad81471485070e00586e30bba175432480690a7e15048fc8e091d7a1524691892b28c105a600586e30bba17543248e5902ba01a41a686710bca19f429f85410a8619a425d84c30a4e26f461184ef05063ae438d818923f23e640429461142638b4650400b80165c52091cd6902464ab2090c20d041638a208bcde31afe36f46e188e30241002e00581592b2205a40e1800b24020d741a988931b5e1d24034834d0bca175410483ff24c2045c67f8ea31bca36c443f42098306002a0b4c00b02f2002c08b8069069a17942ea816907f6070c93092011b5e33fc0348de51d2637346aa83d7251d070e0c3800a82d3002c08b8069069a0614769926102d1002e3f682090016045c33886690dca09bc2ea8069069a179429f817d07fe070c4c88cff1d46364c23393ef1c7a2a7a3f6c18104111de669c8d35198d17a600c8dd701c6350a196c019266d082608b85dd12560c341999681065a24146c4400b822e01a41a68e910ef23b4c104817d001617a462287b388c611a46c847798302082619c80eb2e4a3a4436586710cd21b9411785572e0624ac48d8e591aa628143f640eb803237840758dd6822f5c5408b82090ae70564ac842099f2e0824034834d0ce219a4372826f00d6354c449874927de24ac3f68df11b822a9c6a442d780d214fc4bf89c106aa27b208bc6710cd21ba4104811702b219c429f85410cd21b9447b822f25ca4c0c4ae41178ce219a437482090ce214fc2a08669022e062c29486e511ee08bc972843b00d6545402185730f6509fe2ee85e7238e066413f4117841203d472c867d0ce219fc33486e511ee09bc1178043022e01ac3bc8d5311260b5c29481a285af1b2c0d08dd3140a0b5cb9948939d0a01a2104c6710cd20824374488980d20d346f08d431112)) (q (ReplayFast.packedGroup 6 0x3cd2221c005167510c60028736885f00149f843ff800a287a052c00501490f8e00283e28753001447940af800a02ba1aec00525790d4e00294f0865b0014a244113800a044a181c00527f10bbe00282ee85cb00148f742e1800a17ba16bc0050d050b3e5ec8bc71516173c568850b0bfe195a159c6010bfe2a62146c50b19c10a0e285844323850a0617b82ce84ff2dbc3868aca84df181ca1e42398bb6178c3244211ab565a2a104d69d0c9d07fe6d5881310722d6c6929365155d07c661b8b2315ae2df461c8c3f08960b4a0f0c5991672187c57a41df985e46d45eb417182e20dfa0e8d1b51771070e69486a30c1e58d20dad3b9036505c62e681b282d31b0c11c897726c1048e5ee841b1795048635086d0822f34fcac98cda822b19b464f410f98425ae45f74007872e001a080cee31dc103ae0878982817f05040da40b3865607c200cc143003101d607387fe80e71a845d8406d8d0e0a32035c4f70e4a494c32983bb0cb22a5426b40698cda23e2033c14f10fd01960a3854a80430e346a0401f8a0e27fa00cc20d0605005e23187d88017084c40a400787ae0394a678cdf085900160058541000e001402980551efe005c69a8a24802f001400580070a7e1504511800b000a3dfc02a848f00a21d24029804500d200ec6db814100da4cda002c007000a002c034834d0032005c76983b116be001400b8069069a5b1400c8ed30762001c00584d102ae1cec4924019800e002c29f85411b9e007c002800700d200ec29f85d50a823abc6f58ea700320e64231814f197a271c4c88cb3198633fc27b811500420b844518475107e3a2a010c53f0a8a081c0e88e06803f0014003800b00d20d3429f85410a8616cc00b83c91da610c41379727125e0e146ec80eb18260a9c65f8c7b1d1a0cfc451837500320b946f14017800a365c003c00b0ce219f40038017003e14ac035401f80163dfc02a805100d214fc6ed807300ce10cc03282d716ae007c27c83551481007e010801f001614fc4b489db0b06273a033c07300163dfc02a805300a201a433885dd024201b403380bf281e118c9c1887280cf123c3a4806900763a9c6db80671d1501ce6ed800b1efe01540298051000a15047578e1d1d0e36c47c740178016001c7bf85dd0baa192400b406badae5b6a032c05500a2002c7bf8ddb05ae2d5c0298541131a262408084ad2705005e003800500d20d3476980510e92002c7bf805500a6011401d8169002e01cc1ea806d1bc236b40a085bc802f013c02a800500d20d34769800b1efe3a546bb83d5284e25e2003c00700ca005c0b4806b0baa177432580f7076224c4338867f0a8215140ad815728de01d471581c280d700142f285d50a82150c0358f4300d614ac3388005001601a41a6867d02e211a46cc815b2a7a12a4b6284b280d70ec4034806b07ba0acc6ad406b801601ccaed40079bda019400b806b0a560064005892f255a5bc41148207011a2d742f2867d000a139c2ee86710e26475c034803b0a7254f4254920106a64cdc0db838f1bf6394c0038d8a80e7002c2a0853f18ce31a43bf8c6c80cb01cc2ee85d50c9205a40028069069a3b4c00580650166576a039c01700165cb40394101801614fc2a08c468167002c29f854117ca02fc45084f909ea3162032c0051321005e00b80050a6e02cc21c806500d6077c00285370c5e01ac44985dd0baa04043258123067251bc08b410183060014298853700d6224c0058069007619c433f826f2e4e24bc9f785e91bb2084495992ad020237d46f18ddf00ce36720efc893000a002c034803b0a7e15046f28e871d460064026814f266e081c2dc91ed2d2a3aba00bc0050a6e02cc219873b02d2005cacc8ded1af236644058dd0816701a40b480b302e3002c0b84169800a3aca090cddb00163dfc02a80510a7e15044fa8a3714961dfc5ab4005830e0014a378169031204820e1c069007637b475e8e250dae00641a9839b0ed62c120b4c3390009048619a86710bba1c5414186f50a7237b47338e091b321f1c6ad4117a8a23764034803b069a37b47338ebd1c5a006478d87fc81ef03dc1d8895481d7048470682171c1d001608b800501d6062400581c3266a35ba08bc005001603ac1da93352d8503ae2ee85d501d6192c0ff40eb8016177429f85d50a8216cc326806b031217a400585410a7e16cc7cb85dd0baa1934b788229040e24bc31780690076224c9568e472e121e2a002c187000a045c296853f0a8a03ac035889302460a7449681df1f2e05a208bc187000a14b40058069007617742ea8f9701d610e43258f612d8624bc03582070452224c95681890bd21cac3b180050a5a01ac4498f97030206dc08b40eb8a5a07fa002c189141a1774002800b00d214fc2ea854103c25cb43248ebd1d36356c45083d701d507860c485dd000a17549ed800b0a8214fc2d9854503c2070a002c187000907fe0058069069a4f440b8c0bf2bb501ce00585dd0a7e17542a0864d0b6500160c4800b0bba17540b8946f067207fc7cb8e91001601a429f854128c616cc1d4862f125a048c0398de11a86370c6e0800480e701a41a6801900e637e450e8e5083ff19245a74171831214fc2a281e10016177429f85d50a8219342d981c2822f165c08b40bf801614fc2a08c27017d05a6034803b1bda3614196410180d2) (ReplayFast.packedGroup 6 0x2154087844d0de626c4384850919062e244ea8b2c83eb0e040f041f18c3a195a0f0c0812ce204320efc6b52d5104360868c35021a2fb408684fd0a0230245e48bdb16f2142c30e823e821b077c5f781df16f6077c08680810a022f745e581f116c607d40c0968703c22ff20fac501021a077c04081f109fa2b545ee8621179617fc1dd844d16c6475c44c81f50aae06ca0facb210bfe2a3c41488e12d0e30842828bfd0c0a166c73c92c31dbe128a0f8c4fd1816077e27e850103be2f845dd923b1799077e3488081021a140427881df03e206040f081f50a161c244e581f98c0229ea0facbb914662f3a0f8c69103e2242c1468ac50b062ee20f8c44d059e1a84b0c82510b8d077e34884fd0a0213c40fa8bd10c3a077c565818103c22fc42869153180d078614d83252c92146429a81a5130a4f941178b4683bf2efc4478b6e821f043c5e5410d810213f428081f103be2f8408685350872092421e410d89e2140427e808103e2077c0868be10a5210f428c850517c21a440fa807f0b4a50640e586ed05e622743828855109e1e448d182b503c221bc58441f1ac920c9414d8189062a2204ad48d7283bf020427e91d70a0213c40ef81f90d22092c29a843b08722204259824910f20c641b4950d0dda1c242bf81f103fe14fc641424b89e2140427e808103be07e434891d70a521464125825d17725884391885906d21c1212ec691089a4a9ca0c869f03e2586412e890e849714144e541f9810214040fc8535087610e412488792a1a092a0fcc0810a0213c428285290a3207e45dd884b25822f7a0fcd4190841077e8eb82b317de113434881df0a6a10ec21c84b310f22264a86870503f221546538785267e2e8a0efc2b30a0a077a124c95700fe16941b286ed006227ca0ffc6910a7e07fc35686a9175907fe96a8617036507e65f789cb179507d630085ff152105a656c8af314e620a455d408181023354045c5010a36597cb3e85352cc2150a040c4fd0102302404580811859022e04084fd0a0213c40fc86110492022c0ff81f502d209946298c03188109964ad88230e46219cb19960319e507fe19082cb061a152c35d8e150a0a0454374857f0dfe0994333869b109a07941368bed0c1607fc170844d0fee1232045c249064209fc28c89ef106a04e4363959f01521a0422a84a105e2022c06a427f83f2020428084f117920eec30892f517f509260fc808117da14045e48b790c221ab4aa8423f8d5a48d20fcc081186905a66268471195d02060b4808109fa30120fac51903ea20d20b4c08103f205a20fac6810d8e04e4195954703e907e627e84f1064204345f08691267a215c40981f909e213f45f08691267a213c8d1823e82d3020427e8501177e13c427e85f3021a2f8412485190d2209fc192951d2a8e4cf442b881d0c222f4420d92290f8630042bf81690a9212c213fd33d109e468c13f4249821a13c4348933d109e468c27e823f97e206f69158bd0821b13f460540818a0213c4040810d185e2f142ff8321037a587c8da94c902c2567c64241bd847e146416581bc847f17fc9988cad12ca14246159291061a1aec39186e910b24d7a086c081021a08fc2f984f10a020924348870510ae204cb0f8321177a07e628c89ef106a04e4363959f01521a0422a84a105e20dbc0f281f90ad606ca124d6e7186d08fe08684f12dce18440408a2f047e53240b083212b3e2f3a11fc06b0a0a184451796e7059631e40dec321106a567c2f58544821b17cc040850109e20c8408681bd189e1a44382884f24620924aa384e518aa20d409c86c70d0207d622a81f505e106f619085f3057a13f48eb84f107762fbc22686910572272ca64950b0a0a058442b82cb2b3e20744da823f1406322c0de87c32b9a06ca086c501021a2f2a272c5f30d221c1442792312d16310a124c5052386310a086c4f1010204345f7423f9396141c5ee410daa16215c3e089cb0a0a0c84a648161034a14d490084172b86547c1a6940d03621d846449471021a2b520efc9cb0247238462140818a0213c4040879b03bd020627e91d70a0213c42f9854d089a1a442c683250102048c30896e717b24cf42e488570a0a207429a84170c72060414481a714760344272412397962f7420d86130d2217cc6198cc12d0e238499e8bfd0a0a215ca8e9547103a05a42bf87c281030c9436580812dce2ee4348933d109e48c442b881d0f82587c308824f0be60eec03591250a0a058429a81a7034a105c06892012b860f8431c86350492503404c835101c6086448c87871d5208fc41240818d2211342f9870510ae21543e0889917ba2dec5e581230b8a4cfc610808103651636348858d2dce2b14b5b933c8b1b2f2c5ee841b0be62b5430a950b10ae20746da86388b07223c5b445578a7a1ac4a098235151d15362788bef2dce2f32258ccc1180d12be28388e0884322940d9425196220a945b441bda58a215440287db10ae207442785ff0b0a2034b7093592b6a1534a888d33096206f410684af08420944970454b861a1bb2086c615021914fe1dd83550a7d152634d8da48a8b11242c645438652296427491c714ee33d22a0c5fb0c062a1a29fc887175e1414b2e45398a7a186c39844e98152471a272cf770881135e35786bc896721e44a7950d0ddd001600284e4894f001478a448f800a))) (q (q (ReplayFast.packedGroup 6 0x28688b906b0152047c29580a12226441c28c930107da44347de847b0289047e1958536814300ec054906b0282012488b852b2226118c1cc80a11ec6036ca5a81af13ca4cdc7de87610ec611ec10384710fd6443477e8d6b00aa0e9407a817723da40cc87e82f929210286054852b222641ac0948e4b032a03c4819848d28ba3bf423a847b0142519c886819f2a7618ac0c18c7504e60ffa054d06b222e4464298853304f602a4883811f02f23ef208fc14106ce047a054c421015203ee0d883ef1f7902a62518f630152050488b815b02ee265477e8207006a0384477876503e64434240865b1e1a03ec88d41f3a3f6471c1ad859f03e5128e0a0911701b64fd43af876124fe32242518efd012e53e4a6294ad07921034258d10729aa4432251c14127ea1d7c3a580db02ee3ef4a5a882b1e5e1204a91910c865741ac0a09117222214cc583876119120cac81981951ec653ec02e432ba0d6050488b911101d20caca488efd094604140a08b070ebe1d5c04e816289473d8c15e85330252013c076819f2202418c16690d9044224dc756427ba066041483591170a56446426a827b1dfa23bc04c8f0884f714ac0948e4b094609d60d281a328ce09d413d82ee894741ac81991170a56446425180f502820314015809529824e9488644a388ea390c6e343ed8756445c2518efd07da05dc8199301221a0e4c23d945d177a13e427993152b0a13b467244a3891a12460bc9032891b445c0a780e1035e1d8423891070e861d7c3a593811f7a48048058105299a52746a344718732118ca5b40c982fa03221d4c47508f6033e980910c8193444c88b8efd01c205e47de8465296a402c0c8853117c5010e02180e100bb05f477e4043876205ac72584712016063c0c8818d220244647b181b10ebe49fc02e90d9294a097c04b80cf1dfa103407a910d00863bfc10382bd0191017653282db27ca01741d4447182ba11560b5812702823ef41d79119296a06bc797875f0e96277c210c4750902227c88643af876214acb748327949a1d7a0dfc1bf21510bc607480db222226547b1424d9f7a05dc77e423b873a0e441cb9113221a441c248930083b3036c0ebc19b1ec503ee1e4822d01f6441c1ee93971df903ee1e4809103ae03ec2a3836c83af08b411790fd045242a4046808900f60244278876f0ee21d141b689c903ae07647de82af049a0074819818d20150766046949527cd075e116822f21fa053411490a90072088c86c804b040e022488982f1047644441ce80e90e5103ee116822f21fa08a4854822321b206e4103808d0112075c0ec82af272e3ef477e83270486098c1d7804f1d4a35c483590d921fa05e40a690332402049c805802f01f60b141b293e307921ccc2e8432784c602d482a90a101c210848548179030e0c9c86684551ea2013c6b890b1093e48048004455884242a413190a104ae2334096927f07b21d7c8638ac121624c0c43b4421845a4c0c92e43bf8dda217c609420f841a083c8a243038a4e0782137c6470a6d08ae25d86b904de36943358d270dda08ac3278439087621e2115c4bb04de1bb411586b91b4a19ac693854b062a07844ae8536859f336c2cc8cd084df146413785b10b4212ec29a86ef12b909be25d8519059d09863588260801b10cc4fc85df086609bc210857f0b6216bc238848d03be4b4426284ab0b4a181c28080c32b3a0034a5983bf2bd6009422d83f70a0a0c0c1db82a32c6e475c22a84a3096226a448689ad134226644ce86951a2112c61b48621096227c44e98a351422224427a853b19b912c625889e713da244c4e08695089a2c9a258c53d0c4221041ba880f0fc623a42258884894722f446088b1116e22d434a826488e311c4246c4210b4a140445c44718842169421989a3004a140496884bb29b2562c4c7958f066a59da210c433147a140430383f70a6e108403d80250046562c0ee807e88ab27f44678a671372294c3c989268843588c21985010a6e1314261893086570f6494740c9a4fe1dcc6e580c8837f476c0df92032bb104ae08282cd0255098630d81e704c10c6e7ad82c51e650c460f08530823f03f4234811e85e3278429b42e98de6366a167c05123810ae61cc8066856b1ab4a1d427fac5e2f8a136c5f50f85099629e86af166a210212ec613247d05160a280fd105611949d54251897212f4498423f8d0e50ba0fdc29b24a20c7c0fd904a821f08fc0878081098a130c29383211c2a092c0c081a684971aec042826b1c4d09264a18e20847f0ac4278810f0102149c28084fd0492092c25d823f04a22fbc278810f010212ec28084fd0a4e0924125823f04a21a445e58bfd18165a1c5ee42518c2209445dd8bdf145e2f82128c69126420c6c565961f1591092e1258b7a847f131425d8325047e2962125c4bb0c22092c5bf8b93145e2e42125c691267a213c8d1824b17325b9c5c4424bac3e2e2a124c4bb185e2fa43488c05178a28cc5fb423f898626ec068887883ff1a443478cc8821f043c2d0823f0a96043c2d0823f03fe14b421d843906221bb211fc10f0b42078429681ff8986131432841f58cda0ba200fc375003d043e0fa8527098a130c25d852d126219442bf83e72a9e13c428084fd10960da4382884f24620e0408792f917c1043e1b4843d021e272c4708bb8821f212c21e83690e0a) (ReplayFast.packedGroup 6 0x1d7c3b2927f0fa604ac88380432222528ca578f6303364462095c04d00760e3c99b4109a0d6036c20e8f62803b00741e4910d002e392c805814320d60104819810922324a3c4288efd01d209d48884109802e0bcc1e4906b008240cc0848f63033e0cea084d00b01b65334805800f017b11d423d88c322250106835900b002e0bcc103808d0122003c0648041223206540cb8f6320c6036c4f58dbf0d9611d42674041a0d6032400b8143090201047b181932202390c3bd4041811a024400780db27ea0c9c786824c803b41ac00e8efd006a0f24886804d002e081c0a680e1008244441f59107071e2044819817b1cda3ef2020c0e1006a44340268391102240ccac1910d142a100c05e401d87924434026801705e6081c1f883f52222441c1cb803b20d60534074801d00821c7c8548a1508061dcc114821d28ce446486c8f71049e067c0cd906303dd0076886833f00760e5c0268017040e02340448091029a03a43cc871f0f5a1dccaf3911b12f643640dc8041142a519c127801c808301341cb803b040e560a00ec017040e29e40f4900b058206648804017a1fa41ac00e8017222203a41178041044e42a401c80890122023449090d90096081c99b8141028e402c7de80b98212555200bd0fd045e0074020906b044e42a401c80890122023449090d90096081c0078043220e3cac4ec93cf1eca0f241f9862f2d06445c2d1862728ce3d8c06d80b92a2620fc19e847506b2005c3d691130e4e125c0a0900a8173446c8868f71067e165440b835880b705dc8194043801e27a2020d11b001e0e7c1cd911113d2441a00ed0fd20d63bf40708227215200e40448091011a248486c804b045e446c10380b9222600741cd8395220e44341a0800f045e089c046809109a21b84a9f401d840e43f411780890122023449090d90096089c854803920d63bf4070801d266e41ac0078e4b00de05040a781472016444c7de819d031e0b640cc81090f0644648198ecd00b63d8c8838475221a3dc4021840d0e720df200ed06b1dfa038411390a900720224048808d12424364025822f2236081c020900b0172444c0a2801d025505161cd8395220e04de410910c8257038492c90d88173053c1d093368083081c0448091011a24841178227215243640dc803920d63bf488080411ec6038488d8141059a02e488994930ea204c409580fb88f240cc05ec195223102e60a091011dfa0384117911b01120244046892121b2089c103800f01723ef419381ac817342a401c804b001e392c3c191070736495c3a8812b0921010e77e809901c252b40c391168083038486c804b2236025c12f94a50e7e1dd49fb81eb057a0b342b18f7120160104889814f2c95004635c86e9234a20ca007c01120d6003c805801d828e48047de4011803a003c80580b9222641ac0089033032214cc0c7804306750046835801d0172444c05e852b223200440658f63222e13540a284750a1e1fec3ac81668023007488b80b9222602f4295911909aa0ec40b0800f2016055c0288e491c8a00440cc80f1220203ec0a284bb283e04dc09c837706760bcc43b89212aaa3dc4a9b90d91f7a2e946838073196e0b1c34586d308c24e3a0a2c00f201602e488980bd01f6066407883b102ae01440a2813b004e471c19d887712423dc42bc81b2828b003c80580b9222602f40ab8345132903ee0ab8995068a3bfa008c01d222e02e488980bd0a56446426a816120d6003c8058f63034e02749fa840d0ebe44343ab8773092e3a8477f81650ac60af417182d90022436451081ec817b007483580b92226445c007900b222214cc0748b07092a1d7c3b0876524fe1eb43e980bd033a066c8808f63142a5204a609301049e097c018833d220e43641ea88dd072e0d642b7842d0b16446a05ec01d20d64444583875f24fe03a4299800f20164e240eb40b9a0d60074007900b095614c40ec81af0ec61e7405c8fbd1bea0af429b8153032206740cd903322023d8c246972b1dfa097c07a90d905b643f4a9c911b076625ea05cc4ab003a445c007900b08ca41ac29881d923ea03fc69e401da0d6003c805801d031a40cc0c38fbd028e03fc0c48efd01c202640d780a98ebe02863ab8162803b003c80592011ec6060481980db0a023ef45748147035e1d7c93f9389003a44442048a1522325354293968c803b003c80580510a5214b488c81e12d1a103409c80ce801f028400791110a5a444c294911908f241ac07d817b030a0dea007c00f0142061477e800f20d603a40a080a1035e1d7c3b0874b191202a4a6780b9220e0f24a6a910d017a4464428801c817b02840bd85272066222c88940a98142026400ec17b2065003e83580e9014213c40a08e491c8a3ef407e80a91dfa06bc8fa875f0ec21d9493f874b19121d0c3d687d328b2333c00e844b057a1acc152969b0d322064331882f0fae05147b1804f03c212ac236839707ae315ca6780bd0ed210b400785f7149e56ca0a2d4f9161a531404b83cd07b6256405b40a99f7a03f483580e9014213c47248e4503e6444c2939119028a556c1a4875f299a2144a4891f524fe11f4241910d054a1a641d388190fae11b462b820705ea43f40ae8b9d015105160a280a083e741ac050811f028b05fc819411f89563ef407e80e9299a47d423a847b019e5a32054cecf1ec5)) (q (ReplayFast.packedGroup 6 0x3c30483f129b60f2488b833d08c60f7a01fc01d01223d8c00191130042402c23c9119032a40cc8358183023d007683580212016050401f874b0ebe029c0488f63003a00fc3aa87ef0006444c010900b001e18243f3910c803b00fc3aa87ef0006444c835802120160504007801d20660b448888043220e0e6417f401d807e1d543f787510006444c835802120160504024800f0192007403882fe807f0084805804120d5005e010900b20d61d3401f8017008320ac6e3805b1f79005e3a68041220200848058017059a436401f87610006444c835814101223d8c0078e4b08f64434a33827304f20224053cb07222102261778608802f000c889906b0042402c0a080911ec6005c07d81308083000c8898021201602447b1906b0326067c8198679223100fe8358efd01c21d8401080408007008480580911ec6000c0078e4b011244444ca815b02ba3ef487e80a7007e333c88082c521b209dc054882b033e44342409118815303c43048e690c0e02aa053cfbd20d61d343a587430ebe02e40708efd008605f481980a9014d02e6010900b2ab641aa044d06b0042402c0a080e901723ef40448021201602e47de80fd20d603a40488f63019e064c88080bf21fa057405e91190282003c240910d035e0e9c19340cf817a4464010900b01723ef401b906b01d20504024800f2066556ca488851299a1d8c15e910d08ea0e9c6b290fd0fd2127c88d91e321b102f6010900b20d603a40a0804901223d8c001800f032a067c11d90332202556c6fe9491299a1d9487e82bd059a11d475694e3238a057486c911b130e0e1c0df40b9a0d603a4010900b028202447b1800f1c9602e488c8195033e40cc8808105017e43f43c181af0ec232240c18ccc817312440ad906b0042402c0a0800f01723bf4711928f08ea0f5c3be91068173008480580911ec641ac00180ed173a261c1d6910d220e1204a5e93d91b8d00860488f6320d6000c0cd911901723ef40a980bd05e226548888187222e033c0768b9d130e0e341d683b5221a441c201833f07aa278c2128f2b0fa21ebc01040cf81223d8c0c6903301723ef405e906b02a6000c4ca9111030e445c77e83d90216174205ec0911ec6066c88c818d206641ac0079113029e02f40679111073a042477e928f00ce0f241eb84770961042605c8108819f02f40488f630336446483580b91f7a054c0278003001e03c4049838d074a4434063c47700cd02f60488f6320d602e47de8153009e000c00780d701d2038404991111dfa0eac0c29107222e118c5f140b9a0d606c48358147023202447b1819b22320634819800f0ec21d8c3a187eb014e02e4889968d27020a9c88b84b5221a53541e483f5094902e60488f63031a40cc8358743014e322408c8003001e055c4ca9111054e304c00484c9075a3334054c1891e5d024605c80a9206641ac06d800f0122063c0cb900b223206040bc817d1f7a3bf4a5a89971e5e5a8c2068009019d0246054903302f202a481980bd2016064488c80b920d63ef404887611912036c0c0817d222e3bf404b94ad132e441c2068136817b031c09481a920d6050405c80a92066036c0d6876119120cec0bc815d030205f47de83af222e3bf4a7d9110817302a4819906b03020322054d06b0152402c0a08161018e068c05c80db001e02f419481ad0a4a1d7c26987570f2902f6054900b20d6050406d84751cfd02a690080a8817302a40b080c7034202e419d40a99f7a03fc04e80a91f7a024683580db2dd101761c980668083556c805401782824e32001c0032aea005a001c05d1f7a005c020911302a2000c819818f032e064c835900b22323d8c23c80db0113368c4ef405d8082000c819906b02f60322001c00300830234048800f09a20024461400380060f2400b82f3040e444c0a88041201641ac05e8efd0112445c02e87610e864e04084c1831f7902f6947906a81130f241f883f5030a4444883968d1f7a03a4882835680bb41ac084887a808341ac7218017020a0bcc00788fd058a436411192b90dda304a00ec3f107ea444477a91068007000c00b80890122003c835814d017a3bf400e911900821824888928f07ae0172020d06b0132003c7b188950081007600e80bd1dfa41ac0018207001e18240cd9111201608eca55401da0d602f477e80e1006a005c0a6820700ae4cdc7b1906b0112024400791f101961d84644843f003a174205ec01720d6053400182070122003c4ec911101d22c1c3b2939700ae53d402ed4d5220d007620c9110800741ac886804d002e081c0a680031dfa00d4070801d1a8a444200ec09100f602240468207002e443400e80031dfa038401a804d001e111c02e911b139202f41c9838f222657fc88340bd81c200d45ea405d802e053402682071f89010621f91108007062400e805d002e05340209033003a443402682070122003c26989d922220e440748b07266e1d7c3ab800280bb445c0078cfe8083017405e910d0256402c83580c90082445c04680e107b2115488840bd825644340bf906b1dfa402c00780e102ca44640cb80bd02890596070900b090205140c98f63081a531439f874f13be05ec7de4145802e402c17990631b7d04ae00b82f320e10076886801705e600740959071206504ae8358017029a0f241798207021241ac94781af1dfa) (ReplayFast.packedGroup 6 0x3fea0dccac715aa145c56286bf011606bc5678687235a06cc0dc933d09e213d490f8aca8373022c35181af159e161430985f30d0e215c42a8813103a201432e942911c2114456541af83722b34b2b8ad5035e2b0c562923b2b4a2b2a0d7c08b159a595c56a941d035d06e60458acd2cae2b5422881af958e2b2c27a828d1589022e5668ad315a206bc56a8ac50b9e06e456486ab0a1a2adc349808b14aa2b3a045cab70d262b440dc8ac9020e2b140068ac301165a1c565408b87021454ad2808b02de5a7c2988459005210ecaf088ca83732b4408384bb2cb506be1588acc835b06bc0d68aca835f06e436581af15d906e60d68acb15aa2afc3538ac526262b4a0d7cac70632113493588c912c22b140d98ac906ea141c2c29322835b2b3418c851527fa567427e816f034a069c7669598833314640954173889614f435787de82cf1994a84416589b2136c1dd8bba82a30b94093414f8c9e14dc14f829d00e10516b2f8cd512760422078c519064204e44f7853301e24e520a1c29f017d04dea44933b0c7100861729554802f005c010412f802e0c0a095c0170621034e00b80d2821b005c086411f802e0922087c01704a1020600b80808213005c0f04107802e043a07bc01701ed041600b84be81f7005c91b40f5802e3d7206ec0171375036e00b82ca819f005c48040c9802e094a05fc0170c5102f600b86508173005c2ac40b1802e541a055c017130102a600b897c814f005c21a4093802e25c2045c01712c5022600b895c80fb005c0b9407b802e02c203cc017129101de00b925c80eb005c49b4071802e245a02ec017108d015600b893080a7005c8f64033802e00ca028c0170125013e00b8878808728a45d94017802e01d404486ab00f2017420b8053009e010c192827d0512226c022c611207d010e00b83250086257a00bc96d1272254402e8045086624cc00b895100ea145491d894c802f254402e80450866022403c8075082e015400b86f119e20c6402888b1115a230430e964107720dd4a02405180aa1bc44a8805d086601d404486ab00f2187c388886510c21f2c91c805100e226241c08793121101c6044807900ba105c1dc92a3081e50540384051811201e44bc94152546268200bc017063233c200bc95100ba01142198075011201e400b89b3131a590443092392546505450b401780ea022435580790dea0154029804f00a21a1c9b4801700fa425c81090f1230a3adc43180db2ab612ac23f88050ebe1b4c41e874b058a041c47e4045808a231c03b807b01160a84001404580ea0224355807912a2017420b8055009e014430885f324a6219440e86390c6a086400b80dd011622c443480450a56425c81091852ab6050432d8764808b022402a804500a24ba4048933706e6296a048c141029e4072045c04f002e022403c895100ba015402980510ace095c87890e90a5611ec87640898112251203cc08900ea01e4284894480f301e44a6408980aa014404483310941022628c895080fb015402891952da2461203cc505282901d603a8975056259c403b807b00f259f4150407980fa017403b84410a363cec280853100f60cbc756407580ba01dc03e8a31088a2f0c832407194220dd44d0405d927201d402e804f002e015497e8b87028206b43af927f0e9601e40388321064a240c162805b066e000c12b88a880f30b3414294a480eb013c00b805500a2306480c4071a29e10148a6405d809e005c02a805321d21014875405ba26a1014897404380a6013c841404188a21bec35c878e807f39dc7c2402581ea0312011c08b23990086040852e803b000c92f90548033085c10d8636802f3d1400b8f6f00a63d6c0288f3306660ce47ba80750005005e02980511e660c6c00c8021003a005c796401d80420064029805106363d6c1068f33028600740bb8f451e6e1d4c6e34021804601ec01081dd1ea100767a2801900a6014418d8f331d9236fa00cc0511e6601547be807900fa11d423d84811f063e245b0801900a23ccc02a8f7d08f63e0c23a805306363d6c106814300f201f4020879f099a1b2c182401980a23ccc02a8f7d08f63e0c23a96db003a006402882f300a6009436586bb05da4c0c3368f2d0dce0abc01f8f51276a3de200cc01d0031010602a8f7d1f02014c028831b10da3ccc7ad820d0286010200cc0511e6601547be847b1f0611d47c096db00aa3df402880531e663d6c10681430d9600643cf886b008100fe7c0805100a63ccc02a8f7d1eb608340a1803b007e00643cf80418dd63d1201fc05105e6014c17680211df23d42010c2af26063cb200ec0551efa0144799847b1f0601f403c847509022d847c44017a6ea04ba007d32900124712001c00f20d602447b180212016000c889801d1dfa038401f9111002e40cc0ca80c9223211e4020860907d60ae488340418006444c010900b01223d8c00b9033032a446423c906b003a3bf4070800f00ba443200bc0911ec600fc888906b003a3bf407080171912000c88980212016050400781050ba20f24304910d1b46527201fc01d002e322400191130042402c835800f007e40cc66683a905a100fe0019113073a41ac00e8efd01c2008480580911ec6003c0ca911908f2019a00ec01d007e444200ec0911ec6007423a800322260084805847b221a4c0488380170f5a)))) (q (q (q (ReplayFast.packedGroup 6 0x7b629b81e3807e04220a1c1ed06a655fa08ec51903ad04362968080814b1ad46a7407d9dae45b41c7917a80c3465c88a9093227616ec08e403f9c2a002e5e1800b0c0e029410d829f007e0a7419c810d0536177c19a818109fe0184376863d0a4a0d740d3406185360a7419c800b066a02940c084ff04360a7c01f810d0a4a3b9a005c29f007e0a7419c810d00161cf4106401da156289c88f400b8482029414f803f053a0ce4086829b0512018402a8143071a28a451e86ed04720d2c4c383ad0a061bc44ab820303c610a40f581c900fa0cd40c4813f1a5e07f4100820f20c241ec00e902920f23eac160800a841f3f2499b4201809a012c87441fd96a2083c87041eb8cda28b2030c29f007e0a7419c810d014a140c09e808f0482086c14d816f066a062403086050c86078c1b686ed0852055c0d080d5005600a41c181fd04010186052829f007e0a7419c810d03120cd4281816f027a0904278821b0536177ca1e820300c207ac0af81a503420874270948f290a255c25381e3040324146b6915d111a42ac1009337267203847834201a0da41647cf88df04023fe20f5c335053e00fc14e8339021a0294281816f09e20a6c2ef81570dda18f41ae81a70a0a24140f54241830e02920dfc5f1037d08ee3468a1a837306e443842378d5e3402082c1051dd508a637a82d28447053431941eb97c630545b881eb109e468c60b96152d4d07ae92392d3152502960528339043600fc14f81eb0452055c1118a5d027508a614d81eb066a05f444b42238c0e0a7402a820d075a563c4e641eb814a086c01f81eb03163aec19a829f053a0ce4086829b123a59fa10ec08f06ca57fc018954300fd07ae19a80a5053e0a7401f8339021a086c14d8ecd02b61df40a1820d130e28a451e86f102f2060ca4384ed23aa33fc0f58a191705029614f829d007e0ce4086829b0dda241432180bf0c7a086c19a95170bbe08740af8be30446062c05291b928ce14940d34223832205bc4788fd0843b0cd42ef829b02a605e41ae81a0821b01c4086826f0dd9086e19c829d053e041437680bf043605e4503421b84360a7c14e810505361bb432180bf0c7a177c1ae8f1c84370a7c14e81050dda02fc10d81352375086e14f829d020a1bb405f951704360674413421b853a0a7c08286ed0bbe0a6ca8685af070a4abc0158031047a129a01fc321061a0a7414d829f007e02fc2d081331105085e69880151a1d00fe1869549053a0a7c51586ed14521a140b381f302ae01c400480cf130e132451e86f1075a00fc278876719fe181c1fb403f853a055c0678a3d03ca04a4264829f130e12ac92f829b007e14140c88525264a303429d8c1506d21c1442b88551b561f0440987db042e086c30e8223177a08744554223a41e06ca10ec21d153a08d4575421da6a60d541208aa08437320442a87e10d56121c2258bcc842f2fbc10b8a9b188635645984217842e31449078c72842f0d549938cec807f0eb4ab0948311e2069c0be8181190e00fc24991b3187908568a182c121e1083603d80cf0dd907d61618f6c83d738440f541f38cca07d20f7d42b254107b60ad955683d7438c7089011058a44720f4c6b900121ba20f0c027024d07663178080818f0e4c06341d7810214c20eac24328b506ee0dd8be109f234220ddc4f309ee33420a5c22d00ed05161d893b081c73c0c8a090f9225a038c10c865a8137597c49d809a82371c8471a410380e2020403a409b8a36051429840158136305c28080150866181c5f785472ba214dc45c85050956046cb1186fd0afe0fdc1a68103156a107c54d4103889a151c4a095a710121f74081846c8237140421985372b1a58dca33805502ae05f4468409f886600347a49676802b005404f8db5185d027e08d8b21013e005461a934f10ae4a5c94c82350261046e5f7810389ea30d204fcab515662c8400a8bef09ea2b54547934f10b615da00acb2117de30bc00a8c350be200f41de8bdc802b30d427a8c2f0be225cc4b78547128214ec54781d3269e27ec22e8855109e15fc2c0834f0f2206cc9dc88990576046c5ee8103013e08dc00a41038dee0ef412e40e5855e11ba050c10301fe137204dcbcb17de026c54788291869026e2a38b2b167a250404d875d148e200440492310fba449446a814b013203fcadd80a10e81005e317801681372cac59e809b10ae542c5b2409b967a17ec2798355077636ac3e0935307c24db410a80e5073e075404d82410eda06ea0eacb3d06aa17ec3e0936d077613cc1f080e503aa151c4a088fb11fe14ec25b8631080e10ac5b2814b0fb62154382414b889a13cc1aa88d5029611b20eacb3d10461c8c42c96bb16c906ee0dd824103a906fe35086f50b1220dc49a41b98d161a343448b3682632b34045c08b0a2a04c20d7c4f512c904c6565851b158a2b540988ad309ea2b1a098c13118062b22045c1311592022c0d68acb0a0e2b120d6d69f015213f4298802d2afe05bc27583e90315022e5698ac70116140427e8ac313962b2a045cac70262022c36596290a62056c0ab8a69035a062c0b0816f13ee2b2a0d6c17d2b9104c65698acd158e022c0dc86a1035e2b3c2f9868708ea4ff456584f50e0a215442788052462468c1bf8319035a0af409c959f063a2adc0b087a70f465844892874f0ebe2b0c09881b10a02) (ReplayFast.packedGroup 6 0x2f2404d8bcb023a2f240e884f5036907465dc8bc90d22026c5e5933d109e48c4b1081b5977e4ff45e0416397722f245878693057a22cc04d8bcb0c3a1ab43798163177a1434915943b10c2170441d844b1775058e5e08bc901362f2c35693fd177e4c4c5dd409b9782026c2da8bbe8137026c28d8bc08137026cb398bc9178e1a1c5e285f31772058c5de893b089e141ca188bc109e247320b1d65f1781026e04d954f1789026e5e08bc91776026c5e58163097604720b1c09b179618bc0b181d70a2204765dc811d1779058e5e585f3177e13d40e8411d8d22184c2f986ab0a1a50ea08cc5ad03b654ca086d51d2a8e06d2050cceb1a4102666628bfd17de0264255811c81332ff43658c350132302c15882bb179604c4a8584f910ae2154b70881d100a06cc5ee826d0afe4ee45bd887d004502663658c350d0e13d4226933d10aa213c3ed8805246211bc08c809917962f7493291c302c2141460b8501031638fc5bd887d054d02665ee8c352992058434384f5267a213c918844d10aa1f6c23783bb014211b41a8811910ae20743e085f30c5e25cc136841b0fe6305c2c883e5016a02640c58163021a1d5c3bb908c85772ff461a82b11796542c42b881d17ba5b1c54742b1a83a305a08ec62f0239038e62580e318b9049e1da815d00a10046b05833b106600440be812700f608b448d88db17c6241415840a981522f8a049c51501250ae6379934485630ac415c914908ca3f2a15cc46708c63f3a158c8eb22a10a3637d815081b3088475640b7812e036439a80b680472c7447382b116360a3459082a71276008a158c28d164218948d48b18854f0a3459086bf1a5a2d62146cb13163a01b458f828d162a587c58b8b19163e5674587940116210a3658e8b1f0d425a8c9fe8b1726262c42067c531019e14ca142c3bd269e215c42796cf05d109f61869391063e059a096cf1f025a3e2213dc157035109e62ad85610b4e561213bc44b17c509d60ab842e84e71bd48d1932d103109be226844f166502a60549625117645b2130c7971de107dea0c81b2811715fc2c2808a836b58ec9b081f712ed022e0da808a84bb06940d392010825078e03181e284a74f1c1c484390c9d007e357801e84a31bcc1dc87f92a1509361dd84f5089a1a4401e870502c2215c42a87c10fb60f94af6846e849312e425e8050848317fc34394e70e0908e67f2916908ce4622038c0710a6108960a39690841314ec11a872f07a21ed41448208843b3dac79482af1e99086e1e2922c843312ec095420f89760472105c1090a6d080e11a826083fb1b2416b41df8432082c879418580be1bb205fc607075a0ed452840b1853a002c0ad8055019e0eb41da80b102f6061451e80bf098e48b4281860707f502fe058817b021e149c4c940b182b601541da83ad053a033c14f84ab023228f405880bd021e14cc2828515240223440b08177143202fa0b4c165181213cc5f6416589ee038e27c8be0817f2ef45dd8bc9089602fc27a8bbe817f2eec348846f0fae48c40b28bbe817b002c83240b1ab1e02c205cc00b0675020604085368153038cb12405f80be07b203fc0491a95017e21d8439009d010e278805f00fe00345dd80a909ee2f842d0800b017e010ca8640a980fe2fb202fc07f0152017c5e18cda80bf01fc0548cd1045632bc63e805f09e2053c05c822b00fe02a46578cd10d5e00345dd841718fa0ee41ba861903be336c28684d7081e15fc3e487cb0dda07ac3f0921310ca12ac90782cf0912079418c82cd27362e5205cc4f1017d02a627880bf015200fc03f800d177613dc5f085152b4a04ac51485b100b902a603f800d177613dc5f084f122ad01fe00584f1017e0cec18c8bc3007e01fc006822b147602e42988533095610ec02e80a9017a1bc41b781691a2e2de4573895b0d5a1c4410787f1241505a627a843c817b07f45de80bd089613d434895ef02d21ea45c0822918b502fe1158315062602fc04494d903d902e601f800b00f228ec2d080b88087193cb1e804281c71194b3240b9801a08ac28a81df03fa2ef405e84f52bde2e0456c8c5b0f2630ea03fc4f10b4a01fc05c86ed044e02fe18a8089029d02f605f8bbc817302e42d284c5098614ac05e40bf988231dc5c28add0f2631c205cc6cb001a255ca6a86f1000202e4302807f0b4a1a6c2a384f1045618bc05f802f2ad614c4255853300ba081c92288f510ba522c112957f2bc2530c0c5862709d2038c0fec4f309f206ec6728d0f15f2324c3c98ba681c72984a6a8d6d176a13c405f956b23ae2ef40fe893f036e4cdc3b087630eca32243ce87b901c632a4183846b055a405c1b981730b26460a0fec4f10a0a080c283850d03fa317a101c50509e2310427a8c3b03fb55ac05fd3e70a6102a626280bf2dde58f403184c309ce1a045148227124207240544063820e149caa7852d09e212ac006822b040613f40318d0f19b631dc67b844d25223a3c3fa8d310fc2506465585ed1a75018e115800d095613c42968107040613f4031820f00160f9a031c4ab19721aac0318be117764a443fa87e1090a0dbc3788cd1003e31f2031ccb90956002c1f3864f0afe16840fe806318825abc651420f99ca2ef46578e8f19dd080e1018107045613f44ad4203820e149caa7822b19ee13f473e8d0e83fb34246928e8f18e1)) (q (ReplayFast.packedGroup 6 0xbc05484ab127602f40f5912f14521e3c5f191c503fe13d427c81732de62d2467e8c63055a4f1427681771fbd02f649d85e10ba62f8c27884f9238a359463196f32a0502a62bf84f10eb61bb4052917b17c613d42328fdf0ae613b41e78cfc805f0e2c7508853005e1bb4aaa80a8801f023c04686b50e2a1834316929b24d606d40079159017a15fc05083752302523c1c58ea11f0e00c4376825f27da43ba05ec6af23364f1c8c08375193617cc060856904aa489c3498b2e801f06d405e800f17c5030640787210e0502f60da929b017a26bc04686b5269614142bf80a106ea030449d8581014a1b9463086850f8a144a060c1b525360234050857f2696031c13b80c0818f06d4255801f0a4233f205ec08d253606d45f1844b001e15fc05080bd018212ac00f84ff19f90306357934b0a0a1ad494d81b5014a1b94689866d263a22bc11b8b49054a2ea205ec1b5253602345f1800f014215fc348844b2696141449d85f30b020294a1884ff19f102862bf8c9b127616040528c96801f1a4404786b526964a6c0da86f90142326c99e885710261e040078b8c81431a4437988410422203c390931d04ca4cf41518cfd1a26137c3c7408f811a1ad4316926b036a023c49d8b0115fa2b8c2f980a11082203c39080bd0e0e2f8a05ec6b5036a18b49a5852115e102862bf8581014a2bea047c6b50c5a4a6c0da8afe801f06d40078e14811b148c9a540858d3a0b5a035c66d0cea0f8c08a40079e0a001c893404589ee27ea008c0bd002100ce302859b0c461b145b98d5d0ab90046832800f0022141419c8335051201ac0428611011a00cc00481e90dda045434d857f242e408c22f882d23461c2c3568b7880670cd419c8011001e01ac042808d0a0a0a242928033152e023c6328044811f1aac5fd403382de1becb3684ff078219ac340867308b2115ca8b8a29118647141f183b5054203240c58fa901820684019826b04ce09c424781c8811b0a24046808f086e15f2047c5f30a0a0a2442b884f103a468c22f8be70afe28a40478bbd0fe63202047d66d0a4902362f9800903d21bb4342857f0afa489422f4085985a01ac04280110a0a0ce48228b1b057a1b2c1448a892362215c4278dab252e468c9318d190cc2306c0e990b120aa09143c680e113d502160088505185a0ce41448ba90d5a2a2458d860123621a4c42b943b252e172c30b92991a32198460d406b982e003e05e960b066a49ac19c906523a22774494806b045a16dc150869b001e0d8a033c7a100ce4b62035c4c90dd9004619a801106ee59cc38c832f2cfe0aec4ee80ef2cf5019e01a9652802302f4035806706720cd4046801104d6023c0f990650dfe1aec9c880e90109023e09d8ecd005a550c58c8d8d182e14745f9408d86720cd40d4826b05ce07d45b8406b80d6055c0468067066a06940b0816f11e2305c5ff8c15182209fc164408d866a0402035d065011a023c0338339066a02e43769517022a102c4ee806b034e0694135827102a6028424e8401068e4c04ab08be311e24bda050c33500ce0ce405c86ed2a2e1a6c374869f018e456c0508437182e586c60840c78936019c0638335034e09ac19c821517c64bdc2aa8d8c818f23c499284ef2b0a031a035c33900d605e40af4067866a019c082810b826a0692082c10b066a019c0d380ef067241949e58104821700248324101853659fa033c06700d706340084067867204048324011866a069c0be8111043a0ce40c0816f02f2004403388f1058e0b045244067866a069c0bc811102de05f40c08011043a0ce414d829700ce3aec085806b289e070414388f11fa60efc9cc8c870135042e52c808f093501ae08f806b11e2269c085406b9696254c5a48b4d168a01ac594411f849e0f24478812c80cf0a6414b829b022205bc0be818100220ce415e8133023e4194074820d208a1bfc16193910a96019c13183f8858f02f458c810b07921f3c4d3421d866a1c6415d4215842a2c2a085c21d1336207c08594f885871b2c1da8493076233fc5db88f1212644ec6b389ea802306340c8813513de419419c83350012004437642c1a08a419215dd60b2ce60cbc4ee8a5885633c2c7d684691e7d06ae27e81ab0a2a097202fc6e300bd08e628c81a481d304541da81ea80cf075c03385030302061c34d8343018f2f8c491823880cf075c33593c919fe2f8c84a918d2332464c07480c7073a019c8c0847508f24c0480f92012c490a9e5358a7114da5004537427b8b560d7c396426d980e30cc2858bd88433145401f80930a6658a401491c7103507e6005869b12ae169495383e7075a1b9c21d804e81b712ec06d821883cf0cd400141db865206d6b3e88c90a361c5c32a8cd524d606d40eb81db095614b47508acf0366079c1368b8e83cf06cc0f38bd71426398c0fc426d89e219cc66a8b9f003e569460241f9a1e243a420190ea83b7075c29981db04f629620edc4e9238e0694013954083a335840f941b5919224ec28d81d682c758e48ea963c823b0b5c985855e813704745e2816316ce026c5e58bc9007e2f1c3508687036a07440fc943a83a3026c5e5850503a22ef42868bb883a3058c5b38321236e2efc04d8bcb03a2142c5dc41d1977e2eec2268bc909ea04745e2816316ce026c5e585c9007e2f1a0dac09b179618745dc411d9776) (ReplayFast.packedGroup 6 0x342c55889f719a500769bf8a00800f15fc1db816303920a8c01192a9026206cc29e861b000e17ac00e890f1216180411a80730f4a504cb358bee803b26fc00e8beb05022daa00ed2a909ea2f441328bf0800f4a240474005807a007400280110672001c04d801f005e0cd40da800b00ce33645fe8c352d0e302a00fc007000a004414d8335003d019e017829b02621884005841500ce2fac5ef8bed00da14345414067805e0a6c19a813100160a741448699012a30c45468bfb0a1a12b403386470112217c0ab81a4812b17fc27c870925de223c5f881ab16d900be19a81b50536002c5e68bdd17b22f3c5ed81af17a2007e27e825c800f026c14d8335002206d400e803d0a0a001c255852b0512002c0178095186a0a6c19a8011036a007401e8505000e12ac2958289001600bc04a806d00ae007c28a8c94803f0a6c19a8011036a007401e8505000e12ac2958289001600bc04a8a8f053604c41dc829b066a00440da801d007a141400384ab0a560a24005802f012a0acc3798621046a08245f78c21003e094204ac095177a2fec2ff91530f4a187456f4095813601b40338a8d0bfe1e9415340678c06019c2e7915280cf180c37a8bed02622f6c11a83b913a2307ca0c81b30bda1f9429c402f98662a2c017809a80671a6466b402f8c0604c45f58bd91862173c11a882904a2307400fc53d03ed001e282803d003a004400580970a6e13c427e800717f2301c2278a8b01364a44903934f1861001e19a8011012e14dc0c3818904160074002833905360a7c317801f0336521406a82e705d600ac04a80ad2906513c253941906d626ac78c813f0d9a001a00fc06d066a00440da803d012e14dc27e84f104161414002833900160a740d08129005e007c01985c90e0225942268c7880672f6c5fd968b0fea1f84afd8bec803f141400f82b300ae048c5dd401f99ee045c6558217003e00cc69d4057a582272c658402f8022082c19a8005034204cc02a838d067214dc0c384c1031200f400e862f014a1e845db92d900ae019c0db82fb0ebe3dbc93f802e814b14dc27e8be100aa0e3414f862f0296387c5db84c1281a015c0db93370ebe0bec93f8f05005e3dba04bc3390c8e025c008852908720a74044863f0c8a00f4002829b0a2a029490081330316026c21895950cde00ac01483830f7a15d475a8cb50375029619a829b053e06849cb80d506ba1e84015836501363ad41ee8e80812f00442948439053a022431f8645007a001419a81b506720a6c005829f012e06849cb80d506ba00ac17583650136242c7358d4d07ba39d204bc5150a5206d490081330316242c218809701c639d201ec00500220cd476f8238803b001419a80110016008cacf800b163a01b419a8011036a0a6c58f801d162e09bc01e80a5015225942858b2c8153002c58e806d16862cacb438b30814b17245a192c1165500f627b87a8803b008c27e8218800b0cd4008833900160a740b0818102f20294054801d0c8e18f432185330a0a02d458e802300da0bac1738167015e513c0e282e1000a0edc13c8b17163e0da401e89c3177502d600e864702fa00440c085330a0a15fc19c8179014a043c0b08335036a0a6c00580c1017a026c05a8097078e05bc5f8880317c1025e5698c350c3e145404b40b582de02d42aa89bf01c630c2060c01d0c8e05f4008818102f20294321863d06720a74054833505d60b9c05781c505c23b0c05a40bd8022060400e86470a6614140b08335036a0a6c0059289121605bc04d83c717c22f4427c87011815007619c8179053a00440c080a501522ed40be8161066a06d414d800b053e18bc05e83ad29aa57fc76183650a8e1814015803101aa550c11e8a631c2e53f43338167065a0b843de80230a662edc3068505018e026c00e928902de0f1c2ff9153181500760058335002206040bc80a506720a7405480bd2bfe0eb41b280312a8653f40b3829b176a535414f802b01aa298c0be8e171d8608f4333832d0f7a008c5db88df117e00740609336818f242c46f88bf003a1ff4060d33b072a0a4205ec179053a00440c080a5015205f419a829b053e05b406a81a90a5602d650c809a8153055c0c880ce814b004419c829d0a6214dc044819102bd02861908198812f2fec6048bed184a2f22047c13116f206cc1018a8c811b1aac5d0405b8aca06ca017d135016a025ca6280072602016a007d29b011a003c01781b519d100be35a800f011a18b4017800302620a2c540402f836a004200dc0110675003e0da926b001e4a6c35a934b0a0a540468d8d190be6326467d88e117c5003e047808d253606d40078d1d193a24ec1ba801b005e15fc42092131062153c556402fa30e02942c08d148037023494d81b51a3a24ec35a87150ba618b4935948f07160e249e3803104f61bb49f68d150b02006a007c08d24d606d400784f101424f1c01740a1836a49ac94d934b0a0a1ad438a860d001e028405480bd0de61be45f1844b0d2213d40608375140209948c3846505461b7c7ef80eb05ad03069a581b50a42323205ec6b50df2045437695170f1e2f8cb80849d017a0dd45e940bd88961f8c231846522ca3f7ca4b807681530284046934b0a0a4a6c0da84ab1276326c13b8a008143003c27886f3011a1ad438a85e12696141494d926b036a1be42bf80a106ea))) (q (q (ReplayFast.packedGroup 6 0x17cc356861116321a4c71a93512876213c18c89050a0a468c0208bff1b922f4a020d51d0d360104b69816f043652c42ec81a7021604642b0953301a201da01dc00b001200ec5d58b9b16161aac023403b97e600ec00486ad1632011e30885f30d261474a1d403b8016305a004c00b017e05ac0048b71182e0014079803b0d262fcc00280f3008e2b8c64c82770451011e3df81308077269455e40098d72002407d401b861a006a01cc03700723eba010cbe11976015a008c01102ba5364010801129b206d401d801101d61b8436d815d29b20ec40a280f70992000c0448043061e0884113919b22e2425422183e3009610a41cd8ff72be100ee36d801102ba0eb4264800d030e57fa010d53d036900460ae94d9127600440a28021098e3b0402c8fd52aae13f4293809b23ae3ab415e803b02f605fc0d7832110ea06c4387875f0ec21edc93f8c89008e3f9478b914f1d3208940c8901b031a3e02023c70f1416332c20d80471e263c3c76c804d067e39bc2c38378808f0f5c6818fd71ef208940c6901480770084263801129b2057476080590a4e3ab419081a527ca0b7c2bd803b2132418402d908880770084008815d00b2131ca6c81451d82149c7568321034a4f94100920119960ce40018f0b03be0192010c30d02ba00440a294d9004213f40838527009e078c01d833501de296201dc95b19c500866b283ad071a4714189830d0dc21b6c0ae8011028a536401085030df602b422183391e1600ec0d48333034900ee7b980fd00923bcc0a380371f5a140c37d84d30136138c26f891f05ae015415580c51eb2303cb2983d706924e840e7828f214900866b283ad071a057418686e10db600440a294d90792062405d815108860ce47798f591e16303c7b9814700921b04737828f0005004601d802100220c4c0ae804f014e14cc0618adb07f20ce40a180f9032a062a01dc15d099a0eb4a9e802106720292010c15d004213341d6953d098e026c49d81c502d246348b8841b07962f3c5ee8bf517a100860ae830d062600841d88995099214ac1998a5880430ce4189830d0dc21b6c04d94d91e7e01ac299804f098600847d695ff27ce00c401d85d703ba54ca01dd3151be50086a6c8ef307ba0f547ac80ed1f02008474f844307c63dcc7ee81a280430f547c0804700763bcc1a884691e1637d40108f731d2e050471b406ba9b22f8c6b2806b075a0f8c0f440a5a9b23eb41fc94d91e7e3bcc00180e7030605f40d18f55123d013e261804e802353645f18d65075a0ec424980a50022060c15841e9a0fe068a0d7d1731e3e0f5c8c7411383160034af08027022606bc01280ae82830504af8402d96f62fbc01681b283c7002c61a41c197c233441198cae829f0ee41dd8c928017002c0e04127863e032401f8005012a47dc18480890a6a0564093814e83b703041fe40df81be109a0ebcf571e620b147b441c9a3461c3409841c7818204120e2c515035907060ed90648377009c01241b5800a02ba0d7d595031506ae79185711f4106a60b785028097012c024900683473c2c057419b9b763eea0cccb252c05064612c8b0c80bf116c0fe400f80be003a002c005001d061e0fc800e830b094c00740a98152003a0bbc1e3001d010e021800e814b029400740b98172003a040c62f010105ce0f6800e82db0614007406380c6003a01fc03f001d025e04b800e811f023c007409f813e003a0b5cb3f001d0036006800e82c708ac0074161a49a003a0acc1fb001d053e7a7800e8297395400740ab8156003a09fc6fd001d04d631786b6825b17e400741278932003a091c62f1251047e0e3800e823b18bc4ee4117adde003a08ad677001d0446b24800e821f4b440074105a4a2003a081d2c3001d0226044800e812b0254007407980f2003a080d3db001d03ee953800e81e74764007405d80ba003a075c5df001d03a62cd800e81c716a400740e18b4a003a06dc5a1001d0356320800e819f18ec00740c98c4e003a063c623001d0306303800e817f181400740bd8b62003a05ac433001d02ce21d800e816310e400740af8c9e003a056c159051902ae0028eda8153001470540a5876202fa04bc1e3029d0256002833a8127146406d408f800a588a039c22f024d01ae37d8cfe80cf00141254055823a360a01ec50b03e100be34982b4801f003c5f4402d889a0ae200fc44b28550076190851913de02cc72780d10491003e608800f185630b4958801d0d42506a00ec1db185d003e0ed8c2d020e00740078c2e803b511c049851502de0c941908029005a5a7c0eb91c72bc2068a007c20f185a041c00786bb061a3854602801d0cda19ec15180e9022a01ac26280f503161c6c0b085c313ee1aac551401d9c2a0c8418686bb2cea4e6ca82821f240208340678103032203cc0c5400f980a2fdc5ba85090d5630b499985c280170ca40074007872244ac85f82af1fb50016002800b000e14048324007800a181c14d800b053a0a7c19a8289067200440da84330916347c05585370786141406a84ab2b1a02c402a8157034205840be816b1fa64f841fc88b91aea03eca1b941906c20edc2bf93b5000e17f4173869f03ca06cc00e8bdb18122fec5f6844d140100760d981310c3615a4909886324c6007c29e802f0c3215a4407801d15de23a4552402f953632544fb8c7e803f) (ReplayFast.packedGroup 6 0x60098009000a1b2c007816300860034075803f01c202f406d817701724f1c00094091472013c05980cf01aa0174044843100e2004c00284fb027a067c0888197033a3bb4b1c8a3f1d7e06dc99b94070ebe3b2c93f8f7b221254b4873404f802600240218177000a003c070940914721b2c06d800102c64f1c05e803f01d600340b98075280e1b7436c83e304ea035c76a8e5714120f4c28f93368093307c4438bec80771a4c01d8c011466013201dd6b90d262f8451984f713f6039a019ccaf19de221c672402380da00cc58e402199223544570401f809200ec1428a8680331a1c09087ab108a16fca12401796ee35440524013802600640f140138032006c01180130042006400a84f50d2217cc00b8705009a019442a86610059005e01180090026041c01084f50d22005c2f986f300320ce438280a500ca03e471d884f003e024c05d40238032039c01084f50d2217cc00c870510ae004c1868015002e04c402682350cc206cc46280ac8043050400c8076802f004c00b8009038a008c00c85f30042016c3498705109e48c402780552d160162010c023001200640a0802101de019405d8077015a0294349934f089e141c15f406780ca3d4c03b40238012071400c802309ea01da011c01b003300240098019004607140498b1717e21a4c3558bd10a1a297a017d2ef17a1008e00c81c51811006600480130126008c5fd802f09a6004c049802312b6006437a86ab2c0621944318861163e11343f083bd151a17dc033969b12b22de4010813080cf004c29d853d183e06cc34d93050b3a28aa017cbdb0047006400980932c3e13d4b738bce803318440098bed0032026c517923b002e31e200cc02317da184437a8013005e0af4190830d001238540919045023a01ec00c907903621d7c3b0927f1912019c09a808080cf004c1868e651c2a1aec19080671ede064478280c303a203d200cc2bd0be6004c365808d20aa06c40a6808b0ec600643ce882f02360c02046c0130d760c3419082bd0d961d1c109808b1bde3eac900816702a1022e00986cb0362053492a407b80261b2c83d9121217206c40a6821324a9008e011802f97da17cc3088bcd16d62c4c285802e80470024010c013061a037451d86ed04fa0204099807a803b1ab4046401781260022009c0171862005c00985f71519004e00b8bed002e004c0048b1f0d1a071460480210d42184437a844d12ce25ac5bc82f7054a022c5fd851917b6142c6e482731892218c41688430b1e16444539611026e379a009c009038a005c604809900260bcc19080210d42184400b801d11ca1424b01857f0b1248d4431809b0fc257ec09482e702ce513ca7b8c1e803b004c1798009002e008c098801d17f5008e04c801305e60c840048021002e093c5fd8a8d02721b1c28c86cf05524d6c1458167289e00c422982a3037e12a460f856f0745004e00b814500263344036810c802703940118009038a008400b93b901a615fc5a0895b0025051601180210012071400b868b021a06cc9dc80d30afe256c624410d864200240e28021002e1614abc81c3189207941b78505242a256a072c01717da00240e2801708ea0084ac088432346256cb1940238046026600b8bec8047008c098408b83320082011c0230042005c5468b1f0bee2f6c34586a10a160ef41418dc9191e218c32f8791100a0adc2328848804700240e28017181100860f18017802e00240e2814500ee006c05685f3095e026200bc1450d4205ac42791a30046372400b80212d6a2b12010c16b109e468c0a280210afe58cc282837f06320394086808a81cb05ac42791a30046580c0a286a11b922f3a045c145004216140d94017828a1a1c0b58855100a002442791a32c66141430885f310ae2074010808b00461a846e48a7d051618e420b8017095621243ed929716222f3412384f5089a0392011c023028a0084004816f049e022a0b7c0230be605140108009038a2f842c8858f0afe05ac42791a32c6614141bf831910aa201442b881d0d4218444a58947162e584409b81bd17e2567c09c89ef2cfe13a47794023828a00842bf816b109e468cb19850506fe0c6442a8805001207143438be100462dbc0b882f7039256040868bf0804305140b5884f234658cc2828855100a215c40e86a10c22002434385f32a3613c40a2816b109e468cb19850510aa201442b881d0d42184400486870be608fc010951a82d735ec0a2c0090be607140a1cc0717b2042c4708bea82830714004402189560762005c00b004100b6005802c80bf002c02f40578016015a08cc00b15a9026600580988217002c13640158016005207ec00b056503ee0058b6281f3002c6da40f780164a22079c00b136903be005889881db002cb3540e780162a3a068c00b0d9102ee0058bfc815b002c5ee40a780163432052c00b16f501de0058c0a80d7002c673406580162c8202dc00b14e901660058a9a80ab002c554404f80162a92026c00b184101260058ca4808f002c58140418016341201dc00b16a9006e0058bee8013002c00d8009182a305c5f192ff17a5006e5ff803b00362dc458c82a50012305434786f30a762a140e9966d2c4e2f8c22481ef17e500ee04d8b19182a00245f1882915090026004801ba0ca0c8400d4009a0ca3054606800b182e002c5b8803b0012)) (q (ReplayFast.packedGroup 6 0x3e0098009000a001c04a8001015e023c04d8117035a04ac29680d902c2003c2748169082204c2007c0090a5a0972003c333000e0c94098400780260024000808f000a02bc00780250052060c9cb80a3000e04ac29681ad0632026c12795c902ae3bfc00a8089025a0814a508169046238c44cf80311daa072c34985ff00c21c140858855109e1e448d1823b002d00660798af725822fe2007c013001200840008005015e001c095852d035a0c64047809b02d200c434985ff0e0a21544278791234604c400b81431aa20bdc11d80e71dba43da003c01300120c940978001000a02bc295965b038a141418c808f0136001c349800b8262002c03380ba801717fc3d28bf91466301a003c00900260004282808f0136078c604801d15ce4b545f6400180260024003800b02ba043c04d830b028200040a7812b0a0a082c20b81090afe2f6c0078c1f01d206cc26b965b17f5003e003800b061605040008a8d05e615fc34b82a516f10006004800700160574185812b0a3200240098001001e2fe400580070616057409586930a0a043c04d92c1180d003e00480130016001c185815d02561a4c282810f0136003c5f88bcf247602ea007c165001e2594017400f80ae01da005c0130012001c11782f3000215fc18b8089001e13c427e8501013600640f180fb01fa1c14190884f24620604acf8011001614d407685052522029c03586a5095a090200cc00900260004003800f0a02026c27e84f1045e022418b82f30afe007c011869306420604382959f10ae004440985350a0a00645fc92c10076324407488411a0d008e0098009003e0004003800f0a02026c27e8005045e02240a5831705e615fc0118037005a0c7c0828159024e05842eb80bf05ba0b5434e82d708921464019803d007230c201ec0090026032427e84f1038231f201cc0090a02026c27884ad136e328c36a8d24805b0004003822f062e003c01b802d026100de00484fd12b60c840c0959e805b2fb40048013151a08d40078501013613f40a7801f255213c42bf8bdb18120124b1080e90fee568c0d9401f8012003c280809b0bfe180c546401b8026030c0ed400f8012004c0008007045e0c5c0448537001e02fc082807301e2021a007c013001205040008007045e0c5c0448537076a14cc28280050afe027ca26809b02b2003c0f1801f2d72006a00fc1e30082011c27b801e801f0004016800f151500b60098009000e08bc00280890a6e0ed404f809b028200042bf800f180e30740228c30801f004c0048007045e02242998505001e18743dd400f800e0bcc000857f17b600645ec400780120714007809b02d2001a00ac18f027606ec0c5400f8012004c00384f1000a0f2405a81c7022a031c9e2958f0186519c0be81830aaa47ec572800f002a0c8c0418e4d18d63cf474e902720de108c04e85710f9a04f493f826304d2033200ac013002a01bc0a38e611e4a3f047c9840501bd0056009800515ca06dc3b287d3005a0054897402d8026001457281b70eca1e243b1875f1b663d9c87a90ad206a00e414889111f860274065829501fe1cac0e683710e39003e0048013000a02d40e3800709e204549e2946715ca031cac791fb0aaa060c0be80c10792003c016814d036e1d943c480371a6e2444793829304ae02a40558fb4806f004c0028ae5036e1d943e98a0f084500b600480130792030405a81c7000e13c40028115278a519c0be81832b1e155406391fb001e00041918e4d18d63a7440381ab05fa2f62007c013000a00dc0a482af001e0c8c7268c6b1e7215c4826400f80260abc0a4800515ca06dc3b287d3001e431c00ac0132d55003e009800520563d1c851972b04ae427405480aa800f00240098005001e140405a81c7022a031c9e2958f28ce060c2aa91fb1dda2b9476a84731412395c51c8007266d003e00480130136003c0718541012a0c640e28111002a078c6048ad3151a00f45ed40158026002404d800f01c6150408881c5007e01dc00a804c801f0024009809b012a0c6400784fd022202a401886930bfe1c1442a803f00ee005402680e9005900fe00986930e0a213c8d180950632000401f8acb1aa2301a01fc03f14fe1c2453e403f80261a4c382884f2346025418c80010262354401e8bd88063078c5698c09151a2f6c301803c801f004c004800f012a001429b8533076a00c401f8051027a055c0ad8197033e062c03f80c5005600a4a6b83651b72267c51c8e571412066c28f9488807f0024000800f0062021c29b403180121464299402180260442007c0130012026c0028417019e0354044800f0956040429584bd0222004c00481ad012a0c64000857f00621a4c2ff802100ee093400540218bfe1c1442791a3082a2aac0798bf92582590401040318012004c0d68095063200040f1895b15ce10545f692d51811003e0048013001e02a4084400f9d6a00240098531011204f406a80cf012a00040028431001e054c0928179007e0714050819f00fe01644cf803114720154027818529b615b49b780e911ae0212018c01328123be40ee855301d200c402f40598012004c06a80b12c0a2714074855100d2034416b405580260014b6e8f411dd202dc833404f8026001427d93371d9642fc8848f1103aa40e201fc0130151003e00480130a62022404a819d02bd) (q (ReplayFast.packedGroup 4 0x1e400280970166002c0c9818f02f2018c0218ec5141100560048013000e058c000816d002202e403c8005012e02cc0058193031e05e45da804300c605f427d84cb0d9606dc4f587650f12079c149800f1d8e098412b944f1ded003e0048013000e010c002800102da018c0b1801100f2025c059800b02fa13ec05c818f02f22ed40db87650f12132c0c981e70526003c3af927f00fe00d41219653002a3d2ca2781d6802b004c0048235000e003404d86030002058c0b6801100f206b49548097082e018c021825b298a3ac48cd839b02e9003e00981b70ec23224b288f5f172e3bea005c0130012131403180eb00164804089400bab92232c0f0818a800f004c0048001011e00140578007012a003c0058015001214ac09781551bea062c01280272cb604ea00ac01300120004002808f000e0254007812f0016002400980af0a5602c4059809b022e000cb2d81a1272e062c0298207044e08840b0804b238e00aca6d9655120e01f463780912911002e00481c50012004c0008007001e065408f808f013605a400580f70061002e0048013000a0004003800f032a047c04a812f011e026c0b4801708224cbc08181b9002a141400540178012004c0038001011e026c0b4800f002a065408f850515a62b1408c86930e02006200ac5190011) (ReplayFast.packedGroup 3 0x3000a002400080070022071491d8b168007026c000800900160044003801500260014006808f0a0202d40e3848b022a003c2f58b1d0afe141406393c52b1e025435087ab23f6519c18c800325fa55743008222802b004430e800680230004588400f8012002c009808f0a0202d4087813f003601ca003c00100c9001658f80018026001c00280010151002e009800480030024009800700020c2c1848089015d001e00980090002001c0b68163002202e403c8005012e02cc005818f02f22ed4021806302fa13ec00b81b7002a1d7c8068fc71e021d2c0078cce802f0024009800702c600040b680110172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30330 : (runProg 6 (evenMask 217) (s30330,get4 s30330 0) p30330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R (R Z7214 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z967,Z4618,Z967,Z967⟩,⟨Z1976,(R (R Z5560 u29 29) u93 93),Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z6382,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4142 u86 86),(R Z7464 u80 80),(R u68 Z165 68)⟩,⟨Z1178,(R (R (R Z5106 u29 29) u86 86) u93 93),Z1178,Z1178⟩,⟨Z2207,(R (R Z5718 u48 48) u103 103),Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4314 u29 29) u93 93),(R (R Z7659 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1417 u32 32),(R (R Z5296 u48 48) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u78 Z2389 78),(R Z5822 u48 48),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6835,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4486 u48 48),(R (R Z7829 u64 64) u128 128),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1805,Z5446,Z1805,Z1805⟩,⟨Z2667,Z6114,Z2667,Z2667⟩,⟨Z3531,(R (R Z7026 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R (R Z7291 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4650 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2046,(R (R Z5576 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u53 Z2822 53),Z6440,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4190 u90 90),(R (R Z7500 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R Z5158 u48 48) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2237,(R Z5738 u103 103),Z2237,Z2237⟩,⟨(R u57 Z3000 57),Z6673,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z464,Z4354,(R (R Z7704 u64 64) u128 128),Z464⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u79 Z2443 79),(R (R Z5852 u48 48) u126 126),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,(R (R Z6883 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4524 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u4 Z1838 4),(R Z5479 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,Z6182,Z2697,Z2697⟩,⟨Z3586,(R Z7075 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R (R Z7391 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z4688 u126 126),Z1082,Z1082⟩,⟨(R Z2079 u103 103),(R (R Z5661 u103 103) u126 126),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2897,Z6484,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z263 78),Z4236,(R (R Z7551 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1346,Z5221,Z1346,Z1346⟩,⟨Z2278,(R (R Z5770 u48 48) u106 106),Z2278,Z2278⟩,⟨(R u121 Z3038 121),(R Z6716 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4385 u29 29) u93 93),Z7730,(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),(R (R Z5388 u90 90) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z6942 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R Z4556 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R (R (R Z5525 u29 29) u48 48) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6246,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,Z7121,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3882,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z149 4)⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨Z2143,(R Z5687 u48 48),Z2143,Z2143⟩,⟨(R u57 Z2928 57),Z6524,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4274 u90 90) u106 106),(R (R Z7587 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1381,(R Z5260 u103 103),Z1381,Z1381⟩,⟨Z2323,Z5792,Z2323,Z2323⟩,⟨Z3094,(R (R Z6778 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z599,(R (R Z4409 u29 29) u93 93),Z7799,Z599⟩,⟨Z1744,(R Z5414 u90 90),Z1744,Z1744⟩,⟨Z2611,Z6036,Z2611,Z2611⟩,⟨Z3470,Z6980,Z3470,Z3470⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4585 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1945,(R (R (R Z5543 u29 29) u93 93) u106 106),Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R Z6326 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,Z7159,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,Z7229,(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z4624 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1986,(R (R (R Z5564 u29 29) u93 93) u126 126),Z1986,Z1986⟩,⟨(R u117 Z2785 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4158 u86 86),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 Z169 68)⟩,⟨Z1182,(R (R (R Z5111 u29 29) u86 86) u93 93),Z1182,Z1182⟩,⟨Z2214,(R (R Z5723 u103 103) u126 126),Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z6642,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4324,Z7669,(R u65 Z415 65)⟩,⟨(R u96 Z1425 96),(R Z5319 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2413,(R Z5830 u126 126),Z2413,Z2413⟩,⟨Z3211,Z6856,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4496,(R (R Z7836 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1816 u103 103),(R Z5455 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2677,Z6134,Z2677,Z2677⟩,⟨Z3548,(R (R Z7035 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z4665 u48 48) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2054 u48 48),(R (R Z5580 u29 29) u93 93),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2843 117),Z6450,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4200 u29 29) u93 93),(R (R Z7511 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R Z5171 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R Z5751 u103 103),Z2241,Z2241⟩,⟨(R u57 Z3010 57),(R (R Z6685 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4365,Z7712,Z493⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5356 u48 48) u90 90),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2482,(R Z5858 u126 126),Z2482,Z2482⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4532 u103 103),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u68 Z1854 68),(R Z5490 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z6206,Z2705,Z2705⟩,⟨Z3613,(R Z7079 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R Z7400 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,Z4694,Z1099,Z1099⟩,⟨Z2083,(R Z5667 u106 106),Z2083,Z2083⟩,⟨(R Z2906 u128 128),(R (R Z6491 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z302 u15 15),Z4242,Z7561,(R Z302 u15 15)⟩,⟨Z1353,(R (R Z5226 u29 29) u93 93),Z1353,Z1353⟩,⟨(R Z2290 u106 106),(R Z5775 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3050,(R (R Z6730 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4390 u29 29) u93 93),Z7772,(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R (R Z5399 u48 48) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z5982,Z2576,Z2576⟩,⟨Z3420,Z6953,Z3420,Z3420⟩⟩,⟨⟨Z859,(R (R Z4564 u48 48) u106 106),Z859,Z859⟩,⟨Z1924,(R (R (R Z5530 u29 29) u93 93) u126 126),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z6273,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R (R Z7127 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3906,(R Z7431 u80 80),(R u4 Z153 4)⟩,⟨Z1160,(R (R (R Z5059 u29 29) u86 86) u93 93),Z1160,Z1160⟩,⟨Z2154,Z5694,Z2154,Z2154⟩,⟨(R u121 Z2932 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4286 u48 48) u90 90),(R (R Z7617 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1389,(R Z5267 u103 103),Z1389,Z1389⟩,⟨Z2344,(R Z5798 u48 48),Z2344,Z2344⟩,⟨(R Z3101 u128 128),(R Z6789 u80 80),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z4414 u29 29) u93 93) u126 126),(R (R Z7807 u64 64) u128 128),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨(R Z1762 u106 106),(R (R (R Z5420 u29 29) u93 93) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6074,Z2635,Z2635⟩,⟨Z3475,Z6988,Z3475,Z3475⟩⟩,⟨⟨Z938,(R Z4594 u48 48),Z938,Z938⟩,⟨Z1954,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1954,Z1954⟩,⟨(R u117 Z2749 117),(R Z6338 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3726,Z7167,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,Z7261,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4632,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,(R (R (R Z5568 u29 29) u48 48) u93 93),Z2000,Z2000⟩,⟨(R u53 Z2808 53),Z6414,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4172 u86 86),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5130 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,(R Z5729 u103 103),Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z6654,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4330 u106 106),(R (R Z7677 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1430,(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),Z1430,Z1430⟩,⟨Z2428,(R Z5838 u48 48),Z2428,Z2428⟩,⟨Z3237,Z6865,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z744 79),(R Z4506 u126 126),(R (R Z7842 u64 64) u128 128),(R u79 Z744 79)⟩,⟨(R u4 Z1825 4),(R Z5464 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,Z6150,Z2684,Z2684⟩,⟨Z3566,(R (R Z7052 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z7339,(R u65 Z33 65)⟩,⟨Z1018,(R Z4672 u48 48),Z1018,Z1018⟩,⟨Z2068,(R (R (R Z5584 u29 29) u93 93) u126 126),Z2068,Z2068⟩,⟨Z2865,Z6469,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z219 65),(R Z4212 u103 103),(R (R Z7521 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1308,(R Z5186 u86 86),Z1308,Z1308⟩,⟨Z2258,(R Z5760 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3014 57),(R (R Z6697 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4374 u29 29) u93 93),Z7719,(R Z518 u15 15)⟩,⟨(R u79 Z1599 79),(R (R Z5372 u90 90) u103 103),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5862 u126 126),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4542 u103 103),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1862 68),Z5502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,Z6218,Z2710,Z2710⟩,⟨Z3637,Z7091,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R Z7407 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R Z4702 u126 126),Z1130,Z1130⟩,⟨(R u121 Z2121 121),(R Z5673 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2911 u128 128),Z6502,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),Z4249,(R (R Z7566 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1365,(R (R Z5232 u29 29) u93 93),Z1365,Z1365⟩,⟨(R Z2294 u106 106),(R (R Z5781 u106 106) u126 126),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3074 u64 64),Z6740,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4396 u29 29) u48 48) u93 93),Z7787,(R u4 Z566 4)⟩,⟨Z1723,(R Z5404 u90 90),Z1723,Z1723⟩,⟨Z2600,Z6006,Z2600,Z2600⟩,⟨Z3427,(R (R Z6958 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z877,(R Z4570 u106 106),Z877,Z877⟩,⟨Z1931,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1931,Z1931⟩,⟨(R u53 Z2736 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,Z7142,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3942,(R Z7438 u80 80),(R u4 Z157 4)⟩,⟨Z1165,(R Z5064 u86 86),Z1165,Z1165⟩,⟨Z2160,(R Z5700 u126 126),Z2160,Z2160⟩,⟨(R u121 Z2936 121),Z6582,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4297 u90 90),(R (R Z7631 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1393,(R Z5285 u48 48),Z1393,Z1393⟩,⟨Z2348,Z5810,Z2348,Z2348⟩,⟨Z3105,Z6802,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4418 u29 29) u93 93),(R (R Z7814 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1766,(R (R (R Z5424 u29 29) u48 48) u93 93),Z1766,Z1766⟩,⟨Z2658,Z6082,Z2658,Z2658⟩,⟨Z3495,Z7005,Z3495,Z3495⟩⟩,⟨⟨Z948,Z4604,Z948,Z948⟩,⟨Z1965,(R (R Z5551 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u53 Z2754 53),Z6350,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,Z7182,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R (R Z7277 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z4641 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2031,(R (R Z5572 u29 29) u93 93),Z2031,Z2031⟩,⟨(R u53 Z2818 53),Z6426,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4182 u86 86) u126 126),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z5137 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2225,(R (R Z5733 u48 48) u103 103),Z2225,Z2225⟩,⟨(R u57 Z2956 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,(R Z4344 u48 48),(R (R Z7686 u64 64) u128 128),Z440⟩,⟨Z1553,(R (R (R (R Z5333 u29 29) u48 48) u90 90) u93 93),Z1553,Z1553⟩,⟨(R u79 Z2434 79),(R Z5843 u48 48),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3261 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4516 u103 103) u106 106),(R (R Z7850 u64 64) u128 128),(R u79 Z748 79)⟩,⟨(R u4 Z1833 4),Z5473,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2692,(R (R Z6166 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3575,(R Z7068 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3833,Z7379,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2073,(R Z5654 u103 103),Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z6474,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4222,(R (R Z7538 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1312,(R (R Z5198 u90 90) u106 106),Z1312,Z1312⟩,⟨Z2273,(R (R Z5766 u106 106) u126 126),Z2273,Z2273⟩,⟨(R u121 Z3028 121),(R (R Z6706 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4380 u29 29) u93 93) u103 103),(R (R Z7726 u64 64) u128 128),(R u79 Z538 79)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5379 u90 90) u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2507,Z5867,Z2507,Z2507⟩,⟨Z3380,(R Z6932 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4548 u103 103) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R (R (R Z5521 u29 29) u93 93) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,(R (R Z6230 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3645,Z7112,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,(R Z7414 u80 80),(R u4 Z145 4)⟩,⟨Z1137,(R Z4713 u126 126),Z1137,Z1137⟩,⟨(R u121 Z2128 121),Z5681,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z6510,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R Z7577 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1373,Z5250,Z1373,Z1373⟩,⟨Z2318,(R Z5787 u106 106),Z2318,Z2318⟩,⟨Z3086,(R (R Z6747 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4402 u29 29) u93 93),(R (R Z7793 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1735,(R Z5409 u90 90),Z1735,Z1735⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3443,Z6969,Z3443,Z3443⟩⟩,⟨⟨Z888,(R Z4579 u106 106),Z888,Z888⟩,⟨Z1939,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1939,Z1939⟩,⟨(R u117 Z2740 117),(R Z6306 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3708,Z7152,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4126 u86 86) u90 90),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 Z161 68)⟩,⟨Z1174,(R Z5101 u86 86),Z1174,Z1174⟩,⟨Z2196,(R (R Z5708 u103 103) u106 106),Z2196,Z2196⟩,⟨(R u121 Z2940 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4305 u90 90) u126 126),Z7640,(R Z384 u80 80)⟩,⟨Z1403,(R Z5290 u126 126),Z1403,Z1403⟩,⟨Z2365,(R Z5817 u48 48),Z2365,Z2365⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6823,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4472 u103 103),(R (R Z7822 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1788,(R (R (R Z5429 u29 29) u93 93) u126 126),Z1788,Z1788⟩,⟨Z2662,(R (R Z6098 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3505,(R (R Z7015 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z958,(R Z4613 u126 126),Z958,Z958⟩,⟨Z1972,(R (R Z5556 u29 29) u93 93),Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z6370,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3739,(R Z7193 u80 80),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7220,(R u1 Z5 1)⟩,⟨Z968,Z4619,Z968,Z968⟩,⟨Z1982,(R (R Z5561 u29 29) u93 93),Z1982,Z1982⟩,⟨(R u53 Z2763 53),Z6386,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z4146 u86 86) u103 103),(R Z7466 u80 80),(R u68 Z166 68)⟩,⟨Z1179,(R (R (R Z5107 u29 29) u86 86) u93 93),Z1179,Z1179⟩,⟨Z2208,(R Z5719 u103 103),Z2208,Z2208⟩,⟨(R u121 Z2945 121),Z6630,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4316 u29 29) u93 93),Z7661,(R u1 Z396 1)⟩,⟨Z1418,Z5302,Z1418,Z1418⟩,⟨(R (R Z2395 u106 106) u126 126),Z5823,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6836,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4488 u48 48),Z7830,(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1813 u103 103),(R Z5447 u48 48),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,Z6118,Z2668,Z2668⟩,⟨Z3534,(R (R Z7030 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R (R Z7292 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4652 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2051 u48 48),(R (R Z5577 u29 29) u93 93),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2833 117),Z6442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4194,Z7505,(R u65 Z206 65)⟩,⟨Z1235,(R Z5161 u86 86),Z1235,Z1235⟩,⟨Z2238,(R (R Z5741 u103 103) u126 126),Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z6674,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4361 u126 126),Z7707,(R Z466 u14 14)⟩,⟨(R u96 Z1586 96),(R (R Z5352 u90 90) u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u79 Z2446 79),Z5853,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3337,(R Z6886 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4526 u48 48) u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u68 Z1848 68),Z5480,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,Z6184,Z2699,Z2699⟩,⟨Z3606,(R Z7076 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,(R (R Z7394 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z4689,Z1088,Z1088⟩,⟨(R Z2080 u103 103),(R Z5662 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2898,Z6486,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z269 78),Z4237,Z7553,(R u78 Z269 78)⟩,⟨Z1347,(R (R Z5223 u29 29) u93 93),Z1347,Z1347⟩,⟨Z2285,(R (R (R Z5772 u48 48) u106 106) u126 126),Z2285,Z2285⟩,⟨(R u121 Z3039 121),Z6719,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4386 u29 29) u93 93),(R (R Z7731 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R Z5389 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5970 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z6943 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z4558 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R (R Z5527 u29 29) u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6258,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,Z7122,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,(R Z7423 u80 80),(R u4 Z150 4)⟩,⟨Z1156,(R Z4729 u126 126),Z1156,Z1156⟩,⟨Z2147,(R Z5689 u48 48),Z2147,Z2147⟩,⟨(R u57 Z2929 57),Z6526,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4275 u90 90) u106 106),Z7601,(R u4 Z346 4)⟩,⟨Z1384,(R (R Z5261 u48 48) u103 103),Z1384,Z1384⟩,⟨Z2325,Z5793,Z2325,Z2325⟩,⟨Z3098,(R Z6781 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R (R Z4410 u29 29) u93 93),Z7801,(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1750,(R Z5416 u90 90),Z1750,Z1750⟩,⟨Z2613,(R Z6042 u80 80),Z2613,Z2613⟩,⟨Z3471,(R (R Z6981 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4586 u106 106),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1947,(R (R (R (R Z5544 u29 29) u48 48) u93 93) u106 106),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R Z6330 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3721,Z7160,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R (R Z7237 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4626,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1988,(R (R Z5565 u29 29) u93 93),Z1988,Z1988⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6400 u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4164 u48 48) u86 86),(R Z7475 u80 80),(R u68 Z170 68)⟩,⟨Z1186,(R (R (R Z5112 u29 29) u86 86) u93 93),Z1186,Z1186⟩,⟨Z2215,(R Z5724 u103 103),Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z6646,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4326 u103 103),Z7671,(R u65 Z418 65)⟩,⟨(R u96 Z1426 96),(R (R Z5320 u48 48) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2415,Z5831,Z2415,Z2415⟩,⟨(R Z3232 u64 64),Z6859,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4500,Z7837,(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1817 u103 103),(R Z5456 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2679,Z6142,Z2679,Z2679⟩,⟨Z3550,(R (R Z7036 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7313,(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z4666 u48 48) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u48 48),(R (R Z5581 u29 29) u93 93),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2845 117),Z6458,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,Z7513,(R u65 Z213 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5174 u48 48) u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,(R (R Z5752 u103 103) u126 126),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R (R Z6686 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4366,Z7714,(R Z514 u15 15)⟩,⟨(R u79 Z1596 79),(R Z5362 u90 90),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2485,Z5859,Z2485,Z2485⟩,⟨Z3353,Z6899,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),(R Z4534 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1857 68),(R Z5493 u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z6208,Z2706,Z2706⟩,⟨Z3620,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R Z7402 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),Z4696,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5669 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2907 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4245 u126 126),Z7562,(R Z303 u15 15)⟩,⟨Z1355,(R (R Z5227 u29 29) u93 93),Z1355,Z1355⟩,⟨(R Z2291 u106 106),(R Z5776 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z6732,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4391 u29 29) u93 93),(R (R Z7775 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1706,(R (R (R Z5401 u48 48) u90 90) u126 126),Z1706,Z1706⟩,⟨Z2581,Z5986,Z2581,Z2581⟩,⟨Z3422,Z6955,Z3422,Z3422⟩⟩,⟨⟨Z864,(R Z4566 u106 106),Z864,Z864⟩,⟨Z1925,(R (R Z5531 u29 29) u93 93),Z1925,Z1925⟩,⟨(R u53 Z2729 53),Z6274,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,Z7137,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3910 u90 90),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨Z1161,(R Z5061 u86 86),Z1161,Z1161⟩,⟨Z2155,Z5695,Z2155,Z2155⟩,⟨(R u121 Z2933 121),Z6572,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4290 u90 90),(R (R Z7622 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1390,(R Z5268 u106 106),Z1390,Z1390⟩,⟨Z2345,(R (R Z5800 u48 48) u126 126),Z2345,Z2345⟩,⟨Z3102,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R (R Z4415 u29 29) u93 93) u126 126),Z7808,(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5421 u29 29) u93 93) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,Z6076,Z2639,Z2639⟩,⟨Z3489,Z6989,Z3489,Z3489⟩⟩,⟨⟨Z940,Z4599,Z940,Z940⟩,⟨Z1961,(R (R (R Z5548 u29 29) u93 93) u106 106),Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R Z6342 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3727,(R (R Z7169 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R (R Z7264 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z4634,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2001,(R (R (R Z5569 u29 29) u48 48) u93 93),Z2001,Z2001⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4174 u86 86),(R Z7483 u80 80),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R (R Z5131 u48 48) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2221,(R (R Z5730 u103 103) u126 126),Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z6658,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4336,(R (R Z7681 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2430,(R Z5839 u48 48),Z2430,Z2430⟩,⟨(R Z3258 u128 128),(R (R Z6868 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4509,(R (R Z7845 u64 64) u128 128),(R u79 Z745 79)⟩,⟨(R u4 Z1827 4),(R Z5465 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2688,Z6154,Z2688,Z2688⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7342 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨Z2070,(R (R Z5585 u29 29) u93 93),Z2070,Z2070⟩,⟨Z2878,Z6470,Z2878,Z2878⟩⟩,⟨⟨Z225,(R Z4213 u106 106),Z7533,Z225⟩,⟨(R Z1309 u30 30),(R Z5189 u86 86),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R Z2264 u48 48),(R (R Z5761 u48 48) u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3015 57),(R (R Z6698 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4376 u29 29) u93 93),Z7720,(R u79 Z525 79)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5373 u90 90) u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5864 u126 126),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3372,(R (R Z6916 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4544 u103 103),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1863 68),Z5505,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z6222,Z2713,Z2713⟩,⟨Z3639,(R (R Z7094 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R Z7408 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z4704 u126 126),Z1132,Z1132⟩,⟨(R u121 Z2123 121),(R Z5678 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z6506,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4252,Z7567,(R u79 Z321 79)⟩,⟨Z1367,(R (R (R Z5233 u29 29) u93 93) u126 126),Z1367,Z1367⟩,⟨Z2295,(R Z5782 u106 106),Z2295,Z2295⟩,⟨(R Z3075 u64 64),Z6742,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4397 u29 29) u93 93),Z7788,(R u68 Z574 68)⟩,⟨Z1726,(R Z5405 u90 90),Z1726,Z1726⟩,⟨Z2601,Z6010,Z2601,Z2601⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩,⟨⟨Z882,(R Z4572 u106 106),Z882,Z882⟩,⟨Z1933,(R (R (R (R Z5535 u29 29) u48 48) u93 93) u103 103),Z1933,Z1933⟩,⟨(R u117 Z2737 117),(R Z6294 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,Z7143,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3966 u126 126),(R Z7439 u80 80),(R u4 Z158 4)⟩,⟨Z1167,(R Z5065 u86 86),Z1167,Z1167⟩,⟨Z2161,Z5701,Z2161,Z2161⟩,⟨(R u121 Z2937 121),Z6586,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4298 u90 90),(R (R Z7632 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1394,Z5286,Z1394,Z1394⟩,⟨Z2353,(R Z5814 u126 126),Z2353,Z2353⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6803,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4419 u29 29) u93 93),(R (R Z7816 u64 64) u128 128),(R u79 Z638 79)⟩,⟨Z1770,(R (R Z5426 u29 29) u93 93),Z1770,Z1770⟩,⟨Z2659,Z6090,Z2659,Z2659⟩,⟨Z3498,Z7007,Z3498,Z3498⟩⟩,⟨⟨Z950,Z4606,Z950,Z950⟩,⟨Z1966,(R (R (R Z5552 u29 29) u48 48) u93 93),Z1966,Z1966⟩,⟨(R u53 Z2755 53),Z6354,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,Z7184,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R (R Z7282 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z4642 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2033,(R (R Z5573 u29 29) u93 93),Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6430,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4184 u86 86) u126 126),Z7493,(R u1 Z181 1)⟩,⟨(R u96 Z1217 96),(R (R Z5147 u86 86) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2230,(R (R Z5734 u48 48) u103 103),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z450,Z4346,(R (R Z7687 u64 64) u128 128),Z450⟩,⟨Z1571,(R (R (R Z5336 u29 29) u90 90) u93 93),Z1571,Z1571⟩,⟨(R u79 Z2437 79),(R (R Z5845 u48 48) u126 126),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3263,Z6878,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z749 79),(R Z4518 u103 103),(R (R Z7851 u64 64) u128 128),(R u79 Z749 79)⟩,⟨(R u4 Z1834 4),(R Z5474 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R (R Z6168 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3577,(R Z7070 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R (R Z7382 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2076,(R Z5655 u103 103),Z2076,Z2076⟩,⟨Z2891,Z6477,Z2891,Z2891⟩⟩,⟨⟨Z251,Z4230,(R (R Z7545 u64 64) u128 128),Z251⟩,⟨(R Z1313 u30 30),(R Z5200 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2274,(R Z5767 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3029 121),(R (R Z6708 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z543,(R (R (R Z4381 u29 29) u93 93) u106 106),Z7727,Z543⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R (R Z5380 u90 90) u106 106) u126 126),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5868 u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z6934 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R Z4549 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1879 53),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2717,(R (R Z6232 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3651,Z7114,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3879,(R Z7416 u80 80),(R u4 Z146 4)⟩,⟨Z1139,(R Z4714 u126 126),Z1139,Z1139⟩,⟨(R Z2131 u106 106),Z5682,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z6514,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4266 u90 90),Z7582,(R u4 Z339 4)⟩,⟨Z1375,(R Z5251 u48 48),Z1375,Z1375⟩,⟨Z2319,(R (R Z5788 u106 106) u126 126),Z2319,Z2319⟩,⟨Z3088,Z6758,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4404 u29 29) u93 93),(R (R Z7795 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1736,(R (R Z5410 u90 90) u126 126),Z1736,Z1736⟩,⟨Z2608,(R (R Z6026 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3445,(R (R Z6970 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨Z894,(R Z4580 u106 106),Z894,Z894⟩,⟨Z1940,(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),Z1940,Z1940⟩,⟨(R u117 Z2741 117),(R Z6314 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,Z7154,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4130 u86 86),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u68 Z162 68)⟩,⟨Z1175,(R (R (R Z5103 u29 29) u86 86) u93 93),Z1175,Z1175⟩,⟨Z2198,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R Z4309 u90 90),Z7641,Z387⟩,⟨Z1409,(R Z5292 u48 48),Z1409,Z1409⟩,⟨Z2376,(R Z5818 u48 48),Z2376,Z2376⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6825,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4473 u106 106),(R (R Z7826 u64 64) u128 128),(R u78 Z685 78)⟩,⟨Z1789,(R (R Z5430 u29 29) u93 93),Z1789,Z1789⟩,⟨Z2663,(R (R Z6100 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3527,Z7018,Z3527,Z3527⟩⟩,⟨⟨Z961,(R Z4614 u126 126),Z961,Z961⟩,⟨Z1973,(R (R (R Z5557 u29 29) u93 93) u126 126),Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z6374,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3752,(R Z7198 u80 80),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,Z7223,(R u1 Z8 1)⟩,⟨Z969,Z4620,Z969,Z969⟩,⟨Z1984,(R (R Z5562 u29 29) u93 93),Z1984,Z1984⟩,⟨(R u117 Z2780 117),Z6390,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z4152 u86 86) u106 106),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 Z167 68)⟩,⟨Z1180,(R (R (R (R Z5108 u29 29) u48 48) u86 86) u93 93),Z1180,Z1180⟩,⟨Z2210,(R Z5721 u103 103),Z2210,Z2210⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),Z4321,Z7662,(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),Z5306,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨(R Z3183 u30 30),(R (R Z6838 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z696 78),Z4490,(R (R Z7831 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R Z1814 u103 103),(R Z5452 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z6122,Z2671,Z2671⟩,⟨Z3539,Z7031,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7295 u80 80),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z4656 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u48 48),(R (R Z5578 u29 29) u93 93),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2834 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4196,Z7506,(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R Z5164 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z5742 u103 103),Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z6678,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4362 u126 126),Z7708,(R u78 Z467 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5353 u90 90) u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2448 u103 103),(R Z5855 u126 126),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3341,Z6890,Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4528 u48 48) u103 103),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u68 Z1851 68),Z5483,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,Z6188,Z2703,Z2703⟩,⟨Z3608,(R Z7077 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R (R Z7397 u64 64) u128 128),Z88⟩,⟨(R Z1097 u30 30),Z4690,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2081 u103 103),(R (R Z5665 u48 48) u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2901,(R (R Z6489 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z277 u86 86),Z4238,Z7554,(R Z277 u86 86)⟩,⟨Z1349,(R (R (R Z5224 u29 29) u93 93) u103 103),Z1349,Z1349⟩,⟨Z2287,(R (R Z5773 u48 48) u106 106),Z2287,Z2287⟩,⟨(R u121 Z3040 121),Z6725,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4388 u29 29) u93 93),(R (R Z7732 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),(R (R Z5390 u48 48) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4562 u48 48) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R (R Z5528 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z6266,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,Z7123,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3884,(R Z7428 u80 80),(R u4 Z151 4)⟩,⟨Z1157,(R Z4730 u126 126),Z1157,Z1157⟩,⟨Z2149,(R (R Z5691 u48 48) u126 126),Z2149,Z2149⟩,⟨(R u121 Z2930 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4278 u90 90),(R (R Z7604 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1387,(R Z5263 u103 103),Z1387,Z1387⟩,⟨Z2336,(R Z5794 u126 126),Z2336,Z2336⟩,⟨(R Z3099 u128 128),(R Z6785 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4412 u29 29) u93 93),(R (R Z7802 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),(R (R Z5417 u90 90) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z6046,Z2623,Z2623⟩,⟨Z3472,Z6985,Z3472,Z3472⟩⟩,⟨⟨Z917,Z4590,Z917,Z917⟩,⟨Z1948,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R Z6334 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3722,(R (R Z7162 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7244,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z4628,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,(R (R (R Z5566 u29 29) u48 48) u93 93),Z1995,Z1995⟩,⟨Z2806,Z6402,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z171 68),(R Z4166 u86 86),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u68 Z171 68)⟩,⟨Z1189,(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),Z1189,Z1189⟩,⟨Z2216,(R (R Z5725 u48 48) u103 103),Z2216,Z2216⟩,⟨(R u57 Z2950 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4328 u103 103),(R (R Z7672 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),(R Z5326 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2418,Z5836,Z2418,Z2418⟩,⟨(R Z3233 u64 64),Z6860,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R (R Z7839 u64 64) u128 128),(R u79 Z742 79)⟩,⟨Z1818,(R (R Z5457 u48 48) u103 103),Z1818,Z1818⟩,⟨Z2680,Z6145,Z2680,Z2680⟩,⟨Z3563,(R Z7038 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7319 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z4668 u48 48) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u48 48),(R (R (R Z5582 u29 29) u93 93) u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2847 117),Z6462,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4208,Z7516,(R u65 Z214 65)⟩,⟨Z1291,(R (R (R Z5176 u48 48) u86 86) u126 126),Z1291,Z1291⟩,⟨Z2245,(R Z5757 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3012 57),(R (R Z6688 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4367,Z7715,(R Z515 u15 15)⟩,⟨Z1597,(R (R Z5364 u90 90) u103 103),Z1597,Z1597⟩,⟨Z2491,(R Z5860 u126 126),Z2491,Z2491⟩,⟨Z3355,(R (R Z6900 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4536 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1859 68),Z5494,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z6210,Z2707,Z2707⟩,⟨Z3633,Z7087,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R Z7404 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u30 30),Z4698,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5670 u106 106) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u128 128),Z6498,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z304,(R Z4246 u126 126),(R (R Z7563 u64 64) u128 128),Z304⟩,⟨Z1358,(R (R (R Z5228 u29 29) u48 48) u93 93),Z1358,Z1358⟩,⟨(R Z2292 u106 106),(R Z5779 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,(R Z6733 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4392 u29 29) u93 93),(R (R Z7781 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1712,(R (R Z5402 u48 48) u90 90),Z1712,Z1712⟩,⟨Z2582,Z5996,Z2582,Z2582⟩,⟨Z3424,Z6956,Z3424,Z3424⟩⟩,⟨⟨Z869,(R Z4567 u106 106),Z869,Z869⟩,⟨Z1928,(R (R (R (R Z5532 u29 29) u93 93) u103 103) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2731 53),Z6278,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3689,Z7140,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3914,(R Z7435 u80 80),(R u4 Z155 4)⟩,⟨Z1162,(R (R Z5062 u86 86) u103 103),Z1162,Z1162⟩,⟨Z2157,Z5698,Z2157,Z2157⟩,⟨(R u121 Z2934 121),Z6574,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4291 u90 90),(R (R Z7626 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1391,(R (R Z5270 u48 48) u106 106),Z1391,Z1391⟩,⟨Z2346,(R Z5801 u48 48),Z2346,Z2346⟩,⟨(R Z3103 u128 128),Z6798,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R (R Z4416 u29 29) u93 93) u126 126),(R (R Z7811 u64 64) u128 128),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1764 u106 106),(R (R Z5422 u29 29) u93 93),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2647,Z6077,Z2647,Z2647⟩,⟨Z3491,Z6990,Z3491,Z3491⟩⟩,⟨⟨Z941,Z4600,Z941,Z941⟩,⟨Z1963,(R (R (R (R Z5549 u29 29) u93 93) u106 106) u126 126),Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,(R (R Z7171 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7271 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4638,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2003,(R (R (R (R Z5570 u29 29) u48 48) u93 93) u126 126),Z2003,Z2003⟩,⟨(R u53 Z2810 53),Z6424,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z175,(R Z4178 u86 86),(R (R (R Z7485 u64 64) u80 80) u128 128),Z175⟩,⟨(R Z1208 u32 32),(R Z5134 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2222,(R Z5731 u103 103),Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z6666,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4338,Z7682,(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u79 Z2431 79),(R (R Z5841 u48 48) u126 126),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3259 u128 128),Z6871,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4510,(R (R Z7847 u64 64) u128 128),(R u79 Z746 79)⟩,⟨(R u4 Z1828 4),(R (R Z5471 u106 106) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,Z6158,Z2689,Z2689⟩,⟨Z3569,Z7062,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,Z7347,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4676,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2071,(R (R (R Z5586 u29 29) u93 93) u126 126),Z2071,Z2071⟩,⟨(R Z2880 u64 64),Z6471,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,(R Z4216 u106 106),Z7535,Z228⟩,⟨(R Z1310 u30 30),(R (R Z5192 u86 86) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2267 u48 48),(R Z5762 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3026 121),(R (R Z6700 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4377 u29 29) u93 93) u103 103),(R (R Z7722 u64 64) u128 128),(R u79 Z526 79)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5375 u48 48) u90 90) u106 106),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5865,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4545 u103 103) u126 126),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u68 Z1864 68),Z5507,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,Z6224,Z2714,Z2714⟩,⟨Z3641,Z7101,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z4706,Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z5679,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6508,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4254 u90 90),Z7574,(R Z330 u103 103)⟩,⟨Z1369,(R (R Z5234 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2299,(R Z5783 u106 106),Z2299,Z2299⟩,⟨Z3076,Z6744,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4398 u29 29) u93 93),(R (R Z7790 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1729,(R Z5407 u90 90),Z1729,Z1729⟩,⟨Z2602,Z6014,Z2602,Z2602⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩,⟨⟨Z885,(R Z4574 u106 106),Z885,Z885⟩,⟨Z1935,(R (R (R Z5537 u29 29) u93 93) u103 103),Z1935,Z1935⟩,⟨(R u117 Z2738 117),(R Z6298 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,Z7148,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3970,(R Z7440 u80 80),(R u68 Z159 68)⟩,⟨Z1169,(R (R Z5087 u86 86) u90 90),Z1169,Z1169⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6588,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4302 u90 90),Z7637,(R u68 Z373 68)⟩,⟨Z1396,Z5287,Z1396,Z1396⟩,⟨Z2354,Z5815,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6812,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4420 u29 29) u93 93),(R (R Z7817 u64 64) u128 128),(R u79 Z640 79)⟩,⟨Z1782,(R (R Z5427 u29 29) u93 93),Z1782,Z1782⟩,⟨Z2660,Z6092,Z2660,Z2660⟩,⟨Z3501,(R (R Z7008 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z954,Z4608,Z954,Z954⟩,⟨Z1968,(R (R Z5554 u29 29) u93 93),Z1968,Z1968⟩,⟨(R u53 Z2756 53),Z6358,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,(R (R Z7187 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7286 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z4645,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2036,(R (R Z5574 u29 29) u93 93),Z2036,Z2036⟩,⟨(R u53 Z2820 53),Z6434,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4185 u86 86),Z7494,(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R Z5148 u86 86) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2235,(R (R (R Z5736 u48 48) u103 103) u126 126),Z2235,Z2235⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z6671 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4352,Z7701,(R Z461 u14 14)⟩,⟨(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z5337 u29 29) u90 90) u93 93),(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨Z2439,(R (R Z5848 u48 48) u126 126),Z2439,Z2439⟩,⟨Z3317,(R (R Z6880 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4520 u103 103),(R (R Z7852 u64 64) u128 128),(R u79 Z750 79)⟩,⟨(R u4 Z1836 4),Z5476,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,(R Z6174 u80 80),Z2694,Z2694⟩,⟨Z3583,(R Z7071 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R (R Z7387 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4685 u126 126),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2077 u103 103),(R Z5657 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2892,Z6478,Z2892,Z2892⟩⟩,⟨⟨(R Z254 u14 14),Z4232,Z7546,(R Z254 u14 14)⟩,⟨Z1341,(R (R Z5201 u48 48) u90 90),Z1341,Z1341⟩,⟨Z2275,(R (R Z5768 u48 48) u106 106),Z2275,Z2275⟩,⟨(R u121 Z3036 121),(R (R Z6710 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R (R (R Z4382 u29 29) u93 93) u106 106),Z7728,Z546⟩,⟨Z1659,(R (R Z5381 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5869 u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z6935 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4550 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1885 53),(R (R Z5523 u29 29) u93 93),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,(R Z6234 u80 80),Z2718,Z2718⟩,⟨Z3671,(R (R Z7117 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R Z7419 u80 80),(R u4 Z147 4)⟩,⟨Z1143,Z4717,Z1143,Z1143⟩,⟨Z2138,Z5684,Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z6518,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4270 u90 90) u103 103),Z7584,(R u4 Z340 4)⟩,⟨Z1376,(R Z5256 u126 126),Z1376,Z1376⟩,⟨Z2320,(R Z5789 u48 48),Z2320,Z2320⟩,⟨Z3092,(R (R Z6763 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4406 u29 29) u93 93),(R (R Z7796 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1738,(R Z5411 u90 90),Z1738,Z1738⟩,⟨Z2609,(R (R Z6028 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3446,Z6976,Z3446,Z3446⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4581 u106 106) u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1942,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6318 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,Z7156,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4133 u29 29) u86 86) u93 93),(R Z7461 u80 80),(R u68 Z163 68)⟩,⟨Z1176,(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),Z1176,Z1176⟩,⟨Z2202,(R (R (R Z5715 u103 103) u106 106) u126 126),Z2202,Z2202⟩,⟨(R u121 Z2942 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),(R (R Z7642 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1410,(R Z5293 u48 48),Z1410,Z1410⟩,⟨(R u78 Z2378 78),(R Z5819 u48 48),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3179 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4478,Z7827,(R u94 (R u78 Z686 78) 94)⟩,⟨Z1790,(R Z5443 u103 103),Z1790,Z1790⟩,⟨Z2665,Z6106,Z2665,Z2665⟩,⟨Z3528,(R (R Z7021 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z964,(R Z4616 u126 126),Z964,Z964⟩,⟨Z1974,(R (R Z5558 u29 29) u93 93),Z1974,Z1974⟩,⟨(R u53 Z2760 53),Z6377,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3756,(R Z7199 u80 80),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R (R Z7226 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z970,(R Z4622 u48 48),Z970,Z970⟩,⟨Z1985,(R (R Z5563 u29 29) u93 93),Z1985,Z1985⟩,⟨(R u117 Z2782 117),Z6394,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4154 u86 86),(R Z7472 u80 80),(R u68 Z168 68)⟩,⟨Z1181,(R (R (R Z5109 u29 29) u86 86) u93 93),Z1181,Z1181⟩,⟨Z2212,(R Z5722 u103 103),Z2212,Z2212⟩,⟨(R u57 Z2947 57),Z6638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4322,(R (R Z7666 u64 64) u128 128),(R u1 Z401 1)⟩,⟨(R Z1420 u32 32),Z5309,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,Z5829,Z2412,Z2412⟩,⟨(R (R Z3184 u30 30) u64 64),Z6850,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4494,(R (R Z7832 u64 64) u128 128),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1815,Z5453,Z1815,Z1815⟩,⟨Z2673,Z6126,Z2673,Z2673⟩,⟨Z3546,(R (R Z7033 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R Z7296 u80 80),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4658 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2053,(R (R (R Z5579 u29 29) u93 93) u126 126),Z2053,Z2053⟩,⟨(R u117 Z2836 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4198 u29 29) u93 93),Z7508,(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R (R Z5165 u48 48) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R Z5746 u103 103),Z2240,Z2240⟩,⟨(R u57 Z3003 57),Z6682,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4364 u126 126),(R (R Z7711 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1588 96),(R Z5355 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2481,Z5856,Z2481,Z2481⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4530 u103 103),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u68 Z1853 68),(R Z5486 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z6190,Z2704,Z2704⟩,⟨Z3609,(R Z7078 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R Z7399 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z4692,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2082,(R Z5666 u106 106),Z2082,Z2082⟩,⟨Z2904,(R (R Z6490 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z281,Z4240,(R (R Z7556 u64 64) u128 128),Z281⟩,⟨Z1352,(R (R (R Z5225 u29 29) u93 93) u106 106),Z1352,Z1352⟩,⟨(R Z2289 u106 106),(R Z5774 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3041 121),Z6727,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4389 u29 29) u93 93),Z7771,(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R (R Z5398 u48 48) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5978,Z2560,Z2560⟩,⟨Z3418,Z6952,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4563 u48 48) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),(R (R Z5529 u29 29) u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z6270,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,Z7124,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R Z7430 u80 80),(R u4 Z152 4)⟩,⟨Z1158,(R Z4732 u126 126),Z1158,Z1158⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨(R u121 Z2931 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4282 u90 90),Z7614,(R u4 Z351 4)⟩,⟨Z1388,(R (R Z5266 u103 103) u126 126),Z1388,Z1388⟩,⟨Z2342,Z5795,Z2342,Z2342⟩,⟨(R Z3100 u128 128),(R Z6787 u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u29 29),(R (R (R Z4413 u29 29) u93 93) u126 126),Z7805,(R (R (R Z622 u14 14) u15 15) u29 29)⟩,⟨Z1761,(R (R Z5419 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2634,Z6052,Z2634,Z2634⟩,⟨Z3473,Z6986,Z3473,Z3473⟩⟩,⟨⟨Z935,Z4592,Z935,Z935⟩,⟨Z1949,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2748 117),(R Z6337 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3725,(R (R Z7166 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R (R Z7247 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4630,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,(R (R (R Z5567 u29 29) u48 48) u93 93),Z1998,Z1998⟩,⟨(R u53 Z2807 53),Z6406,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4170 u86 86),(R Z7479 u80 80),(R u68 Z172 68)⟩,⟨Z1195,(R (R (R Z5114 u29 29) u86 86) u93 93),Z1195,Z1195⟩,⟨Z2219,(R Z5728 u103 103),Z2219,Z2219⟩,⟨(R u57 Z2951 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4329 u106 106),Z7674,(R u65 Z422 65)⟩,⟨Z1429,(R (R (R Z5328 u29 29) u90 90) u93 93),Z1429,Z1429⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5837 u126 126),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3234 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4505 u126 126),(R (R Z7841 u64 64) u128 128),(R u79 Z743 79)⟩,⟨(R u4 Z1822 4),(R Z5460 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,Z6146,Z2683,Z2683⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7328,(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4670 u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2067,(R (R Z5583 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2859,Z6468,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z218 65),(R Z4210 u103 103),Z7518,(R u65 Z218 65)⟩,⟨Z1302,(R (R Z5185 u86 86) u126 126),Z1302,Z1302⟩,⟨Z2256,(R (R Z5759 u106 106) u126 126),Z2256,Z2256⟩,⟨(R u57 Z3013 57),Z6694,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z4368,(R (R Z7717 u64 64) u128 128),Z517⟩,⟨(R u79 Z1598 79),(R (R (R Z5366 u48 48) u90 90) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2502 u80 80),Z5861,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4538 u103 103),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1860 68),Z5498,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,Z6214,Z2709,Z2709⟩,⟨Z3635,Z7089,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R Z7405 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5671 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),Z6501,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4248 u126 126),(R (R Z7565 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1363,(R (R Z5231 u29 29) u93 93),Z1363,Z1363⟩,⟨Z2293,(R Z5780 u106 106),Z2293,Z2293⟩,⟨(R Z3073 u64 64),Z6734,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4394 u29 29) u48 48) u93 93),(R (R Z7786 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1720,(R Z5403 u90 90),Z1720,Z1720⟩,⟨Z2585,Z6002,Z2585,Z2585⟩,⟨Z3425,Z6957,Z3425,Z3425⟩⟩,⟨⟨Z875,(R Z4568 u106 106),Z875,Z875⟩,⟨Z1929,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1929,Z1929⟩,⟨(R u53 Z2735 53),Z6286,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,Z7141,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3934 u106 106),(R Z7437 u80 80),(R u4 Z156 4)⟩,⟨Z1163,(R (R Z5063 u86 86) u106 106),Z1163,Z1163⟩,⟨Z2159,Z5699,Z2159,Z2159⟩,⟨(R u121 Z2935 121),Z6577,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4294 u90 90),(R (R Z7629 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1392,Z5284,Z1392,Z1392⟩,⟨Z2347,(R Z5805 u126 126),Z2347,Z2347⟩,⟨(R Z3104 u128 128),Z6800,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4417 u29 29) u93 93),Z7812,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1765,(R (R Z5423 u29 29) u93 93),Z1765,Z1765⟩,⟨Z2649,Z6078,Z2649,Z2649⟩,⟨Z3493,(R (R Z6991 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z942,Z4602,Z942,Z942⟩,⟨Z1964,(R (R (R Z5550 u29 29) u93 93) u106 106),Z1964,Z1964⟩,⟨(R u117 Z2752 117),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3732,(R (R Z7172 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7274,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4640,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2030,(R (R (R Z5571 u29 29) u48 48) u93 93),Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6425,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4181 u86 86) u126 126),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5136 u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2224,(R (R Z5732 u48 48) u103 103),Z2224,Z2224⟩,⟨(R u57 Z2955 57),Z6668,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,Z4340,(R (R Z7684 u64 64) u128 128),Z436⟩,⟨(R Z1444 u90 90),(R (R (R Z5332 u29 29) u90 90) u93 93),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2433,(R Z5842 u48 48),Z2433,Z2433⟩,⟨(R Z3260 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4514 u103 103) u106 106),Z7849,(R u79 Z747 79)⟩,⟨(R u4 Z1831 4),(R Z5472 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩,⟨Z3574,(R (R Z7067 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3832,Z7349,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),Z4680,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2072,(R (R Z5653 u103 103) u106 106),Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z6472,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4220,Z7537,(R Z249 u14 14)⟩,⟨(R Z1311 u30 30),(R (R (R Z5194 u29 29) u90 90) u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2268 u48 48),(R Z5763 u106 106),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3027 121),(R (R Z6705 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4378 u29 29) u93 93) u103 103),Z7723,(R u79 Z532 79)⟩,⟨(R u96 Z1637 96),(R (R Z5376 u90 90) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5866 u126 126),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3375,(R (R Z6931 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4546 u103 103) u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1871,(R Z5508 u126 126),Z1871,Z1871⟩,⟨Z2715,Z6226,Z2715,Z2715⟩,⟨Z3642,(R (R Z7106 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3877,(R Z7412 u80 80),(R u4 Z144 4)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R Z5680 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z6509,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,(R (R (R Z4257 u29 29) u90 90) u93 93),Z7576,Z334⟩,⟨Z1372,(R Z5247 u103 103),Z1372,Z1372⟩,⟨Z2316,(R (R Z5786 u106 106) u126 126),Z2316,Z2316⟩,⟨(R Z3078 u64 64),Z6745,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4400 u29 29) u93 93),Z7791,(R u68 Z581 68)⟩,⟨Z1734,(R Z5408 u90 90),Z1734,Z1734⟩,⟨Z2606,Z6018,Z2606,Z2606⟩,⟨Z3441,Z6967,Z3441,Z3441⟩⟩,⟨⟨Z887,(R Z4576 u106 106),Z887,Z887⟩,⟨Z1937,(R (R (R Z5538 u29 29) u93 93) u103 103),Z1937,Z1937⟩,⟨(R u117 Z2739 117),(R Z6302 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3707,(R (R Z7151 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4122 u86 86),(R Z7441 u80 80),(R u68 Z160 68)⟩,⟨Z1172,(R (R (R Z5088 u29 29) u86 86) u93 93),Z1172,Z1172⟩,⟨Z2194,(R Z5707 u126 126),Z2194,Z2194⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4303 u90 90),Z7639,(R u68 Z379 68)⟩,⟨Z1398,Z5289,Z1398,Z1398⟩,⟨Z2356,(R Z5816 u126 126),Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6814,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4470 u103 103),Z7819,(R u78 Z683 78)⟩,⟨Z1787,(R (R Z5428 u29 29) u93 93),Z1787,Z1787⟩,⟨Z2661,Z6094,Z2661,Z2661⟩,⟨Z3503,Z7010,Z3503,Z3503⟩⟩,⟨⟨Z956,Z4610,Z956,Z956⟩,⟨Z1971,(R (R Z5555 u29 29) u93 93),Z1971,Z1971⟩,⟨(R u53 Z2757 53),Z6366,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3738,(R Z7191 u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R (R Z7289 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2042,(R (R (R Z5575 u29 29) u93 93) u126 126),Z2042,Z2042⟩,⟨(R u53 Z2821 53),Z6438,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4186 u86 86),Z7499,(R u1 Z192 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z5150 u48 48) u86 86) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,(R (R Z5737 u48 48) u103 103),Z2236,Z2236⟩,⟨Z2999,(R (R Z6672 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z462 u14 14),Z4353,Z7703,(R Z462 u14 14)⟩,⟨(R u96 Z1584 96),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u79 Z2440 79),(R Z5849 u48 48),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3323,(R (R Z6882 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),(R Z4522 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1837 4),Z5477,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,Z6178,Z2696,Z2696⟩,⟨Z3585,(R Z7073 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,Z7388,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z4686 u126 126),Z1079,Z1079⟩,⟨(R Z2078 u103 103),(R Z5658 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2895,Z6482,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z256 78),Z4234,Z7548,(R u78 Z256 78)⟩,⟨Z1343,(R (R Z5208 u29 29) u93 93),Z1343,Z1343⟩,⟨Z2276,(R (R Z5769 u48 48) u106 106),Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R (R Z6712 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4384 u29 29) u93 93) u106 106),(R (R Z7729 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R (R Z5383 u48 48) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5872 u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z6940 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R Z4554 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R (R Z5524 u29 29) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6238,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,Z7120,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3881,(R Z7420 u80 80),(R u4 Z148 4)⟩,⟨Z1146,Z4718,Z1146,Z1146⟩,⟨Z2140,Z5686,Z2140,Z2140⟩,⟨(R u57 Z2927 57),Z6522,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4273 u90 90) u106 106),Z7586,(R u4 Z341 4)⟩,⟨Z1377,(R Z5259 u103 103),Z1377,Z1377⟩,⟨Z2322,Z5790,Z2322,Z2322⟩,⟨Z3093,Z6773,Z3093,Z3093⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4408 u29 29) u93 93),Z7797,(R Z595 u80 80)⟩,⟨Z1741,(R Z5412 u90 90),Z1741,Z1741⟩,⟨Z2610,Z6030,Z2610,Z2610⟩,⟨Z3469,Z6978,Z3469,Z3469⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4582 u106 106) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1943,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1943,Z1943⟩,⟨(R u117 Z2743 117),(R Z6322 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3718,(R (R Z7157 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4134 u29 29) u86 86) u93 93),(R Z7462 u80 80),(R u68 Z164 68)⟩,⟨Z1177,(R (R (R (R Z5105 u29 29) u86 86) u93 93) u106 106),Z1177,Z1177⟩,⟨Z2204,(R (R Z5716 u103 103) u106 106),Z2204,Z2204⟩,⟨(R u121 Z2943 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u90 90),Z7656,(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R Z5294 u48 48),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2383 78),(R (R Z5821 u48 48) u126 126),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6833,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4480,Z7828,(R u78 Z687 78)⟩,⟨Z1799,(R Z5444 u106 106),Z1799,Z1799⟩,⟨Z2666,(R Z6110 u80 80),Z2666,Z2666⟩,⟨Z3530,Z7023,Z3530,Z3530⟩⟩,⟨⟨Z966,Z4617,Z966,Z966⟩,⟨Z1975,(R (R (R Z5559 u29 29) u48 48) u93 93),Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z6378,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30330 ok30330)
