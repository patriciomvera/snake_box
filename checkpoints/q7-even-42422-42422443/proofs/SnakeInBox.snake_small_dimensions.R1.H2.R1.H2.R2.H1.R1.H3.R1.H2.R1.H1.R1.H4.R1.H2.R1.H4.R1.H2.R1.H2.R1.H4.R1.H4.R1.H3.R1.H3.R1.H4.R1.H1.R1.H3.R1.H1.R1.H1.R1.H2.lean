import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32438 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 90117) (lf 90117)) (node (lf 158333969637400) (lf 9150503889449974857772) (lf 158333969637400) (lf 158333969637400)) (node (lf 105015911309471) (lf 1022413881966198798) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245034143) (lf 882786896999645204) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 2885787659) (lf 3506533) (lf 2885787659) (lf 2885787659)) (node (lf 12416524453) (lf 9371864823832450269238) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 1022407285701640218) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 8191246184813662093372) (lf 811083) (lf 811083))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1144030862041055296) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 1130517866820010022) (lf 114912858267791) (lf 114912858267791)) (lf 7852564565)) (node (node (lf 1270046982567772170) (lf 1135033558995271782) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524816023605) (lf 125358687682646) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151174) (lf 1022431477776384068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 7600878312461798129716) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592313) (lf 1130525561790906382) (lf 4362592313) (lf 4362592313)) (node (lf 811043) (lf 6936768493214165762080) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3391859) (lf 11610988683) (lf 11610988683)) (node (lf 1532075) (lf 8486529194683838267446) (lf 1532075) (lf 1532075)) (node (lf 7047094345) (lf 1022408385615937568) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 1044957166320730204) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981059645083369476) (lf 117656804573248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286613) (lf 1144040757645852736) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010118275088) (lf 124806381666352) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121032761)) (node (node (lf 120407194820747) (lf 1294400) (lf 120407194820747) (lf 120407194820747)) (node (lf 1116994424628641944) (lf 136354743648356) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 48934106603593) (lf 1044959921408114758) (lf 48934106603593) (lf 48934106603593)) (lf 3326223))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 8412643138097551884340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1022431474555158548) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 7231970443788607258660) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13892722831) (lf 3359103) (lf 13892722831) (lf 13892722831)) (node (lf 8707709976289488486564) (lf 9371873833230728282170) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 1022435873407041568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523735143)) (node (node (lf 100615985488019) (lf 1144026463994478599) (lf 100615985488019) (lf 100615985488019)) (node (lf 846776247694688404) (lf 9372062994310682837068) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14295916691) (lf 101161714286648) (lf 14295916691) (lf 14295916691)) (lf 2056411)) (node (node (lf 103364831690892) (lf 15302115428) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150619963546) (lf 1130481581190922252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52233044189211) (lf 127558583386204) (lf 52233044189211) (lf 52233044189211)) (lf 3178785))) (node (node (node (lf 598041) (lf 3342681) (lf 598041) (lf 598041)) (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 125908377182403) (lf 1130506870629826582) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757367775272) (lf 7305766438277950718008) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731956877) (lf 810742494416699399) (lf 9731956877) (lf 9731956877)) (node (lf 104465417158798) (lf 9298194943326812946490) (lf 104465417158798) (lf 104465417158798)) (node (lf 936861435992506508) (lf 1022431475628900388) (lf 936861435992506508) (lf 936861435992506508)) (lf 811059)) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091735) (lf 117661971955796) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 103360737542204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114808510)) (node (node (lf 105014032031887) (lf 8043591158634331406380) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1130517865075179532) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 855760901188861964) (lf 68725718605909) (lf 68725718605909)) (lf 3375405)))) (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 10805829785) (lf 116559775957036) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 1022420479036063758) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579551) (lf 828744800982728726) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 9371873831031705026614) (lf 15637881001) (lf 15637881001)) (node (lf 1035941177349128326) (lf 1022418280818081818) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133264657432618) (lf 999902477678247996) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 927841587856785462) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1144031961552699456) (lf 12282405043) (lf 12282405043)) (node (lf 999913480378728646) (lf 1022439172344627238) (lf 999913480378728646) (lf 999913480378728646)) (lf 8121147479)) (node (node (lf 10671579283) (lf 1144052852273938439) (lf 10671579283) (lf 10671579283)) (node (lf 94300641436780481776779288) (lf 9150611998930776129622) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 119311441748119) (lf 124807723843652) (lf 119311441748119) (lf 119311441748119)) (lf 3326217))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 9371765743541136310324) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010417) (lf 1022405086275698708) (lf 35738222010417) (lf 35738222010417)) (node (lf 1859747) (lf 828750298540867616) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3539315) (lf 13758505101) (lf 13758505101)) (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1022418281220735008) (lf 6107537483) (lf 6107537483)) (lf 8389500973)) (node (node (lf 12147957909) (lf 524295) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 116561923440716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199888) (lf 1044959919931719728) (lf 114912791199888) (lf 114912791199888)) (lf 16712007896)) (node (node (lf 10805797005) (lf 13691502668) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487979) (lf 139653412798566) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900403601495457816) (lf 1022439175163199568) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277077))) (node (node (node (lf 188423) (lf 3293521) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9371873829932193398836) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 124804502618132) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 882795693092667428) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 8043744288718243676218) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 1022439171941974048) (lf 51132727140365) (lf 51132727140365)) (lf 15906709681)) (node (node (lf 6715326495144419672198) (lf 1035941173053407310) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930775) (lf 8412679181188222074958) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1130525564609478712) (lf 14698569923) (lf 14698569923)) (lf 8389566525)) (node (node (lf 88521357615247) (lf 17046945918) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 1022405085738827788) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961290) (lf 7674485122781442850828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293473))) (node (node (node (lf 1253511) (lf 3473755) (lf 1253511) (lf 1253511)) (node (lf 7046766631) (lf 9298194940028278063156) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276495052932) (lf 1130512368188047382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915945) (lf 7674728341350577111096) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715085) (lf 94567060209708) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132547092496) (lf 981896874993221696) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062963875027648652) (lf 137999715893284) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056403)) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552530086) (lf 9298140914424935563348) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 118761551708308) (lf 1130531062436134972) (lf 118761551708308) (lf 118761551708308)) (lf 8523817025)) (node (node (lf 122606218043535) (lf 9371756731943835041836) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 1022439170599796748) (lf 12685058221) (lf 12685058221)) (node (lf 1567320846287667276) (lf 7674566188674247294990) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 9371909854331165917228) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325151) (lf 1022425976594284558) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530088606) (lf 8191201127926667378710) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 936853182272372798) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 15301640256) (lf 12550856883) (lf 12550856883)) (node (lf 999912930287337614) (lf 1022421580829409328) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523800631)) (node (node (lf 12550627475) (lf 1144013272002838580) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 9372081014206750490710) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211661586583) (lf 1022431477910601798) (lf 118211661586583) (lf 118211661586583)) (lf 3260685))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 1022413882368851988) (lf 4362575921) (lf 4362575921)) (node (lf 57731139018789) (lf 855771896305139744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1215980696489771014) (lf 3219847) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538124849165) (lf 1035930175722225722) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 1022421579755667488) (lf 13758980291) (lf 13758980291)) (lf 1941709)) (node (node (lf 7822230218758660702340) (lf 138547525812288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447603) (lf 119860458373196) (lf 103916265447603) (lf 103916265447603)) (node (lf 5704933443) (lf 1130507972423172152) (lf 5704933443) (lf 5704933443)) (lf 136904768684216)) (node (node (lf 12684845197) (lf 1035941174596911182) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 9150621013826612281444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043093) (lf 124809066020952) (lf 136903762043093) (lf 136903762043093)) (lf 3211543))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 10847144912192706764806) (lf 9298113875234985246772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 55531042054213) (lf 1022401787874983958) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558852821158) (lf 8191210143922015158310) (lf 127558852821158) (lf 127558852821158))) (node (node (lf 3288473615) (lf 125353251864583) (lf 3288473615) (lf 3288473615)) (node (lf 12819243175) (lf 9298140900131284402234) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947084) (lf 1022413883442593828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15839592624)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 9298140911126400680014) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 1022424880169648188) (lf 51132995625029) (lf 51132995625029)) (lf 114852565098911132447113276)) (node (node (lf 105014166282391) (lf 1144039660281905252) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 1022413881831981068) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825607806998102042) (lf 6936714439023520940044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178789))) (node (node (node (lf 1384581) (lf 3342685) (lf 1384581) (lf 1384581)) (node (lf 3825606697) (lf 7896044233139708969014) (lf 3825606697) (lf 3825606697)) (node (lf 47834058006599) (lf 1130522263792844822) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 7305766440476973973564) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132547092496) (lf 963883575726948416) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61029271347279) (lf 1022418281623388198) (lf 61029271347279) (lf 61029271347279)) (lf 1728691)) (node (node (lf 12416393365) (lf 17046683655) (lf 12416393365) (lf 12416393365)) (node (lf 855784546461073558) (lf 138552693194836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 1130517868430622782) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 102266124582956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135011022429913260) (lf 1022399588314824718) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451407) (lf 846754801445732366) (lf 69825364451407) (lf 69825364451407)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3359043) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 139649520484396) (lf 12013854883) (lf 12013854883)) (node (lf 35738356260897) (lf 1130522263255973902) (lf 35738356260897) (lf 35738356260897)) (node (lf 1859683) (lf 720660608948895770) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3506539) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234467) (lf 125356540198966) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 1022439171539320858) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8560289153779092930622) (lf 2056363) (lf 2056363))) (node (node (lf 46732801122323) (lf 1135009369739460666) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 17046683712) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 1022425978875985968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929)) (node (node (lf 14698373275) (lf 1144016570537721914) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 139652607492186) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 972895731106496662) (lf 124807858061382) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211535))) (node (node (node (lf 303109) (lf 3457357) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 1135006070465888308) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543137) (lf 1022421578950361108) (lf 4362543137) (lf 4362543137)) (node (lf 128108474179749) (lf 936836689597956128) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1216014781350232070) (lf 3441021) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103915728511141) (lf 9298077849736501100602) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 1022425977802244128) (lf 14698537163) (lf 14698537163)) (lf 15906676909)) (node (node (lf 84023517546404981246148614) (lf 954875280248963148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 1022431476971077688) (lf 6107586579) (lf 6107586579)) (lf 1007707)) (node (node (lf 12684796045) (lf 14362591318) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559987) (lf 9372081032898448162936) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374647448) (lf 1044959922616074328) (lf 119311374647448) (lf 119311374647448)) (lf 3326231))) (node (node (node (lf 204817) (lf 3178841) (lf 204817) (lf 204817)) (node (lf 12282290339) (lf 9371909858729212428340) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115941660810297348) (lf 1022408384944848918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 8191210149419573297200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 1294471) (lf 5435957261) (lf 5435957261)) (node (lf 12819161231) (lf 139650460008506) (lf 12819161231) (lf 12819161231)) (node (lf 114912724033677) (lf 1022421580024102948) (lf 114912724033677) (lf 114912724033677)) (lf 129757943038128)) (node (node (lf 5972893719) (lf 1026938371845161046) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 8486529207877977800782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 1130517868296405052) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 122608365609119) (lf 810742495222071340) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 1022424876948422668) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021967331803290) (lf 7231952416195958210572) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162407))) (node (node (node (lf 756688309946728580) (lf 3514795) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 11879653543) (lf 963870381587300406) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 1130525562327777302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 882808887232200764) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 927840488345157684) (lf 1543675923) (lf 1543675923)) (node (lf 1450153) (lf 1144027563506122816) (lf 1450153) (lf 1450153)) (node (lf 114912858300615) (lf 1022424878693253158) (lf 114912858300615) (lf 114912858300615)) (lf 8121131061)) (node (node (lf 14564139161) (lf 1144039658134208517) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813337) (lf 9372062998708729348180) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 1022439173955239998) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 1135001672419377196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 1130491476929937422) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099727) (lf 999877188910809102) (lf 122610245099727) (lf 122610245099727)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 158333969637392) (lf 9371864818334892130348) (lf 158333969637392) (lf 158333969637392)) (node (lf 140200551866551) (lf 1130500273023090702) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612319) (lf 720658409925640214) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1812062219) (lf 3539301) (lf 1812062219) (lf 1812062219)) (node (lf 15637749925) (lf 7896134305132256542774) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 1022408385213284378) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 8191291220809935880252) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 1144013270459334708) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 14362001472) (lf 3691421747) (lf 3691421747)) (node (lf 122609573945487) (lf 1022435873809694758) (lf 122609573945487) (lf 122609573945487)) (lf 7852564533)) (node (node (lf 1270064574753816586) (lf 1144040758115811430) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279119897) (lf 138552827412566) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215151126) (lf 1130517868833275972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 7822239241346715402292) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356162593) (lf 1044959917650018318) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 792721501521838112) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 1400971) (lf 9150611981338590085174) (lf 1400971) (lf 1400971)) (node (lf 7047159881) (lf 1130494776672829472) (lf 7047159881) (lf 7047159881)) (lf 7315693645)) (node (node (lf 10182981059645284720644) (lf 119855827861568) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 1144052852273938496) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 138000521199664) (lf 14027448525) (lf 14027448525)) (lf 8120901689)) (node (node (lf 120409073901723) (lf 138549069316160) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116994424494424216) (lf 138553766936676) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882133) (lf 1022435876628267088) (lf 66526426882133) (lf 66526426882133)) (lf 3178773))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 8486430114392524308532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1130517865612050452) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127239) (lf 846766896073637924) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 116560715481146) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1130522264463933472) (lf 1679437) (lf 1679437)) (lf 7449927759)) (node (node (lf 118208171532435) (lf 963883578881130574) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 124806918537272) (lf 14698602707) (lf 14698602707)) (lf 2056379)) (node (node (lf 103364428988556) (lf 15436333158) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224218816401005428890) (lf 1022398488668962828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398278171) (lf 1044959923018727518) (lf 51133398278171) (lf 51133398278171)) (lf 3211553))) (node (node (node (lf 598057) (lf 3359067) (lf 598057) (lf 598057)) (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 125908377247941) (lf 1022421579084578838) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757233557544) (lf 7969849224932702535736) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805715087) (lf 810742499986800684) (lf 10805715087) (lf 10805715087)) (node (lf 104465014505614) (lf 9372080998813587701818) (lf 104465014505614) (lf 104465014505614)) (node (lf 8707800064226900869260) (lf 1022435873675477028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 679987)) (node (node (lf 5972959257) (lf 1144034161046044762) (lf 5972959257) (lf 5972959257)) (node (lf 101717107859607) (lf 8412679184486756958292) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 124807186972732) (lf 117112149942421) (lf 117112149942421)) (lf 140204511576254)) (node (node (lf 122606218076303) (lf 98967589650476) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107373) (lf 1022435872064864268) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605901) (lf 8191210129628363997196) (lf 68725718605901) (lf 68725718605901)) (lf 3440941)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 10805829777) (lf 117659287601196) (lf 10805829777) (lf 10805829777)) (node (lf 12819292319) (lf 1130506870092955662) (lf 12819292319) (lf 12819292319)) (node (lf 140202699514015) (lf 7305757412386998288406) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11476770955) (lf 3457383) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 8043735279319965663286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575395639430) (lf 1130504671874973722) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 882809986743828542) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 14630469696) (lf 12550840499) (lf 12550840499)) (node (lf 936862535504150670) (lf 1044959919260631078) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121147447)) (node (node (lf 10671579275) (lf 1144052852877934716) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481642561560) (lf 9298185951520720978006) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122610110881991) (lf 138001863376964) (lf 122610110881991) (lf 122610110881991)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 837768491032854580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010401) (lf 1130491477332590612) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876069) (lf 8191183119025716002848) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3252619) (lf 13758734477) (lf 13758734477)) (node (lf 33538393350181) (lf 9372080996614564446262) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 1130504672277626912) (lf 6107553867) (lf 6107553867)) (lf 7315497005)) (node (node (lf 14295441557) (lf 1105984) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593337364) (lf 9371900864724097204300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1022420481854636088) (lf 1728595) (lf 1728595)) (lf 16712007864)) (node (node (lf 12684894363) (lf 1026932875830526028) (lf 12684894363) (lf 12684894363)) (node (lf 34638576115739) (lf 138555109113976) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048106303450790821912) (lf 1130525566220091472) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293461))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 10846928731713944436742) (lf 8043735278220454035508) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8338874188302428700867) (lf 137998642151444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 999889283538714660) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 11879669927) (lf 117660227125306) (lf 11879669927) (lf 11879669927)) (node (lf 51132458639373) (lf 1130525562998865952) (lf 51132458639373) (lf 51132458639373)) (lf 15906513073)) (node (node (lf 7895918115861830975622) (lf 1135020364855738446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65425170178103) (lf 9150548944137946316878) (lf 65425170178103) (lf 65425170178103)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (lf 8389501021)) (node (node (lf 105014166282395) (lf 1035953269224816740) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 1130491476795719692) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357961242) (lf 7231844329804901122060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326241))) (node (node (node (lf 1384583) (lf 3490139) (lf 1384583) (lf 1384583)) (node (lf 3288670245) (lf 9371981916323250487348) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172895966150788) (lf 1022431474689376278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 882806688208945208) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227708629008) (lf 13690830912) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1695823) (lf 1022439172210409508) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 12416393367) (lf 16912523388) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552530070) (lf 125358553464916) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 972894631594852500) (lf 1022424880303865918) (lf 972894631594852500) (lf 972894631594852500)) (lf 8389599297)) (node (node (lf 122608365592727) (lf 100067101294636) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 1130525561656688652) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 720654011879129102) (lf 1826911) (lf 1826911)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196298398) (lf 1022431474152505358) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1144036915530023070) (lf 855766398747000854) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 3959775267) (lf 8486466144289054965814) (lf 3959775267) (lf 3959775267)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 8191291221909447508030) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 1135007170716205110) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 15435874368) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 1130507971886301232) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 14698111123) (lf 12215107638) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 125358956118106) (lf 136901614297241) (lf 136901614297241)) (node (lf 122609976533143) (lf 1130517868967493702) (lf 122609976533143) (lf 122609976533143)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 9371783757939645825076) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575905) (lf 1130500273425743892) (lf 4362575905) (lf 4362575905)) (node (lf 107598678076773038304280644) (lf 7674728328156437577760) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 90673421238059478307651620) (lf 1135009369000771642) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 1130507970812559392) (lf 14698520779) (lf 14698520779)) (lf 1941677)) (node (node (lf 1237015) (lf 139646903238720) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 9371927886321861476428) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 1022424879901212728) (lf 5704933395) (lf 5704933395)) (lf 2056315)) (node (node (lf 10805747853) (lf 1144027565653999694) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 9298194966416557129828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 138003205554264) (lf 136903762043033) (lf 136903762043033)) (lf 3227927))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 117659824472116) (lf 11342766243) (lf 11342766243)) (node (lf 55531042086981) (lf 1022405086409916438) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008761233574) (lf 6936804530807277813808) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 5435957263) (lf 126452897726469) (lf 5435957263) (lf 5435957263)) (node (lf 11879637135) (lf 125356808634426) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939107644646129676) (lf 1022418281489170468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 129757943038128)) (node (node (lf 1677910037) (lf 1026937272333533268) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 126457662455886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995624981) (lf 1022425979681292348) (lf 51132995624981) (lf 51132995624981)) (lf 16980590828)) (node (node (lf 122606352326807) (lf 1144050655398183032) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 1022418279878557708) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 8191093036038052151308) (lf 122610245066907) (lf 122610245066907)) (lf 3195173))) (node (node (node (lf 1253521) (lf 3162463) (lf 1253521) (lf 1253521)) (node (lf 7046832169) (lf 102266795671606) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 124804636835862) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 7969849227131725791292) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 13825065024) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784527) (lf 1022420480646676518) (lf 52232238784527) (lf 52232238784527)) (lf 137454121795762)) (node (node (lf 14563877013) (lf 17046757502) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 972881979761164350) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 9371783753541599313964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1130485979371716622) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 8191201123528620867598) (lf 69825364418639) (lf 69825364418639)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3490115) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 9298194935630231552044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592317) (lf 124804099964942) (lf 4362592317) (lf 4362592317)) (node (lf 827491) (lf 6936714446720102334490) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550774955) (lf 126456051843126) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 891820484533469252) (lf 1663147) (lf 1663147))) (node (node (lf 46732801155093) (lf 1144016568860000314) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 1135032458745249856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396576851988690042896) (lf 1022431476434206768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 66528440295513)) (node (node (lf 102815008776339) (lf 112160789856320) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116994424628740264) (lf 8486529214475047567450) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 999917878962077846) (lf 138001997594694) (lf 999917878962077846) (lf 999917878962077846)) (lf 3244303))) (node (node (node (lf 565253) (lf 3490125) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 1144013269854847028) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362477601) (lf 1130507970007253012) (lf 4362477601) (lf 4362477601)) (node (lf 1062977070778040516) (lf 972865486616985632) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 9371864826031473524794) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 1130512368859136032) (lf 13893197963) (lf 13893197963)) (lf 16980484301)) (node (node (lf 10256777044238889312262) (lf 13691314252) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 846777897163571364) (lf 139651667968076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430150867) (lf 1130517868027969592) (lf 14430150867) (lf 14430150867)) (lf 1007675)) (node (node (lf 846764701211852940) (lf 1026938373388664918) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 103916399648939) (lf 124807724097604) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354006220952) (lf 122052435230812) (lf 136354006220952) (lf 136354006220952)) (lf 3162395))) (node (node (node (lf 335889) (lf 3211609) (lf 335889) (lf 335889)) (node (lf 15503515811) (lf 119858847760436) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943860034904068) (lf 1022413882503069718) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 882802290162434096) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 126454441500774) (lf 3288604689) (lf 3288604689)) (node (lf 104465417191590) (lf 8486529196882861523002) (lf 104465417191590) (lf 104465417191590)) (node (lf 130306155323533) (lf 1130507971080994852) (lf 130306155323533) (lf 130306155323533)) (lf 958547)) (node (node (lf 2214797333) (lf 1135024762902249558) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957927) (lf 9150611994532729618510) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 972880880249536572) (lf 64327672045637) (lf 64327672045637)) (lf 8523604031)) (node (node (lf 87421577519247) (lf 7527082324569524437036) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 1022425976460066828) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020317460381850) (lf 7674674273965792755724) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211559))) (node (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 12214337590) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 8191237177614407335996) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 954862086109429812) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 981901273039798336) (lf 1450129) (lf 1450129)) (node (lf 122609573945547) (lf 1022425978204897318) (lf 122609573945547) (lf 122609573945547)) (lf 8389566565)) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 119861129461846) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 1130525565012131902) (lf 65426915254295) (lf 65426915254295)) (lf 3514795)) (node (node (lf 1318945) (lf 1144008871808335916) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 1022407284896333838) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 720657310414012436) (lf 140202699612375) (lf 140202699612375)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3309881) (lf 286725) (lf 286725)) (node (lf 1297071879269580816) (lf 9298086849239174463532) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12819325087) (lf 1022418280012775438) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579599) (lf 6936714444521079078934) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 2885902347) (lf 3359079) (lf 2885902347) (lf 2885902347)) (node (lf 12416589993) (lf 9150512902146787754038) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 1022413882771505178) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007659) (lf 972880879779774524) (lf 1007659) (lf 1007659))) (node (node (lf 10403094675) (lf 100064618348598) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1117010363385823296) (lf 3959857203) (lf 3959857203)) (node (lf 122609439695047) (lf 124805710577702) (lf 122609439695047) (lf 122609439695047)) (lf 7852433461)) (node (node (lf 1270064576834265106) (lf 1144040758250029158) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94298575369917379513745432) (lf 139652339056726) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 122610110882003) (lf 1022435875822960708) (lf 122610110882003) (lf 122610110882003)) (lf 3260681))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 100067638165556) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592305) (lf 1022399588717477908) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 8191147090228696973344) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835723) (lf 3473779) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550758563) (lf 9371972910223507357750) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1022413883174158368) (lf 1663051) (lf 1663051)) (lf 7315693613)) (node (node (lf 12147925139) (lf 524293) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 9371873843126332932172) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 1022439173015715888) (lf 14027448465) (lf 14027448465)) (lf 66527500640313)) (node (node (lf 8043618172539877081226) (lf 139648580960320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457864) (lf 1130522267685158992) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 9150512901047276126260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1022435872601735188) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127207) (lf 8191201135623248773156) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 113810124955787) (lf 3408255) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 8412670162993851039802) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 124805307924512) (lf 51132727140421) (lf 51132727140421)) (lf 8523735119)) (node (node (lf 118209782145171) (lf 963883579015348302) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796951) (lf 116562057658446) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134467) (lf 138001058070584) (lf 14430134467) (lf 14430134467)) (lf 2072701)) (node (node (lf 103364831641740) (lf 16644292728) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224227823600260169882) (lf 1022399588180606988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 5903597691702104670220) (lf 51133398212635) (lf 51133398212635)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 8486529193584326639668) (lf 3288670247) (lf 3288670247)) (node (lf 954875284410613892) (lf 1022424877619511318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257893) (lf 855785090444673080) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456911) (lf 837764097616855084) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 927853678659469376) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 1130522264732368932) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 111830139851395718072385586)) (node (node (lf 5973155865) (lf 15301910628) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841239) (lf 119860995244116) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 1022439173821022268) (lf 119311307415701) (lf 119311307415701)) (lf 8523849849)) (node (node (lf 122608365592731) (lf 8412526040109193527340) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021037) (lf 124803965747212) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 882782498953134092) (lf 68725718556749) (lf 68725718556749)) (lf 3457325)))) (node (node (node (node (lf 286731) (lf 3473723) (lf 286731) (lf 286731)) (node (lf 88521290481808) (lf 9150548925446248644652) (lf 88521290481808) (lf 88521290481808)) (node (lf 17114325175) (lf 1130507969604599822) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530088654) (lf 7969840199041750106134) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 1035945575865442438) (lf 1022420479841370138) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2056429) (lf 8191237178713918963774) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 1026920779524898870) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1135026961187029056) (lf 12148170915) (lf 12148170915)) (node (lf 999913480378728590) (lf 1022418282294476848) (lf 999913480378728590) (lf 999913480378728590)) (lf 8523800679)) (node (node (lf 12550660251) (lf 11544018988) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974297) (lf 9371972927815693402198) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881943) (lf 1022439174357893188) (lf 122610110881943) (lf 122610110881943)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 7600896326860307644468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575929) (lf 1022407285298987028) (lf 4362575929) (lf 4362575929)) (node (lf 59930430971973) (lf 846764697050382368) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 927843783054721082) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 1022420480244023328) (lf 6107521035) (lf 6107521035)) (lf 1941733)) (node (node (lf 117110136316053) (lf 125353386082368) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1130506872911527992) (lf 5839167571) (lf 5839167571)) (lf 16711876792)) (node (node (lf 10403094669) (lf 1144026466142371916) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 139654620758136) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495359512) (lf 1044959922079203408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326229))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 116560312827956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 1022439171136667668) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 828753597075750950) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 12819243179) (lf 9298122885732774887482) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947140) (lf 1044959918857977888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638077617)) (node (node (lf 7896026202252887867526) (lf 1144027564110495822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 9298122896727891165262) (lf 31339772698647) (lf 31339772698647)) (node (lf 8043744303020015894674) (lf 1022421581634715708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389500989)) (node (node (lf 122606352326811) (lf 1117018062517633124) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 1022407284762116108) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 7674566187574735667212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359011))) (node (node (node (lf 1187973) (lf 3539291) (lf 1187973) (lf 1187973)) (node (lf 3825541157) (lf 9372062981116543303732) (lf 3825541157) (lf 3825541157)) (node (lf 1026937276964839556) (lf 1130517865746268182) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835899561) (lf 936849883737489464) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940557) (lf 1135001673158066220) (lf 14026940557) (lf 14026940557)) (node (lf 1369129474381414416) (lf 1135019264605519936) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232238784583) (lf 1044959919126413348) (lf 52232238784583) (lf 52232238784583)) (lf 1859795)) (node (node (lf 14563877015) (lf 16912539772) (lf 14563877015) (lf 14563877015)) (node (lf 828762948696850582) (lf 126458065109076) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 117112082825364) (lf 1130511271360757822) (lf 117112082825364) (lf 117112082825364)) (lf 211114689232960)) (node (node (lf 122608365592719) (lf 837764092986343468) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091061) (lf 1044959917515800588) (lf 16980091061) (lf 16980091061)) (node (lf 52232909938767) (lf 6936714440123032567822) (lf 52232909938767) (lf 52232909938767)) (lf 3260721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 35738356260921) (lf 1130517865209397262) (lf 35738356260921) (lf 35738356260921)) (node (lf 1144036915261587614) (lf 8191210135125922136086) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 9150548930943806783542) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 1130522264061280282) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 8191327250706466537534) (lf 1859755) (lf 1859755))) (node (node (lf 7748434236364146507923) (lf 102263641604154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 16643981376) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 1022424879364341808) (lf 44535523155985) (lf 44535523155985)) (lf 7986798647)) (node (node (lf 12550627467) (lf 1026920781202620470) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 126458467762266) (lf 136901614280873) (lf 136901614280873)) (node (lf 999917878962176198) (lf 1022435875957178438) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326221))) (node (node (node (lf 106501) (lf 3375437) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 927840484519837748) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 1022418280415428628) (lf 35737953509409) (lf 35737953509409)) (node (lf 107598678076773038304280612) (lf 882793494069411872) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 90673421238059478307651596) (lf 1144016568389730362) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1022424878290599968) (lf 13758980235) (lf 13758980235)) (lf 16980484325)) (node (node (lf 10256632912558071889926) (lf 139647037456448) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447573) (lf 125358016593996) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1022425979412856888) (lf 6107619411) (lf 6107619411)) (lf 1024123)) (node (node (lf 12684894357) (lf 981901277603250260) (lf 12684894357) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 9372081021903331885156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762026649) (lf 1022439175700070488) (lf 136903762026649) (lf 136903762026649)) (lf 3277079))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 12282306727) (lf 9150548929844295155764) (lf 12282306727) (lf 12282306727)) (node (lf 97926090784102505085681668) (lf 1130491477466808342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 846773493143404592) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 94568604295212) (lf 2214731789) (lf 2214731789)) (node (lf 12819243151) (lf 126456320278586) (lf 12819243151) (lf 12819243151)) (node (lf 114912724082829) (lf 1022420480512458788) (lf 114912724082829) (lf 114912724082829)) (lf 15839396016)) (node (node (lf 2214797335) (lf 1144030862511161428) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1130512370738184252) (lf 51133264076869) (lf 51133264076869)) (lf 16980590780)) (node (node (lf 105014166282383) (lf 6715425585324827770924) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 1022420478901846028) (lf 35738221977645) (lf 35738221977645)) (node (lf 1126021967331868874) (lf 6936768482219049484300) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260709))) (node (node (node (lf 1384593) (lf 3318163) (lf 1384593) (lf 1384593)) (node (lf 7046897705) (lf 9297996782744185028662) (lf 7046897705) (lf 7046897705)) (node (lf 56630687948871) (lf 137998776369174) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007725) (lf 855787289467928636) (lf 1007725) (lf 1007725))) (node (node (lf 7674638256168252850316) (lf 837768495797583924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 1117005965339246656) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 1130506871703568422) (lf 52232104501263) (lf 52232104501263)) (lf 8121131109)) (node (node (lf 12416458905) (lf 1035953267547095140) (lf 12416458905) (lf 12416458905)) (node (lf 35737953558581) (lf 9150611997831264501844) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427317923927) (lf 1130522266477199422) (lf 65427317923927) (lf 65427317923927)) (lf 3260675)) (node (node (lf 8191210140627843104910) (lf 927836086473326636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244535) (lf 1022401787338113038) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312102422495310) (lf 8191210130727875624974) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9372062976718496792620) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 137998239498254) (lf 35738356228145) (lf 35738356228145)) (node (lf 843875) (lf 8191210137324945391642) (lf 843875) (lf 843875))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 138550679928886) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 1022407286104293408) (lf 7047028805) (lf 7047028805)) (node (lf 1126029664382959786) (lf 999906875724759108) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10182836929063844724740) (lf 1144016568994218042) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1144039658134208576) (lf 1482805) (lf 1482805)) (node (lf 1513254010252525584) (lf 1022435874480783408) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 66528440295481)) (node (node (lf 120407194820755) (lf 116558836432960) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116994424628740248) (lf 9298185953719744233562) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 999917328870719638) (lf 1022439174492110918) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260687))) (node (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1022424877485293588) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 999887084515459104) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 103915728511117) (lf 113262180548666) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1022431475360464928) (lf 14698504387) (lf 14698504387)) (lf 16980484269)) (node (node (lf 100615985504407) (lf 1144026463994478597) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163571348) (lf 9371972922318135263308) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698586323) (lf 972878681226281016) (lf 14698586323) (lf 14698586323)) (lf 2072827)) (node (node (lf 87971266199692) (lf 14631026778) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227824150620029098) (lf 15234719836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354006204568) (lf 124809468690524) (lf 136354006204568) (lf 136354006204568)) (lf 3244315))) (node (node (node (lf 598033) (lf 3227993) (lf 598033) (lf 598033)) (node (lf 15503646887) (lf 125356405981236) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289283) (lf 1022418280549646358) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 846777891189915704) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 139648581017726) (lf 5436088337) (lf 5436088337)) (node (lf 96768433111182) (lf 9298185936127558189114) (lf 96768433111182) (lf 96768433111182)) (node (lf 130305886822541) (lf 1022424878559035428) (lf 130305886822541) (lf 130305886822541)) (lf 958515)) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 9371972923417646891086) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 1022435875286089788) (lf 51132995510293) (lf 51132995510293)) (lf 115457101795695841518534718)) (node (node (lf 105014032031895) (lf 7600869300864496861228) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665325) (lf 1130512367516958732) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956382669815962) (lf 828739303424589836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227943))) (node (node (node (lf 1006739467) (lf 3424613) (lf 1006739467) (lf 1006739467)) (node (lf 15637749927) (lf 1135007169977516086) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848774) (lf 1022405086678351898) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 7969885255928744820796) (lf 909387) (lf 909387))) (node (node (lf 3422724115) (lf 12080701492) (lf 3422724115) (lf 3422724115)) (node (lf 11879686313) (lf 14227767360) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 1130512369261789222) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549)) (node (node (lf 50031738707987) (lf 1144039658134208519) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558553) (lf 8486484176279750525014) (lf 35737953558553) (lf 35737953558553)) (node (lf 65427317907527) (lf 1044959920871243838) (lf 65427317907527) (lf 65427317907527)) (lf 3383707)) (node (node (lf 1297071879269580816) (lf 7822338316140471222316) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1432179870104240182) (lf 1022408384407977998) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 122610245099679) (lf 828743701471100948) (lf 122610245099679) (lf 122610245099679)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 1297071879269580816) (lf 9371873825534146887724) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 17114325179) (lf 1130504671069667342) (lf 17114325179) (lf 17114325179)) (node (lf 122609976598687) (lf 747680007689912342) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 9298086854736732602422) (lf 15637815465) (lf 15637815465)) (node (lf 963883583311200390) (lf 1130500273828397082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 614443) (lf 8191327249606954909756) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 918834388602028086) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1135024762163740736) (lf 3959873587) (lf 3959873587)) (node (lf 122609439662223) (lf 137999850111014) (lf 122609439662223) (lf 122609439662223)) (lf 8523817079)) (node (node (lf 1270064576834265098) (lf 1144052852743716988) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94300641405253634983526424) (lf 8486529212276024311894) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748167) (lf 1130522266879852612) (lf 119311441748167) (lf 119311441748167)) (lf 3293449))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 9297978767246163886132) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592289) (lf 1022401787740766228) (lf 4362592289) (lf 4362592289)) (node (lf 1859779) (lf 6936804522011184791584) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 12550758539) (lf 9150620988537844842550) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1130500274231050272) (lf 5302231115) (lf 5302231115)) (lf 8389501005)) (node (node (lf 14295408787) (lf 1089600) (lf 14295408787) (lf 14295408787)) (node (lf 93089501971846011145191444) (lf 7896161338824648720460) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 1130525564072607792) (lf 14027432081) (lf 14027432081)) (lf 136904835801273)) (node (node (lf 10805797013) (lf 927853684028194892) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691760790363645214744) (lf 124808529150032) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227925))) (node (node (node (lf 122887) (lf 3260753) (lf 122887) (lf 122887)) (node (lf 8412526040113757855876) (lf 9298086853637220974644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 1130522263658627092) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8191210142822503530532) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892837519) (lf 3441023) (lf 13892837519) (lf 13892837519)) (node (lf 8707709974640019669132) (lf 9298113878533520130106) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 137999447457824) (lf 44535388872717) (lf 44535388872717)) (lf 15906709713)) (node (node (lf 118209782210711) (lf 13825531982) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 117661569302606) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1022439173552586808) (lf 14430134419) (lf 14430134419)) (lf 8389566557)) (node (node (lf 88521357615255) (lf 16912728188) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 1022401787203895308) (lf 1548349) (lf 1548349)) (node (lf 52232909905995) (lf 6936615359831718608908) (lf 52232909905995) (lf 52232909905995)) (lf 3277089))) (node (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 3825541159) (lf 9371972909123995729972) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878448541828) (lf 1022425977131155478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016103) (lf 8191210153817619808312) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940559) (lf 837764097751072812) (lf 14026940559) (lf 14026940559)) (node (lf 35737416605713) (lf 954875276826345536) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062962225558880396) (lf 124805576359972) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056419)) (node (node (lf 10268893333) (lf 15301927012) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8412697198885266473044) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708356) (lf 1044959920737026108) (lf 118761551708356) (lf 118761551708356)) (lf 8523849793)) (node (node (lf 105014031999119) (lf 8486313016404165951532) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091067) (lf 137998105280524) (lf 16980091067) (lf 16980091067)) (node (lf 1567303803656110156) (lf 999876089399181324) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3506491) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 9298122878036193493036) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833759) (lf 1022424877082640398) (lf 140200551833759) (lf 140200551833759)) (node (lf 1004422578034032798) (lf 846759199492243478) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 3020251171) (lf 8043744286519220420662) (lf 3020251171) (lf 3020251171)) (node (lf 8486466157489704943750) (lf 1022424877887946778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 8191246185913173721150) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 1035927978779656246) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1144034160575987776) (lf 12148170899) (lf 12148170899)) (node (lf 999913480378695822) (lf 1022420481317765168) (lf 999913480378695822) (lf 999913480378695822)) (lf 8523800663)) (node (node (lf 14698143899) (lf 12080889908) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297269) (lf 9298194958719975735382) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (lf 3244301))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 7822257255745224917044) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221944865) (lf 1022408384810631188) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930430971941) (lf 8191201133424225517600) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 12482773050) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 1130506871300915232) (lf 13893214411) (lf 13893214411)) (lf 2072813)) (node (node (lf 14295670933) (lf 126452897726528) (lf 14295670933) (lf 14295670933)) (node (lf 93091568025198314593222676) (lf 9371909871923351961676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107603027) (lf 1022421581366280248) (lf 6107603027) (lf 6107603027)) (lf 136904768684216)) (node (node (lf 12684845205) (lf 13825720398) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601361141784) (lf 118753900331096) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3162391))) (node (node (node (lf 1171591) (lf 3424597) (lf 1171591) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 8412670159695316156468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042021443) (lf 1044959918052671508) (lf 55531042021443) (lf 55531042021443)) (node (lf 127558852821190) (lf 855775194840023078) (lf 127558852821190) (lf 127558852821190))) (node (node (lf 2214731791) (lf 3309953) (lf 2214731791) (lf 2214731791)) (node (lf 11879669903) (lf 119859250413626) (lf 11879669903) (lf 11879669903)) (node (lf 100344827885064449117683724) (lf 1022408385884373028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15839592656)) (node (node (lf 7896026205551489900678) (lf 14227767303) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 119860592590926) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1130507972691607612) (lf 1744981) (lf 1744981)) (lf 8389369917)) (node (node (lf 88521357582479) (lf 1135032461027147876) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 1022408384273760268) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 720652912367501324) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424547))) (node (node (node (lf 1253509) (lf 3293533) (lf 1253509) (lf 1253509)) (node (lf 7046766629) (lf 9372080995515052818484) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 1022435872735952918) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 972878680756518968) (lf 16712016041) (lf 16712016041))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381381648) (lf 1144026463994478656) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (lf 1859763)) (node (node (lf 10805780629) (lf 17046741118) (lf 10805780629) (lf 10805780629)) (node (lf 855785096552431766) (lf 136353669906516) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118761551593620) (lf 1022431477373730878) (lf 118761551593620) (lf 118761551593620)) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 7822257251347178405932) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 1022398488803180558) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 6936768483318561112078) (lf 69825364451415) (lf 69825364451415)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 138550008840236) (lf 12013838499) (lf 12013838499)) (node (lf 35738356260913) (lf 1022435872199081998) (lf 35738356260913) (lf 35738356260913)) (node (lf 9371950412022486253726) (lf 882787996511272982) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 1417387) (lf 9371909859828724056118) (lf 1417387) (lf 1417387)) (node (lf 7047028807) (lf 124804905271322) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 999903577189875774) (lf 2056395) (lf 2056395))) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 16912449600) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010252525640) (lf 1130511270421233712) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 7986667575)) (node (node (lf 14698111115) (lf 12483543098) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (node (lf 999917878962176150) (lf 1130522267014070342) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162383))) (node (node (node (lf 172037) (lf 3440973) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 12080119860) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 1022420479438716948) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076771388835266596) (lf 891800693324169248) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1216014781417381894) (lf 3416479) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 90673421238057828838834188) (lf 112162668904506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 1130511269347491872) (lf 13893198019) (lf 13893198019)) (lf 15906676941)) (node (node (lf 10256777027746147745798) (lf 927853682484691020) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1130512370469748792) (lf 6107586627) (lf 6107586627)) (lf 1040507)) (node (node (lf 12684894349) (lf 14228373588) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 9372081023002843512934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136354006221012) (lf 1130525566756962392) (lf 136354006221012) (lf 136354006221012)) (lf 3293463))) (node (node (node (lf 139271) (lf 3473751) (lf 139271) (lf 139271)) (node (lf 15503532199) (lf 9298122882434240004148) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 1022407285433204758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 8191201142220318539824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 1294469) (lf 3288473613) (lf 3288473613)) (node (lf 12819193999) (lf 138550948364346) (lf 12819193999) (lf 12819193999)) (node (lf 112713566560397) (lf 1130506871569350692) (lf 112713566560397) (lf 112713566560397)) (lf 15570960560)) (node (node (lf 3825410071) (lf 14362402902) (lf 3825410071) (lf 3825410071)) (node (lf 93696104703966975552176150) (lf 139651802185806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 51133264076821) (lf 1022431477239513148) (lf 51133264076821) (lf 51133264076821)) (lf 139105000063164)) (node (node (lf 122606352326799) (lf 6862999537914772619308) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 1022421578413490188) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126021967331868826) (lf 8191147079233580695564) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309861))) (node (node (node (lf 1384601) (lf 3342687) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 927841584031465526) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 1022439171270885398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 8191210156016643063868) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 98965106720820) (lf 1204243) (lf 1204243)) (node (lf 1450157) (lf 1135020364117164096) (lf 1450157) (lf 1450157)) (node (lf 100949364644899552838074382) (lf 1022421580158320678) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121131093)) (node (node (lf 14563942553) (lf 1035953267681312868) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813353) (lf 9298185950421209350228) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775720983) (lf 138001460723774) (lf 52232775720983) (lf 52232775720983)) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 11543248940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 1022405085873045518) (lf 69823350956091) (lf 69823350956091)) (node (lf 1576329145188270158) (lf 882783598464761870) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 9372080991117006307372) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356228129) (lf 1022439170734014478) (lf 35738356228129) (lf 35738356228129)) (node (lf 811075) (lf 6789194540624220913696) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1400995) (lf 139650191573046) (lf 1400995) (lf 1400995)) (node (lf 5973352521) (lf 1130493677161185312) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 1044942872669552708) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 113258757996608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 1135033558256894016) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513254010252492816) (lf 1130522265537675312) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121032793)) (node (node (lf 102815008776331) (lf 119857371365440) (lf 102815008776331) (lf 102815008776331)) (node (lf 9150418326558640242840) (lf 9372081016405773746266) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 1130525565549002822) (lf 1777753) (lf 1777753)) (lf 3293455))) (node (node (node (lf 1220741) (lf 3457359) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 9371864822732938641460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 1022425976996937748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 8191147092427720228900) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 9298086856935755857978) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 1130517866417356832) (lf 14698504331) (lf 14698504331)) (lf 15906480301)) (node (node (lf 118208171548823) (lf 1144026464464650316) (lf 118208171548823) (lf 118208171548823)) (node (lf 828761849185206420) (lf 9371981929517390020684) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 1022435875017654328) (lf 14295916739) (lf 14295916739)) (lf 2089211)) (node (node (lf 103364831690900) (lf 1135026963469008986) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150620029082) (lf 1022395190134030348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 138003608223836) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 335897) (lf 3277145) (lf 335897) (lf 335897)) (node (lf 8486322021408760414342) (lf 126455917625396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311491) (lf 1022420479572934678) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 8191201146618365050936) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219409) (lf 810742499852582956) (lf 5436219409) (lf 5436219409)) (node (lf 104465417191566) (lf 9371972912422530613306) (lf 104465417191566) (lf 104465417191566)) (node (lf 1062963875027697860) (lf 1022425978070679588) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 974931)) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091751) (lf 9372081009808703979598) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 1130522266342981692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114808542)) (node (node (lf 122606218076311) (lf 7822230229749414133804) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107381) (lf 1022431474018287628) (lf 12685107381) (lf 12685107381)) (node (lf 51133398294605) (lf 8191201122429109239820) (lf 51133398294605) (lf 51133398294605)) (lf 3309863))) (node (node (node (lf 1812045835) (lf 3457381) (lf 1812045835) (lf 1812045835)) (node (lf 11879653541) (lf 112162400469046) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 1130491477735243802) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 891816086486958140) (lf 909355) (lf 909355))) (node (node (lf 5570207763) (lf 1135006071204577332) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 1135023662652096576) (lf 11879686289) (lf 11879686289)) (node (lf 122609573945543) (lf 1022431475763118118) (lf 122609573945543) (lf 122609573945543)) (lf 8389566517)) (node (node (lf 50031738707979) (lf 1144039658738401380) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524816023607) (lf 9298140915524447191126) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232641372183) (lf 1022425980218163268) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 158331889188880) (lf 112161729380396) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325111) (lf 1130494775464869902) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612367) (lf 8191210134026410508308) (lf 140202699612367) (lf 140202699612367)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p32438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c17d8f9300f23b741f982d500a226042cc850b0d821c344b0894b12b53e2e39f898b0e862b8c31582fb05ee2c8c03c8a1f072e0f2c1f8824714de335e1148cd68c971cfc3258bae90af1c4c2c088570c91252e3ae8f8b12953ebe4218fad91621e327d1cd450872331a7c2caff15da114c2ef8d8a969b11d46cf49618bd625842f785f112b62d3403c8d6981ca14324b0c5eb12c22dfc03c85f301ca14345a8464b8e82192c5cb493181ca01e2325c5c70e4e199c337865511ce186c39986eb0e862b5c5d386c10e1a24c42d9816d0b6a2e0c5b885ef0a6a1c0458b83f70eba2324463889d115a222c451864b0dca0924183836d153924c64b688fe924732ac5fc8c55194630ac65b8267008e034c1a6803709323c3a482c5b311ff0bec03c48f582ee225e07780788b8f239c36886cf0e563eb414280f30b8e25ac4b680788b8f1cfc2e389270ece25ba2e3c6fb0d4203cc39582851f5a186c03c85c70e7e20463b389728b8f1b9c7748651050a01e402a87410e7e1ccc3a18935122a248c49786c10e1a0bdc7c988e907e60a441e98d6907e20e3c48283071e3220344058811113a22b440b88971146233434486e50b8e1d72473c6e70e863e147d78fa30cd61b44367863b0e5618f414280f3008601e477480550ca223fc4738915125e35a41e983d111d208f447b48e78dce194402a873f0e86239c6b487671309239e1ec83d7079a239c11e88f491ff1b9c32880550e86260448c89311ad20f2c1e488ed047a23fa6b4cd6919ea191c6aa4fb5809e0b727d9c0f100f13ec605382c49f5f3eb43358fa29f5b1ca47d5c1790e552d262f785f116913ea64b2896700f13e9e34c8fa09f4b034406d8bf89f0b3e147d1cba30e7e3e7a7d0c0e705bd3e7e7c78ba49f3b3acc3fd4f9b8b5e1e16032878510bd3e5e7cb87829f33127c0b185af0a4221747cbc8ab10893e5617f80789f271a6477480791f23013c171497f92f625fc03c4f8f8ece2c427c2c6e70e8619ac7c286d10c7a0ae41f84f8d81ce01e27c5c8c91ed63d827c4c17900f121ae38785ef0a6a172c4358879101e232c1d9867f0eb93e1e2f88b4c9f0b1b9c335872b066618f27c1c2f705bd1d5e39e87569f03150c22484869eff0dc41b4810b02d6052a7bec4490882159a7bdc319062e3caa79ac73f1e693de6408881710d93dde39f87608ea71cf43a94f7581de083242ac8ad10a93dce29e85d49ee305e41428f6f81e601e27b6c81710213dae44e888a9e331cec1fd8f18890b12143274f699d9a22ca7b3c73b07ea3c62326c61d0c993d9607280c89ec71a4c37685da9ec311d43244f5f850a0e8a7aec5230a153d6e259853d0bb53cbe3a18ea907863aac18b83191e5d1eee45787ba9eb31f1c7abc78500c93aa63a1869b054a0a9c7544f558f8a3d4e4558800900b21d44024f51827a01e27a7c6b10d9d3d3644b86889e971acc25c869c9e5b1d0c378831706323cb42ee48b58e86175c37883c48ef31de445a4f4985421a727a3c743080e1d8a7a2c0c70a193d0e37885689e831afc05582c490c7230c4314eb987ce1d0c75c4f3f8e860c4420083be9e7b14fc2a080309e771d0c20487629e73051c1b84f37897612dc0184f35880e1d82799c40d0ec1224e13e82770c791df63be88930d113cc634488b31186224a3bdc77b10d5219645b88649e5f12fc796c4bd00613cae25a84b100613b2e7658864911322244634f298c4e18a40184f278a8617f42ee4839913a20e2792c52f0bbe1722791c743031a0f12790c0c70542101416f4f1f828e0daa78ec6f10b3922264568888873b0e74344464d88ea193242bc88b113a215a78dc68910d2227444b4f19860e0eba78bc5430bfa051c2ce4f158b92134443188c310692236414888c9e27218c46188b29e23040c0984f0f87120194401878591361e12786c44109113c2e021808d09ae02b2784c04104ee084c1214f0786c20e62782c15b01f604741008f038f4a3c0645887c2830f150c2eb4185830e002c0c24eff81aa07f2083c109020e1bca77ec30b07793bee184836a9df316143794ef7807e3bd60b880789de7084c1204ef1850619c2777c055088e12bc2434ea38c46189c23345058a0a123424584ff0882137a282c5051d453bb63a1829b0d393bae0bc8ee89dbf014c76f4ee980a609ec03c4ee784e210a41c24ee5852e1afc771c4b30d393b8645887e89dbf097c017848a9dbb015403c4edb86820e6276cc1b3036e0d023e9c8b10fa53b5613b8ed49daf05d41064ed580a6084c12f4829915e20a2403c735100e203c3be877b116621ac2e585cd0db619dc3a84ed39da21d44459877d100e227c1d786830dc93b4633986790dca0ebc767c8a3115a202a0d0c0730b7106760ce81a1006122562a18741112a177425e84889d9b230c4034ecb8ef22312764c14703f13a9e75385dc9d8f031c16f4eb18c361c0c3528eb09d8b0c2c1a04ec390c614bc229877d109a157a760c6230c753afe10e82e505653af63a084b30bb53aee09781be9d731aec3ab45f98e82150c2fc84b90ba93ade31184630c813ad64628eb3916e2022758c2290c6d3abe3cb88af1081225625c85430bb90e7645b889487370e7403b839a9d5b1ce429785e10b91230646188c09d57176c37883c29d53176c753c5490a9600c2752c62504ba194a751c447091d) (ReplayFast.packedGroup 6 0xe5c1c9894b9296202441b87670bc22e624a5c83716fe2c645898aaf161628dc53d870d0a5e252a5bfc767084e10cc5cc8ad91752298c54f852f060a1c54769483796e61d9c57e44cf91ce171c32589130d9a144c333866f0caa18ac38c8067019603b407880e70a4a149c267846d16fe36cc6c58d23198e10ec41b8b4f88a62baa4a5c30507a20fec769483782c6252c5c844cf8e321cb41b986fb0d4218ac30d86e90d321d0c2a78beb0e9e15a42b38117089a119c7868633005e21f443f88ad113a20dc3fa84cf194e2f2c65783350486327c1618c4a899f1d3c38c8c750ece2bac3a085e3169e30cc25384ce98eb1d0439f8c3b9732178c59d4c339876347c0b1894b186530ee08b83730d321d0c61d81631abe0cd412182c319ca312e15689e313e20c141954c3b806a081c3e187c5116222ac3c6885d186630646af807d066a026412182ad19c930ce3a0873f0b5216bc2b88495160d2fae2a786e91b66159c6918cc702c63c3421d8d9b092a16bc4a5c85d1156252a583c60d160d2f9e3c68ee105e12c1e5838d9e9723126c2d74a8d9f5a1e024a5c7c5040d244e36686670e4e244c06580ed01e2039c2928527129616c45bf8fa31a46351460e8be704e2011c03e8a8c96ff300c619494b8196019c3a0873f0c1a12345838beb129635246938d9f184201f4138804d151b0bbc3f788750f3e02c2489c7270d9a199c3378699122616d45bd80789227244c315846d0e322dfc03c815102ee05b40b98b91151a30ce3a08b6596ca17945984b9198062a366c58d231a8a331c62580db151a3e8c13882ef0fd622ac400838907160d0c1918ed519d12a36375836d172229fc2298a8c9807178c2f08b289723341c63a834d1a892dfe34c8b7a92271a64291891316f7013c02982dc96bf03e409b49138e821cfc03c85b302ee1834583894b12252d365ab8b85168f11d45d44b078e7e2c1c58fcb1f16ae17b45c24b1f8bde17c45a34b078e821cfc57bcb9914af2d3c2f98b7a941f1d0439f89bf96322c2c2f78b0292271d044048dbe911701943c188ab0fd60bba404cb0b0bc22bf2325c5c70cce19bc47387410e7e192c36a888b0e5a25b44898a0f00f216cc0bb85b5137e148c4044a0f8e5a1d0439f80f10a4a149c4df85b110131834246894b10122c7a4dfc62b0e8211b457b8fa312332e5c59c85df16e1244e396891900f2039c48949198b66295a489c5eb0e5a244c37486990d2e0b7448c840b04be00bc4df8a0f091216cc2ce807903a2077429385b10c561d042348af71f462c1c2e08b96937f149428880790b663b7a48cc5eb0e5a244c3a0873f0d2e1d0c2098367137e144448c847f14ad26fe2f5872d0e821ba43a18a0f0b6616c42ce807909123c340788527005200b40d28af71f462c1c2e089be960f321c21b8c8a95ef1d045834ab382da0522543c2ef07123d4c3f54a578e821cfc513cbaf172e17bc5c149819e021e3248cc52500f216cc308848b0a21244e39689131a62344c21b8b1692271cfc375874307e6244c4c0807902da0dac48c4a1b95560fd4591498187e63e9a445c64b0daa171c337869911160fcc489898107263e8403c49818e7e1d0c48cca0516462b8c1fa8aaa92270fcc39f86eb0e860144029898b12320dc41fd891292b70c141838a268ffb22b43fe488b8b8e1c9c32586d50cce19bc4738a8714ae2d7c034839702ea05c40b583931436097c013888b0e860fc429180ad0389222e50d825f005e1d0c315824707e2260416c888b0dd212242cc895b169a1d0c1f88ab313f22bdc51c8475079e355252bcb170c961b5429280e701e2019c2e387270cce19bc34c8a57169a0d7c16e4b4d94ae1cfc37486990e86104c16e825f005e12245bf859516992dfe3a0873f0dd207ac2cc860c969b283c4a54a878b8e1c9c32586d50cce19bc473862b0d322a1c58b8b5f01da0b145a682c296bf1a6403c8ee91f692d4638188a3915a228c3724b4d8e821cfc3748333048600bc010807901e2149452b84891e0e1664507860d12952a1e31587410dd21a6438c806902a205d40b8816b0726286c12f8213005e0b0416181b10156119c2b68a87160f3e145864a8794ae0b645438cc3194e2fe46638cb718fe30ac7d280470106155c24d80b10b5e1e6c570c8ab10b92b363e08abf915e1e5a543c43b1866347c6918d171806155c24d80cf0b5e29f60ff8a7590ba29a645587c494af344c21d8cb294371cfc37486990e860b7416d841303da031c2cb848d141e36dc63c8d9f0af22c1c4a5c94b1995283e3a0873f141e2e7c5af85ed1721283e5078f8716fd283e2f785f316a1252e21d8d2690131d0439f8b23161a2bdc58385f11699192e2e386670cde195447386cd0c961cb47c5894b072e05d40b8816b07260bdc3a18a050c56091c404888a940b281455983fb14f928161fb83f914e920263a183f113020b54404488b8e860fc450d8b1f15c2222c53448098c361ccc37486970e8622244b0880912b526066598cdb1876353c21983251471222638686c10b3222242cb49618e1a1b04286850b111317ac237875d111219224adc74307e22b345838a57141e222e1e48cd690131c34360895b0eba2324462889d116e222c4048f61157e2bdc5028a8705220f2c78c495b8be62d524a5c66f0cce1cb47c586cd0caa186c3a087330dd2)) (q (ReplayFast.packedGroup 6 0x33c60a82d51ae2080402487430f821f2445788750f5e233c09b81350eda15dc2bc83fb1b56364c2838aac925f05ac6368049072605444978d71040a1f0445787af026e04d42b88579069e364c76f8d00929701e40a880dd1296257628f851d093e124c24c84c31b2e361c2208466929b147c4a5c2051263211c44d87c6925f0e5c0b581510e860b5417b820507e227643e08c61181622bc0248797016d24863a18433084e0bec17b807902d60e5c1f88d591abe31846a780dd093e012416a851f1816212c05b88150f411e0e455878300c9244e42581ff102a1f2a482cf9700c9215e333866f0caa1c9c47f859f0e7e16cc0b685b5106e1d0439f87330dd61d0c42b87670866109c5c28ba915b22e6469885350e2617841688ed306da0c1c54f48578e821cfc34b8b0315e62c645078b0b162614d46a486c10c22215c063846f0a1522de43e88ad11711e360b580788c2f13ac2e384cf0daa239c32586990c2e1e3448986671e1a360c337885d197e12342b88719116e0b44680804b120a1cb46d28163093616b442c88af0f5e23fc09f817118da2d7c62149058cde241245bccbf0ae21c646b88427116e305406789211b4a162c2c781f69243058c24d820514ea16b245bcd71084e1bac072807905a604fc680837118da0d3c53d478d89d6171c33388e70c96133c34c8617091200a4786848d0daa1bec33787410e7e1ccc37586e90e861e3445b80e51eca01e416a82d30b6604fc1b8872d1dee0e5c2b5894a916f192c45b8912923f104c17d8915872601e245bc8e70c36171c32584cf0daa1a6430b866f09d6199c2468f0d0f1a247c06e857108de19543a0873f0e861c64490858b0b261cb44978767084e25c456c8b99116e079448a8c71192a05540be81ff14d204da48ac0dd093e058c48a48b79aea35b445b8d76925f1cfc39986e90e862c645898aaf11120fec1f98a7b07260bec7c949218cde199c37489210e5a165c0b588fe924319543a0873f0e4e248421c8d48923f13ac333848d08de19bc42e86550e821cfc37485eb09e6244c48f892f0b2e1c9c4908439180d24be39f81dd181a109c3ad8b18923f07c409f88fe92271cfc4d088458ece27223c6c8450f19217647a88970e59211637485eb09e621743968597112e05ac422485d91ea16cc422c93117f11e363c6872d11ea162c665478d8e4e225c6618cb7116e331a30bc4eb11ce171c32584cf0d321b54333866f0e821cfc38c8913009a247c3968897108a1e3424984ef09da24bc6618bf91996039430b80791dee07a40a88c2b10ba31524a2c859127322bc3d7492f8e5a1e3427684ef092613ac37d87410e7e037449780e50c1a3082497c72d009a13ac3a0873f0e861c6403c8ef702a205ac4978c71183236dc623861701f207b46ba8427040a1f043e488af10ea1ebc4678b5f026a1db423a83fb156124be396807902a21d0439f87330e861c6453e85af0a9e2dfa3c6c897009a1c646d28cbf092a058c3c680791dee05ac6218c6d10bb15e42d68859115e1ebc5af478d82c6125431580cb01d603945f08c15006a01f40ff87c30f8a22c4455878d10ba026c2d784c30a9e114c2368d82908b171c33784cf0daa239c32586991226247c39688970dd21c642b8859902d601e406580eb01ca21146d28cbf092a058c2d6885d11561f1426785c70cde1b54473864b0d32225c0ff8cbe908b124c2778c1917f22f040b185ad10ba22ac42285210992307248fc6670cde2414275873f169a1d9c58184751625244e27588e70b8e192c26786990daa199c33786550c361d0439f891f0e4e23d469b8cbb0872244c490c5b116262c6458588370d861c342f884ab1d5a19247b58868923f133c6c988e70b8e192c34c86d50cde1ba438c872d1b2e127c44b8cbb01ba058c48f85710b3216b40b5885d00f222ac075884517ba14842648d9a923f13ac489491594fa16b2489c7410e7e2c1a44bc175112d22de226873f0dd21a5c262855509be159c573876716551a6636a86fb0d42199c32a861b0e7e1ccc374869700a2013c02a850b0d320f1c48987270b32247c49786c3122a11d46c98d970e263d8444288c310f622cc3198751089a13142aa84df0ace24e2450c8b711421b9248ac95d0ece2482489c697009e0154285805300a21cfc375836d1216244c6368bf318d213bc48a49138d2e013c02a850b1226247e39f8915929a1d9c48f49139226014c0278915069a34042778bfe922b34ec2778c06922701540298d37069a33f234cc697009e0154285805300a21bac34c836d122635646968c0b19ea3554630834d09de2422489c9130e7e1d0c48a46998e7e1d0c39386991226245648e87671229244e1e683d305ee23a234cc6e900a201542cc8697009e142c6ac8d5f1816355463084ef0af22512267c8e70c96171c33786990d9a244c2678b6116f627b263cc3d107a6238a4f6c72d0dd23bdc2b449d9945627b41e889d894570f4c1ed8a2a97d707fc534ca690f652d8648986cd0cde2fac34c8b7b0e5a18ac03c8ef702ea05ac6158cc318f211a466385570882315466186e90b3232ec2bc8b6098f330ac6618cb70ab21cfc41b4beb92261cb436686fb0cce19bc5f54c7581b6081a625c03b0ab22e4408f8c3390b61e9645887a4925f26143b3892e97d71d0439f87330d321d0c5bd8b7f80f2) (ReplayFast.packedGroup 6 0x218640a8860909720544254833902a20ca43ac8751121204e43a88128fdf21d43f747df90ea1f7a3ebc8750fad21ce43a88ce8ee322c43b8481f9162207a3b7c8af0edd206e45788728fb322bc3ec46e591521b9240cc8a70dc91f3e45286e48f9b227c372468991321a2221fc81b087d1e2640c843e84231f3c10847878f9a0842032c78900c91e063c380648eff1e0403247778efe019200ac77700291dd63ba80148ee71dcc00a47718ee20052674c4530d461c042698097058e339610e8636875f1cec1d743b78e760eda1d8c73b07610ed639d83b48ea31cd43a8475d8e6e1d722e6c7390b99174639c85d08b931ce42e445cf8e72173a31ac61b0c6918de30d8636888f015422344f980aa13e2610c6b318412ace0288ab297e7013c7b24b618a462fca39ec6b116c102ce39e80b299b701547c04cd7852e3e0a449c6231125332e01f8f10998f01547864cc38e823c9a0c3c741030d32fe3a18efc997709dc779425f80a6097a245c0550915123e02a848e89130154244448780aa121a246c05509191d7e39f875e8ec71cfc3b14241808209022ecc7410bb1175e3a085d6878b1d0c1e245dd8e8217722eac7410ba9176e3a085da996f1d047b947558e7a1d5210dc6290435112e313844a8ca71894329414b80a2052a0a6c0510299053e028814e8193013c06440ad807a02b2098c03f0261052602881488c7b188c31e46518c4a1942327c6250c9d08fe020823e848f010412342438082090a122c0410489119e021846688cb010c232446b808611aa234c04308d111b6021846c877b1d0c1de43bf8e860efa1e0c74307810f0e3a183c28c7f188c31f46418c46190227ec04f09f92e7e39a8b9e99671d047ad40218082008205bc6ad016d20063598800995f1d047b14cab80863a8a3b7c76f0029329e032811d0f4a1e02651c48b0c4e11243794c9f8de604546454c958d2a0a9c15286f30a8f15142a3803099171a546454c4b82be312a645c693190f02547944c7f98fe389c21b8e2098ff10e421d8e5298db07140df8089015913f607384fd18d931c614b80e701da0b7476a82c289f313e4223c447091131b604880c89297189412e894a98d3188c31e872b05022fe2630c66b0e513156352822905652e7e39c8737173d121631286670909303660680550b35311e314869504860b0a621c61b0c3a2eca615c5b50e59308617f8b4c971f1c343878b8e97bb0e4c5ee4c1d96aa17cc5c14c199d42392c3188e9c982b16c43964c0d8b36165c224848898172d542f88b96980f12ec062809497ff05b40b5872c97f31ca4395817907312fce257850c97c314f43794bdd872201e25e5c66f07221caa010c06b0042090a5e0cdf51d2613bc7474b7f80a2014c1b84b618a461b525a6c5250da904f61c9813d06d51b6617286d8960f16243964ab18c3621ec3f88635065219541b9872a955b1bec350861b0e6a21ec3f888b30c6e0cb42ae875092d718944a54761924e25ac3b3876091cb0f641e688e48ec302cc4b787610822235a546c5e319cd29d63fa87e5913a1f92507c4ab1d5927b601f8041186e33541918d2a92bb1eec0c0494b8cce1942497c96b0ece249a491c6670da1100e2018760924309d478745cb8a6a17bc2e5483f913a20fa48fc5870de5239e11488e691ff0c14194431b86361bca473c6a50c361c0c1ea830306ea18d443fc32910bb21fc44e87f4906f0a441e58f66900300f402082f7052e0b0a3e4c87d115a1f8a1a9c30306ea0d4a3d7cecf0dc91e5e184838f067d1a661148cd48c97098c6854649859e0b541e2463b80ca2a3404f461785420ffc17145c78c121d7a05bc6230cd618ea059c0b312d602dc05987670e7e25ba267c5b10b290d1644e887e816f249c059c4cf0b8e19bc36a88e70c961a6442e8649197e185c37d862b0e321f2405b87af0e5a32ac41b807901960bfc07580e5068a2f2c5fc831d008e01f4059879b0f2e22ac45788011082147c0318061071520de65586eb0e3205440b681730b6a315417b8345067e0904779802f19460db4234834d1246031c53b47af8cde1c9c41b8079072e0bdc1a2c74313b20fc465740b78cde217465f8743016e108420d8cab195e1c9c41b87ae816f19bc42e866719660d14393883700f205ac62a82d500922fe406980b71d5e257241bc0cb01d603944ae8bcb17f2210403e8733808e22bc3cb80b2868b21743968cab11fe10b465987670e821cfc39987430b6605b42da8b8518aa2ea456c8b99106e1c4c29a85e11da60d1442bc40b153d1f2632486170b8e19bc26786d511ce192c34c885d0e7e1bac3a189a10f9232cc48f84130e5a0bec168807902da0db23e4c66f10ba32fc210841b195632bc3938cc3093e1f245fc80d30a3e248442047c98e8603943d7c079072e0bdc1f840b5808e02d2324c61711ce171c32584cf0d321b5437d861b0f5e215c32484391342058421c87c9182a033c10287c1124322bc3cb8885808e02da3e4c0c715e5192606e88e70c36171c32586fb099e1b5434c86170f5e215c0b084390d42199c32a8719040a1f143e387c91156226c43a8801108e233c28f876d00c6124c24c83890c661c4443d88c3110a2c4c36086488f5f185c2e3866f099e1b54473864b0d32199c315872d05f601e40b581511dee248438c894b1b4a310c63680f9125e))) (q (q (ReplayFast.packedGroup 6 0x41660b985b89eb71ae47ad43658b120d9437950578cde1d8403c50559412284c2f08a16a0a7033c21581fc821f0c8c115410d821e043437944e990661e82270c4e90d1e1382489c0dd12261462828c317054a0f0a827c11d070a20143d55031892210f408f903108a94136323824ca0971ae431e504981ba1f140ff50478fb2092a809d0130efd1b1e363869ca08b10cc1035043866e04c2820c7270ce2190439386ad0ce140fe41987b8a07b045c19185590ad60cfc52747818f021fbc175503b88aa209c3ca503980ee16ea81bc1350022092a81ac18f0bad32de2598cb6a06710443b15031904e1eb2399c0830e6540be24b8782a05b0c241b44f1d828e3c7479c502b84ba1942814c68f0d360b0226dc4d509b61a72813c15f01f215e409c5025841e016402d87df100a1f5c12783870cae08b27f5c0e11fd5408e31c846882230444379502181f2047a031c06100ba018c11587d70f561e4c80fc11d0016026280ec4370715406e3eb8792a03303ec08f5017912e40563d890138f4a047a808c5c10f79403e3eb87aaa01b0d34107824ea00701f4801500b9f5a1e62804c765162d3f4608e8fd1026d401e1878030a00b01f405a5003816a400c3cc47bd8202060c09b87b30f79400e7d6809aa00301fc04c81830f761e2a7ffc08701c203227fec6ef06d93fee25c86010bb93fe613f82429fef04bc7fac33d06823fce14082409fe30c0c1ba83289fdf05547ef81010f361ecc09b4fed808601e27f5c08701593fa606384129fcf2db42f08b949fcb27c41ec8ad69fc717bc5c94fe182e20cd41d14fdf810602d228ec7b30269145e28b805d0a39146e131851a9fbb365468186471b71198e3c088750cc5205640a87b89fb7151c2cb4fd98de2165a7ebc11500613f56107822a93b302d40418c5085770aec12049d7989e0c94676489d93b222741e683d713ad3f4e021803d09c53f063a18fc09f970c447e54fd18f4a1ec27e7c7f306553d9637e8f649a931bf46a44f8b8d463e2a7e6c7910f513f2e1ff82a107891af625484d287cb1af41f287569f9309741b84fc78216052a7e2c38f1f6d3f0e35e87569f830c443794dbf8b3e36fa7dfc2290e0618d27dec30311453eee34383b69f73186c4514fb786120cf27dac38f0e593e9e184838f06753e9614b82c49f470a5c16f4f9981aa027a7cbc53b0de53e4e11483289f17114c31b4f87847a0d02482c3df061624127c2c3df197d0efe1ef83be9f0704bc19e4f819e6e1a727bfcc9507851a0634085c89eb31bfc3548f589ee7021c0184f658d4e1d427b1c6a71a9d3d860b381489eb708f431e4f5987b61d427a6c61d0e2a228a1dfc30b077d3cce7ac81fc9e4f1e0c3cd4f2580ee16f278ac30107793c4e18383b09e231fdc3724f0f82ee16f2786c12f0ad13c1e29d85689e0305d41d04efd88ba159a779c30b0679361e1f18d869dc308f435c86409dbf01cc2de4ed385220c141da4ed18d7a0fbc3ab43b387960a441d94ecf82ee16ea757c29b07793aae18586f2920b0a841e1451b920a146a753c29b197d3a8e1538f3c9d4308c41604e53888a1192713c6bf015613926dfc6550e5136de29e85669b6706647974dab8882121a6a2c53d1a8a118c2dd81730ad93696229855f099a367e41c88509b371bd429a85a319e9365e29d85669b271154413806499eb114c67a4d8b82f216f26c3c29b0785360e1ef83c29aeb0a141cc4d718f0235b63ef824a85c30b7c170829f04bd357e15083bc8b9b353c2e64d59845225825afc6a316bd33d62ef8cf5108d35564628865108d353e78987509a931aa43a84d458a7a118c2b34d3b92721dda69bc08f01911ad635a87529a6318cc696c55f1a4f214c4404d23850e01e268fc6bb0ea5345e29a85e31a2712a42e44d0784fe091a680c52f19fb12ac2e44cf58abe213c4334c7189521732623c7810fde0bc25f0c5430ba92d7e229863295631a843a84a2b8882122a423c4a9108d25863818ab091131cdc44448cf8e6e258231dc0350c75230e39c8f1491631cd476948af85ea31c2456c623188d22ae5bf8f7e90d71cec43548a98e823a9a33ac6751da1229e06e8f98914b1c4c7b0450580aa141244ac0551129227e3a18eaa913b0f64515489b8e822f82201c73f0805226639f8f328c931d0c324489780922d7a2e3c73f0b8d224614288968b971cdc2e5487982d63c1a423c7391e490ece39d83b28c67186c319411d806e0472116c039045908ae01c822a88af00ec22b44558076115222cc03b08b1027601a809c813300d404c409b806a026a04fc035013d04e60248138826f012409b413b809204ea09ac049026902c602380b08173011c05c424d80960932127c04b049d092e025824a824700dc091445b8076116a128c04b04a1048601b8120823f00dc08f4479809a11e223dc04d08f511de026847688fb013423e47cd91861f323c4c8c30f111e1e46187868ff3230c3fc477591361dd2411c89b10451f5644d87d48f23226c3c847ed91361fb23cec89b0f3920be44d8846905b226c417477391561dca410c8ab10411f7645587dc8f6722ac3d947a791561e9a40bc8ab10591fde40b87f6887f21e421f485390f2214a41dc879107521f644e8f4c842322b410847f3915a1fca427c8ad109d21de456887c902b205443b4871902a21c2413c815104d) (ReplayFast.packedGroup 6 0x5a47d94359860e0d647ce83aea13f427c22a4eab8e863aaa8e5c4111eed4726186830f1e6d3bb66c38eed238f06540c88f28a2bb1ac4257915d16c12c1e2cd8b070b29471631386250dda12242ca51c3957e24e405a800b026947061888d5ea37f189c3118468a37b150c2fd85d4a377176c0e685d497c317f45f0501581f24052810c153204146e60b58361029146de7ab885f0b5946d6356863c96c718c45b151b38e4a0c8c52a51b18f061e6c0585127870e449c09a4eb780fa46c26eac0cd1ba91ade35b8eb6a363033404d51af824e16f26b6cd6d0f6d46b6107824aa357260404d51a9803e00640b980789f8f020c7e350d383d2434a8d3cf570f8e07fa8d2c4fd0d39468e32382508227149c2334111822604428cec1772339468609c90e1a07e11ea813c559087a409c87084588c7318e4338509fa13e169a1cfc1790e4e0e7a8cfc1790b71467600f80191f65466e2208464a333075c106519789b214a28cac1770b71464e06c84c70135464603f809aa2f7056c8bd518f8b8226f25f5c15517d604da8c6c28900f1462e29e85daa31305dc106518782ae09d409a8389224f20143db501582a640548935185819a131c2799002a307033405a51818cd61ab4368517f9eee18328bec7c3040d45ee07c8f02a2f3040c0f3814aa2eb3eb440f9174a2ef14f42eb517589961154007809aa2e70134817517186163be28b7c019003e01e28b0c1df22c1407e7d6901ea2db132c04d516b80e616ec29d85bca2d303c429451678886119a8b2c04d087a364a8b1cb351726178c5d1501982b64062046c08b011a1a728b0c58d16c943460b6858d0b71426e3a785e8a02709dc84d4fc789de02d27e1c037202511e621e864708f1300e35990d096cb05b47e34605892210f423b8455103e20aa235c6050ebd0fae1f58fc2888b1114235491998062d9448c4c03980624628afc6010ba94576167869ca2b703ec2ae9030a2b3077c7e3501b8af204da26ac0ed09aa0234056409d813a406c7ea515781f60c8c08e512384ce448a8aac7df049d454e0aa810117d604d2619c11f1866169a559c10b15654546131820f0459453e0a980f9202d4536294914b8d62139a781c1ff1e06047a8a4c0830161451e6178647187d45162bc8c7aa287108c20c8d0ea283450468784351a554506215842f1a1944fe0478f289fdf033c7f7512f8d2a44ba89ec38f216d44ee02880531ff944e60618094a26f2abc1fd83f714f544d6028810b1e52062c0a45133a222334c6958325186944c60678c12a25f0b1c88c82c4a25b30a40af8cc0a257191c521512982a6449e07c8134a24b1bbc0ea81cf06e1448e1a38384a21f442c6c784991b59192e887864b19d944861928fd4a23f058c0ad8c44a23b035488dc07f0131446631186291ff1445e06f80d1182544560eb82e2a2270c945274a23869a288a888d111186e0c7c616511186420c8c66a510f84de09a4667510d807600e466e510b894212746c0510989d642e2883c0d501ba2f7a80fc7a5203d441601b803b1879440e19b90b6a203012c0238bfca1ff43fc69482651a1543fe139826919dd43f63da8136a1f730fc2bc8c24a1f303ec6254b9190fa20341da47858f0a2e424a2c137128a169a87bcabf016143d606a807f013226064c081fea1e713142aa8b28a1e3124c3bf50ef86fe2892876c6230c4a43ae1448670a16f188c31490b6a1d33b343f84c89991232041918c26a1cf140424450e58c6232d2871c155026d438641187b4a1bf01340248c66a1bb1bb431286270b32165c27f8488a1b7157452750d9a1b21c7c3908d3ea1b3352c3918db8a1af1bbc312862904be10341b550d58c4618a414182429a631a8c2298d30a1a7140c7ff50d185fe1b52867cd1f1955433631286270b16122a865c0ed0da9432617e82890da1431e1a68c52a15700fc85550c58dde102c1b550c399da313c1918d4a80cb0194413845aa183073c1b550bf9a9610d469450bd998a350c21a8d20a17705e403c828505020b0a85cc0ed0a5142de1408242a16b1c0c318832894af1d6458f8a56a16732a464e8323185142c68588ca9086e3292858c439087634326dacd9d1b6a15e463b50af85ee1b42856c289073142ae08280891e5142a60cb81930061182e3058762a14f17bc56550a58f0a169a851c69105bd42862208468a13f208c42f45918b221bca84ec27b04bd332e0b38ccaa137084c11f50998c820a0c76050978d7e0b1a722cddf1c8a0ab472b509581d603cc27150938d62149c07484e4a1231b2c34e508f80a2013c0fc508da11a0f0a796c6f11e59423634d82a5054e22a2845c5350ba142262299072805700ac12150878cce1b3a842c79d0f7d420e357908187c21d5a7b1cd170bc63d8a83fc2291e21229630e88a48ba71bc42e98ea907893cb62ee84bf1e593cbe2e98f2ea00f0a6414e9006a0fb035c17480991f5a1fa247fc38111fd41ee18883bca0f31a0c1d688a08db31aac41c87e5099a0acc28986d8a0ef21f43e74f119fe20c0c7885075868a21a2839c633099a41c641d8880848f0a0c123506f8a7e119a836c73f20d70c24379506985220eba833c463016d3a8e37890511d460f0a832c4b3097a119a831c23d0d720b02830c0f10419417e187812506790b2616482c504620a74018505d8a7a3c3282dc38f1df5)) (q (ReplayFast.packedGroup 6 0x18843b58baea52b062408a527d837213928edc0ab0381457630e84ab24913c468ae873c9dcb0f341e58a169ae71dac56b4d1f8e7e3b92569c61b24ad2b2e35d92008e131c243b591db1a3e271a384c76b0d621bdc94d8d73252a4a6439c852f24fa4a843ab86b51da20f1c1f38ad313e22b2c5398a310c3608a43848f10a5432b5c4e384091eed49f6900927d15ad35ce3b5929b0d6235cc3a9929ca53f294c5c0920f14154a7638c854f0b6e29845c189c70702168c949839b153a0fd42088e629ae71c642a7876b253616dc35886f724022e5c5c189c70a5e168c3589201113210448fa8a9d142e0fd46b99256a5371ac42e38f77138e0fcc900898f0eae1ad476883e7138226349078996a5332e5c567929787ce1d5a2fdc5fb0ebd4a5620189972527103c7bb52918d062282947c6091e754a360c68fcaa3eb0fa47a051db8c063f4e0c791f48a9712cc75e8caf0a92152c8ed869c80db010c01e806d229a3f4a736c6b10a4639b293ed27d138d4a2e18583df1abd4a2629184af09c53d0617b82971e814a1e29184af1c4d4a162078762a5032e0c4e3840f2501160e0998582a5070f9c8e04d5f880e357a1c6c30902520e3419e52818c121d8a93fc407243949f620483bea1df0e048774cf58a5e33d2482c199120949ee30e86c3095621f275fcebf0c7949e61888401244a067c5bf819b1e510efe0c683be966717942f08b32a4ef1a4c3795265860e1bf49325275861632546c15273a3ae1bca938c6fd0e6a1b8629692408d071a0c37083aea4df12e42ec52658a5a4992936c76f0f1549ae1c7872ea45717849154d838616360a934c4050781499e3ee824ea4cb1c5c458526386ea0caa930c05300aa194a901c52f2405497e0bd85cea4bb3ebc28c4acd959a07fa8d5c07f01aa46aa92dc0370076158292cc5f710362102920c61d2481486e189921a863700b4017831aa3b70a8c8ed4d279a4e18da92bc73b060e20dc38b87aea4ab09648164fc988163f22929c40b1e3d03d605f80f4a4a30fd47894f5183ea07cc05f8f50a0e341c435e524f8abe214c40c48ff8d560f2437b822908a623fc42e8636a49b1874361887ca497150c37952498d861df235ec5df0d79491e18a8030a48b0a441e482b314ea23fa6edc46909c137666ed84c51bb1490e7bc923aa4831c4c451523b8bbe48ea824c7832091480e25585ce834b069408281c487530ea44514e539dc2394c9014e6d895e13926eece6d098e3772771c6b11dc548e62ef92389f7b1c2c7de523f81d602b291ec6ab10f9110e22184c09d4f02ac0e244dd87ba3a9a26bc4d709ba1a7291cc70108a648e491dc52f247533a61a2883919d148ee25485cea47341d431b5237850a0e8291ac1c501d631b28e0c3ff238148ce2218464a45b101490e4aa9a45a29b41ba8aa8a46305cc098522f80aa120c0184f1b9e36173a916c38106fe28a2915c52f0b9d48a6028804f03ed22d645a869b0bb1489e16d8bf305c5224e449825ea1331ce429788a08c83190484c823ea44b0c4420083c4a4470bdc7905221854210141e2521f8d661b52750c2991d412de63b5876716f148761508cbea11b068c846414b8206052a31ac2f70d661b441608655043a18d290dc29f04b2086a31ac6a10df618d290cd2172152175e2eb85d90a9612fc01852178a9212f42ea5215896602ac35f84e6a4270c2c6c352118d660a6c1604b918e762e42907c3c9045241a487488fea41b0a5c17b86b305b63c24160520b852e425e359869c9ff31afc84b8ff90589173625485e30b9941a618283cf20d148263ba87bf0305481e381880d10160d143f986350e420ca27bfc7431efd222630e8888919f1874467509f8936427a902d0cd0de545962489164a24f055c893409d84c60272781c15b1e05413e0ae904e992b1d0c64a4ca380aa328a461c4a9118547ae25191eaa3c703348f151718e8645c25f5c10117d545d613491a2a04f125481350a781aa45d283cd0a7159d414e0b090528d0b1a1483c50418512410267ac70119e922b634588ac9e0b00dc78251fb860e47ea8f2c15d23c93e760288f9ca2af05748ab4fc781a63f1a23cc49d08f1480e311906aa037056480d512184c64482864c15521e9413635990c8a013056c08f5003819a400a3c4c2692099043e136810e8c431da4804461f8c3e1e22108c62104211e1e3108786887f187c21f4639850618e2900c3ed0ead45e60b39178873f0a241cf515f8972457a7eac2631fa944be345912ea08705c4821502d871e40b2452c6c3114940160669004857709fc15d489782a6225a8ffc0d105de43dc3f340b38d1a02ca65dc041197547f606382e2a3f70a441fd83aea3af0c3c8eb51f99e563dec0c883c291ff1be447f4b6f96e22dbc57e4c3382be30ca7d2c2f71f4947de105820900f147d625985d896df1dac5b74f799ef20ed28f9cecb0eb93e260d381ad01e916a61428f888b4b169403085a8a3e313fc24645638ac61bca8f7c04902b21e0a760cec1048147b6073850303c634da8f5c27523d305943c151e78d661b4a8f2c3230245478e265900285e310ec17851e18876081a011c04301da136403c802308cd477e3f687c6a3bb0a1c7b751db853e00c28ecc4eb0911475e1868030a3ab07fc8e9d0f70f8147460798528a39f140c8e6c0e70a513ece874832a9f3b) (ReplayFast.packedGroup 6 0x457a770c1170ad93afe3568fbd0cca3afa230c3e9025e3b849618f8708c2401a965c0f91f85418e14b82f707d2418a964c4a910f94b1e1e883cd1475457639c915c9e931d0c7a44ee38e823b8a962c0d122914aa638792a8a53b1d0494e4f8b8e023e2a93cc69524f12d7e3808b5e9f7f1a947df503d86e640f2961c6b907d204bc770823d058e3e1c23080a123ad21fe3528fbf045221fa960c6b10da1110e0bc83a08123024422146738a5e178410187510ce619dc45188671d592b2e58785e10bbe2c8c5658aeea57f031c28852bd831e07c27e8c0f91fa1476e0c791da888311042334fbb9d6621947dd511583b24452857c6b3215d477e8ef81fc928b05644a24fbb9f76174237ac6f5060e0dec1149069079e49244054d559aaa1d72765d2ab0be23b2a95dc44d0ad94ae63db8136a56f0a5c17b82daa56b3db4466880f0ef614d42f7875d0cfa1742959c7650ed24ac66d78b16a55f15c43de52ad818e0b72955c6c50be21d72954c6c50be61d72952c29705b9493e34786d08e0f186c229924e8d6b028c0c581c0880f028c25a84e487df059c0a643c187820fbc38386b487df0f0435a83ef0c42101c58c46b58782268435a841107dd1ad61e08aaf254a0fbc1f986b4a54b0f04951c62116314a7e25c85d4a53b18949255247803e491a94bc7c104014a2635986d0a5073da41d752818c462e927b4cf690ea149263f9832880db1ac4021803d251201b2923c06902613f3e7e788b88d0301d405f82e0840722e445988a310c61a02100c20100b2080a922c21d056d48f645785289e9f148c7a750e9831e17627dec6ad1f79420625c920a8e0f0e9438343ef87de39bc840465d8e760a44253923c87df0f0432e8a7b155e3ddc58c83fb07de42061e08b171eee1d9458c43e187c232fc34890808d131a94344504d99760db2787c2291f7e3b2642e832c9a7b0c141488229076a43a4196465d87823c3c32e9283155d1c1e7378aae8cbb1c1c32e83f31e1e1ad61e083ef8d5e1ad49008b11146e1d5c1f789f70d4a413232ecf0f1d920f0437b87190a9e249449486af0d6a2c449008a370eae0f1c1f789f70cba14b45818d3d1341489e45188670b91481e7a2869b05bd413618283cf20d208a4903470787821c1c58547cf8e6e187436090768e0f3c3c1e086af0a5e24a44928ec90dee489c1e383ef07da27dc51b904d0cbb0c1414887070e6e186c35282290f9e1b941a287e50fee3efc62a82b70652197432d80d70706222a913c7571e1d46f605782e2a1df3b3443d504d8d6a2c42787cf0f07822c5a7dec6650da13d1e3a086b10a953c3e3b28ec98782226458c4e738d660b0a731c6f115a612f42ee4d7384b2489a69ec5fd1a7a063c0a38ec89a831acc16248158c3a492235dc5ef1371180e25991bc8b4749c445c43c18d76168c1f292990d76168c14d8d4103320f8c20383c08b47168c3b5860315ad168e35d85a31da24a622d1c76b102a22642d186039da21aea2d1c60321de1c641cd854f0b6e2a745c183f50b464a947314d5b8bca22c269ec543028e17f42cb48159a821aec768881495a70c4c92346038d760fac35d8d410c0606649094603a5322b4c6a08d73079a180c4e34ad395a64a620c3c18f030d2b4e35d83e915a61c642a78fbd0b6e35cc3b58a9d17060fd42d192a51ce52b4e35d83eb11324a6231ac2970c6923fe2968ad2902b17ec94c46038c0640ca2fac8150be9176625c85d88d77356c35d8d3d1e1e0f9c1f687690d6a2b6450c8b3b14c623fc5d245d98c0217620c3c5fd030d3c3e94c8d3d9a7a3d1c69e8d411ab60f9c8264d3d913249146a085fb0ebe350430189971a82180c4c687190a9e16dc6ad83f121de0e6c35d86f70d6a4a0429685a31a7a3c3c92b8a2511fe2a62940ca9107ea4a7a922cd5b07da1d7c6a0904d8c063f963b589c69f7b17ec6a0439d9d661a0c1ce4d5b8eaa4a6479a8d5a9e1f29fc596852d24ad3b2678781f29ab7356c3aa92989ab71d543b58d410dee1c642a78ee515ae285c2fd85b7170614b42d18d5b24ae226454e4d9b9d9a41a20a5c167029535063b48d9b1a824a64737c6af252d35066a087551a820f9c6cd4d419d921dac7378d9b0d761bdc38c854f12322e5c53084030e7214bc1c0839b153a35047de8867108e17ac3af4ec9a516366a737c6bb16763cd46cd4e5388163b2252ec45314b9366e6cd8daf8d5e1d4a6cdcd9b253236bc3b58ad7253a171c4e34daf8a9e1aec48c86f70e3222643b58a9d172e2b5c29783e9138e285c2e385b71706168c6d792569b374a642a786bb12321c646cd8899073643bc72e92a314620f5c56b4d9b9b364914772854f0d76246438c876b086610b44e385c70b6e2e0c2d18e6f1c7641347804d9ba48a3b942a7873f0d76394c3af85eb0ed62ce45cb8ba31b364a02772cee51fc949162a786bb123249143b58a9d15ae0fd473a92a58822271a922d24525230fcc7bb52458a9e1aec48c840d1ce9483e2f88d009df7148c3694eb98e763acc9484b61818e2d82384c40b1df51aee35d8eb925491aee95286bb0e124aa43b48ad914c61ad43ab8ba507de286490786a5045210949224ecb9d9633f2954cacb25494a9e2938ee8a54b1c2494c5099a1322312951c3cd07922982950d2a114c20f5450b52a187ae0f644f1529b939226f42f889aea533)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4234cc3db0d31044e02186230c4e044c5ee49159156245434592ff0ec22ee297fc81112692ee632a868b0d9e03cc5ee49158caa188c3458625176a262c4c38bb70cae2ee436786d117961cac0798914a5fb1bbc1b582d11ff943968728c9ca5f706cc0d38c8aa5f34b5c1b652f783ce322a97ac2f705854bce3458756a5e32ed41148a1ea5df00e41368f32962b1a4c3458b14a5c718a431392e2a5db0c141e88328a5d70c143e652e99862156468a52e78d1606dc3ab52e5845227ea8eac62523a94b8e8548caea1831bbc10681d5218142fe85f8ccca5c306bc09381b919154b7e37782d505a60da28a0d141195a32a42148ca48573188c31482b925bb09fc12052db86ce0b7a96bc1d104194b561828703052208a462a8a7506514ad667386311b1140260059008a5471cbc86c89c4a27f042c89f4e539ca62712455c8ab1631188631089c494db29b4533865714d54a7634886d09d2b22ac9518e94a44b0a9c0cf9224a53312a42558ae4a4ef0f044e252738ece2dc2925c70d1d953f3e7e78750a45b16c43945229866a0e6290bc66f00f148562a191f29ebb12bc7ae44fb8d1e13ec36745d789164afa0ced217033a175a327c6670c9d481e38883f906a547ce02880550b39475631384889ec3040c7b04a8784e22a1a8dec2492379474629a92409f771c3c95a45ff8a7a17fa1dbc5ef0a6a4ad47dd83b720e3231433f875c9cc7225494e8cc3097e398a81bc3050dfe4a0a326c7130c99408e3a08693097e49ca2eec74124ee17727d8c70d0eb93e968348bab9d6a4aa24e2c9c51b5e2eaa58ac0a309cd27164e28b1523961d144554f718dc62e427aac6250c4619c279cc8bb068a3efa78ec6a30df63c5e2f187508d13186c39d82910d113c461418240854b0c5c15283c49d2b3cd458a88ab07ce1d5474a4e9989622eb2326c6c30c993a564558b149d2702240184e8f8e82492a746c041007e0cfa73bc18d1b0518ce228865b0c65399e3598fa49cb31b3c8e886d09ca70f045b94895912a3c5a159c2b701ae0aca4a6c16301ba2532728c161040e391e7aa83849c3b283c2f08d4e9c2b1c443ae4dff8a5e114c2ef85609beb0f7c9164de388a641c47c547af8e6e0c1c3d78f189af71c447654c618bca2d7c45b875097831b2434e495d92ba1e8a5d6c6b11e91172e2f791f30b9529a656e8cf51571234633586d68f0b211c83a8f8a8bff12e42ff85d48c7f117490a45af8d5a19ac8c08c610d9e3dc439545638d663ec223fc4b9257d07de0c78cb28127051c30380c70816394c0fb856308fe096412a85a11fb6165c04986f105be22441b545a182ee01e223fc40b0c0e3c7479c91fd08fe0a8c5694563818e03c4077920686bb14ec2d88596859f142428580c70c2104363d987dd206d00ce03e80b0803710ec2138433087207ec72c8e671cee043400d80cb01d603946f18df503ea01f40d78dff02b6475200dc1fb24520a140198e9301ba006c74a8163093e07fc3e187c50f4a2b841678dff0ac60c741ae816b0b41158e091811d0ab203e47468e1500861e321aec16303fe1f1457083a30e3216bc2ac8fed1d190b3e0d783351fc207cc38c8ccb0a9e16ba00dc1fb24520a1400d8ef71bfd006e0bc8e9301ba07ec9148285006e056c0ff87c10f8e2afc167801b0b223a3424c807900820b4c7238e5104c6012c7ab401ba45237d40fb88851782163c03c801b090d0b3e3e08abf02f20a1427580c71bea02d403e8079007a378a019c1fb24520a1436586cd1d320b3c74a871f006605c40b585a11bfd00ce0fd92291d32128c0b180791dee010c0208033007a37fc746863f1c8e378c2ac863111a209bc06a8784859f1b3474c86cb050a16a477b8043008200cc01e8dff1d1a18fc7238de302b618c424e88d104de03548d3410d884e10ec72c84331cee10e47338285059e158c6ff810d02d605e496a8e151d2a1da407c8c4b1d1a0d742a78f0286bb03e40ad8d7b1af207fc96b87c11e2224e48cd901b1d1d043621384391cce10cc73b843b1cb20a142b18dff02b635ec6bc835d063a29a40868e1501f204743d287c303fe0b3e6bd8d7901ba033c7498df5059e1b2c8d2410d821a0522534c427086639dc21c8e67087639641ae83ed071e1d8c455d29917561d9c5d6435d850a158c1cc83a306ba378c15e81b11f9616966d783f086bb0d0c6ff80d51c3a3a5c1ae8e1502b607fc53491288b23010c02780e50b510d7606a871902b600dc6bd8d7906ba0d8c4558e510ae2408c74a85570b4a216c7d687a52012002c8b68e8d1f2e1642811c5890de5387604b81fb037916462b880431d2a012c02887191af635e437987290b2215148ee8e8f20463a4c2498e4704c646da2b1cd7b1af205c40d783351fc238741cc83430372378c06a91531c2a0d740a58ccb0ac64b6629d85b10acd168670a815103f607dc06382d3059e39442d092d71af635e406e80d51d26378c26d8feaa5af03e40ff8f030f82156449c8e8d026e406c2b88dab1d1d168607c8049006e0af415c8de31c8e035413181ff1e061f043e289390f06168409b52d58ec62722969c3e324d14b465af845320e14b3e1ea907ea59b12bc29184dea5871dd43df8180a4d30a840c692689ef71ac491086ef1ef63d22924cf5907b608a492488b899fb14d42f68cfca00f45744594fbd8a7a) (ReplayFast.packedGroup 6 0x2c844c1898511ce008c37786230c5234ac6a6837514d60cec19e8ed519e60d3462f8f61020607740e881e722820aec64553479ec24cf29a2c625130626141e58bff15a94d0e1ba93418452334a99fc1d521614cf662f834d19e5451e8a38c4ea6771a2c9005339a6623642997d32f19714cde2758cc6a66b0a1434986ed0d1613942b480eb1ded4cce24b84951b714cc66d6864719fd4cbe650864719994cb60f282e2a65712742518d84a65333748a88cf8a6474b84665531d8c4a18a484e530b891235fa97fcd7f0c62337a97acbd917c615645e14935833e4882473c8e700461a2c36882850736480497f893525e94bfe473872911554bd6473868b0da21b3c07985a90ec222aa1cdcbf907354bc68728ccca5d310c42198ca4833f066c0cf52dd824a030c794419f833e3ca250ec6950dde1a2c1e181ad143924fe380893ea3a34ba468e4bff8d2a1bbc991491b87ea246a473d0ed0c4a008c314828904be195434a86230d1625bc4b98ba5153e2c646019217072e2ffc86a8a6311ce286417b8b0f0581300e34a868b05f6300c16e51b982d645bc8dc50ef83aa3b5a49ac935219720444c54fe180462a7a7c2cfbf21de41a2630ced114312de656591d10876345468e90f9186123c647788f1242d275e34586d121da42c24bfc2871ea924563458752804736bc01143a38c4618a496e414597b213246c0406d994a0aac6564023963222ac011898b00da051434583a324f203ac86543a3804605141c78a6f227a01b448a868b0746275c7c28d668747008c0a2838f14de262c0368915215606e434a86ef1ace0f0c1e48ae2804701b40a2891500460e8c4bf868b0da200f407592ff17b90e8e876868b07460a1436843a382e21a543778fe10746359c1e68391123a06b41e14391807a1a5437790ab0786258c05081251e51008e4558b7900da051437686230c4e0e441c7839300464c3c7768c6108d21c9c2b44b7980da0514345897f18c22de41c78f858da23bb615e81b11f960fc25bcc97f122a363c62786ed0ada37042ae8b7898c301b401e89150dde188c34586291ace0f5c1e683d916fe0d0415d86d096ff1a4c377868b1466240c77689e892ff25fc8e0897f00da06c47e5497f828a0a24036803d06e6188c876838f07262dfc17280eb17ba25fc17b890311e224744b192d496ff0514036803d0d2a1a2c36a80ed16f62f72546cbd51aa2131c6ab4963879a0f644f9406d80da22aa49fc6a118c101b60368145122a188c345913d07220e3c1c9893f12c60aa41f892f107b2359c66a927912fe08a44814963828a01b489e838f127e1a5434592f5028a0e3c48a868b11e20fc450f9279113a359a49fc6950d1624fc17d82c307e2287c44e8d0f0daa10ec0788cac927f0aa41f892f107b233545ea82ad05f6343a400cc3b175d01b637783ff1f962dfc03691c7100223ba036c6ef07fe2dfc7e581450d261a543118f850332471c03690b71202261c4bd8963127e08a454652798726415a601c0e70da92b2e5e48ca5055a327250ec2c712ab23c447791c691cb1dac50e414591ca25548588c0311ca2554985913b0dde24cc0a2833f07d204bc0dc89fb16024b8c5659318a3a3320464282ad178d05164998c0311ca2554985913b028a2c3c1f8927913492c3e37686950dde1a2c3148627058606e405081b11fad051651d8b230e6a188c58e86fb126618945908c0311ca255498583c722761a5434586290c4e4c7416180ab07c602845778ab525c600c41828b0f028a3c7458491d111714c764998c0311ca2554985913b07e2471c7e5530b8dde188c19d9141163a4c2c591495591ca300c89d86950dde188c34592fd12aa0cec98e8b1d164624cc51d913302063ca49928cd5045227ec993c0a1058d4c9651d89330d261bbc34592c707b62ad477689faa63b4c34654842d19594c36219930c92ab0bdc601913b0dde25541f88e8d067e06bc09281b925be322a4aac3c72276245434986ed0d2a188c1ff8fcb1f0a06bc8e3806d0086261c480897b127e15b437f86a118c22552472cc03263a0bdc472907b03563f2a83dc6ef07e206d419f48e5a63a4c9413c82f725fa0b440b480ef180644ec34a86ef067641ec4728078a5e3188c5918a1f14de2b8c1e592f119a94c9698e92fd02d21bbc984836891cb261c480893311ca27b2991d1c707854c7e03a8f54a63b44ec377868b0daa03c498f931d06da4b5e0b492d6a63b1a2c36886230c4a4c7413e81770e5a19c298fd13b263d4c8666a8d0f055a2f5298fc6ef06d60da40b4931d8c461a2c31286d50da203c413e90570ce14c6e34986ed0baa4a6c6de53199a42339c1568be4a62f343466982ad17a54c56136827119a14c4e226856aa6233364697832318714c3e34586d49807188c3148c0304fe0bdc120530d887234aa97ccbf7180a10ac6044c0398062ee41418f5498074be439580412276188c34586290cde3c4460186d500f22ffc97e52f98e5a4be439586cd21622c6248ac655122a1cac45552f9808244ec37780f102ee01e413b92f906d10a2e12a828aa6171a5434582c1228228ec34c89fa89b313642334f958c4618a4020827f1f2a09022c7c6250c4e163c245530981de4b5a983cccf0c6233e2982c6930d16137c9718918a607471c1e253018aca46fa5dcc68b0da1245632a868b122a)) (q (ReplayFast.packedGroup 6 0x1894313918309d613d498549d3806a274469981af2206354466e82b1013127463d986ef0dce1894133834d049e1e0c09d857108e626966518d7e933303dc64780fb020230f4632803f13230144645498b84ce0d341254071981e0334019879f0fde261c07b80970c4a18a4029825f1daa4c74472807104c233746998d1519160ab40e582e9086a32d24c3c69505c6239416f498583163ca24bdcd8d12c31d8c4aac75b004524ce0b080db1237477c17449038d2a4b6c1c84901819e036c60048f18d2a1a2c99348e7807e4bea46ecba10ed22c421f6c03f26450f8613e8f54833f316c0818c308047008c48183e1134a067c1f9869507c20b8c21188f11fc2239c37783ed11ba26441e28375227e31741a78cf088471a5421143e1833e0fcc34a83e10847013c02982e287c32c640cf8fe112aa246c1f988f107c2239c01186950c4a0fd45198ae307ae0dd4695890105ee0b6c16f8d0d1daa108c58781cf1951246e48d893292ab067c1f986950dde3c8a478c19f07e6008c34a862511e23b5416d893585ee0e8a478c02311e2240e1c888e5177123c647386ef067e3a347f0819f07e61a5416d82e3009e27a432481251e52030c4d283ed87ea26621f0c19f1fc20f8448183f516310f86768819f07e6239c37786230c520f841228b1907da23c42a989909207067c48184211569240e7f0819f07e6239c0118695156a109c21289991952343447282e319e2073c1a78c5c920327cc3118adf11ce18a4122934114650fb634a86ef033e0fcc1e28fe111ce0fb49a1895487db188c4bd855313a107f634586d501e2415a0cfcfe11632008c0fe88e5033e0ae41f688e70dde1a2c48089030e56300c17b83f1067e04a4865905692070fb4455490183fa0fb474a8baf10221a2c3b085530046239460188e70e561b3439686930dde188c312862720ae30ac2d98469260a122c8e386490a16185498d48e58c4a18a413c825e8aa72404029855290ff29ac65445538d2a10147c8890083fb239c0118695130e274c49a841303fa239448141fd80461a540fe887f05b907f60cf89350dde239c0fe88f11476154c011898713a6104c34a8b7b25b924d60cf81fd07be298a480c6ef126923c674689008aa7239c01186ef0aa60cfa472c02310ff0e445dc45538d2a2dec37686ef0c4a18a43138ed506720b7416d84130186079c0f08fd683fb0fb40cf88e70c4618a418e898b03fa2ed45918ae307c609149a18a1e83fb2ee44c5831d033e239c011865521aa274c2a983e303fa2c6455488e5216206dc98b455393160c741f6819f156a0fc41ba898483fb1a54011839105ba0c7486a86550dfe1cd418183c711ce186431186250e5a27b420283e311e22c8458e89fb03fa1c543508fbf10fe3c3c667896110ee0d343e688b918ae1d440b6814f0aa616c458048f191ce1cb418e90d506ea42c40db80e302ee4c5c47849ed91ce008c209933f156927a601f86290c4e023c082803093a71a5416d83911af9262e1d2831d0d2a2dec1f6819f11ce008c345862507e2261c4c28375164224cc4c582c3161e06e486193110722104c0f382dc93171a5431286271daa435416e82db1a163fa4209834d0912079c4b149878caa2ee24c2c69516f6239c011868b1a5e352c20990d507220b0c16e803d03ce2c3a4c1c307123b0a4494148ef9d9a25821f6c19f07da23ba481d33f05b923be63086231da2239c314824511de334c53181fd26864a02477cb1906ea298a1c8c6250c520dde13e825e833f260c1c8819f1a9907f651d92e51639067e4738d2b11de07f40cf89ed17fd067e01188e7033e34ac477890117fd067e3778695078634ac47786251d1a0cec19e819f1daa4d1a0fec8e71a5623bc01186ef1206317c48e83771d1a0cf47b0810303a2079c7948cad181201ec0b080cf03fa02c21bbc37714c524764738d2b0046104c0e884391959240e1bb88e71a56008c37786230c4a18a41a68cf304be3b5413e833b1ace1cac536437791ce34ac47780230c4a0dd41bb890319e60b641688ed51812343c66a9133123a32348558bd5055a01f483e491d810647fa481c8e71a560dec1bc8375063a008c3118629069a317c48e890300ee059c1219110923b0c744738d2b0c4a189c081911121aa359c3238d530916163c0a1872f13a5240e0a481dd03a2079c6468cad1812033c8a481fd957e1f040fe48ef80a2014c99e439191ce188c345839111de008448191330eae262c1ed83d1143a2472477c391130a3b444778933147627ec1e78bff156923be477890113d20f2c5ff8a3291df0f541e488ef17fe27ca4c2c98516fe261c53783c917fe2b8a5bfc3d707b20f344808b7e930b4c94591439187222c624b1cc5918f6191c63343918046189447386ef06763b5434a86230c520e44035804f04820bdc16e439191ce1bbc19e8695130a0f0c5db89630722399a5dbc6ef0d2a26141e180230c4a239c19d8ed5176e2b8c76883a322820b7416d81d508252ede4c2868b07961d5c47386ef1d1a417c79480230c4a0cec76a833d0d261a543458a1f0142322c162913905aa3d846978cf7069a318a535d0c71941261647386ef1d1a0cf40828f290046189419d8ed5011e008c34a91c70316104c17149838d2a18944c2898325e62edc5908a6b079a4d141eb8ad516fe471c6c14a6b8c4a) (ReplayFast.packedGroup 6 0x189c172826505ba079c44782eb0182038c0738489196a36046bf815b21e10bae0b584151ad61a5417282dd03ce223c67c826500961fa408b80370c4618944798cb502b61dfc17382eb0b2523ce0b584151ad61a5417282dd03ce0832447c0cb01b6083465a42eb8e320b940b5805105ce363c1448727237201e40e881dd008200f41758b7905dd164e8758d8e891f127c887848f1b09141e06f842505dd105620a869507e60b6a20ac3f3082a3ddc01144158eb63634142816b049633e4025888f006e0e641d085071b0210542c98d8502be127c1be877e8b271c6486687271afe363c887864704d21982283c16b050a0e8436680f30e5245bc2c6814c882b1bbc311862901ba036465a8bd905763b62125ccf9082a0d846b5897b06861f6c37686ef0dce188c312824b00be057c6c292051afe468c6c7848f8e4e43aa125c3611ad60d0c3ed80370c4618a41be88f31b1e0b9c1c4824b041e337402090b70502090419984dd1aa2123c60780d1019a262a247c0510c4a189c89f8c8f074e2b543238d7f0a0e164c24748f3926a05ac02883430fb623cc144804100f1262e5ec82bb1a290df6311862900b6098c132826919ba34546c782b905760df45ec493582d6014449a826304ca33747ca8d14926b032c1a1804b0fb6188c312877f05ce363c875913d11e746b466e441586861ec420a48038ae21894313857f091635fa3ffc2850c4a18a412f87e786c60d0c20ad12918c90e2602582690efd0e1e025804919f20d8c632437d822e35443e180970d161d5c8228cb502ea03bc1be90b71ebe44bc66e82b1064a238c82b437d8dde24d41a04019a216125c079898a800b099c02586230c52006401f837d11e61f9c5368389196a03bc0b78415070e1ffc40187d9049600141078f5719ba09fc15d8bd9019a303c0278078871300644798a6d0fce0df4133804b0c4618a421c83890ffe200c3ec824b000a083c7ab8cdd01aa0aec5ec4a6d82a205840ab8cb518ca2746081805114da239a483c04b19ba44341078d7091e70df400c803f04ce012c34986950c4618a41a1834d068e31946b5805102063d847948b0103ce077404a8cb5181e323c15d816115be45248868f2686fb00641b982490c4618943f3837d18ca3ff41a688f31b1e1cac5518659154d23ce1b9801906fa31941a687e700c20174349897f0e5a1b340b98d8111e6124c18e8d7f13a247548668d6886fb00fc028816705ce363c4bf91dd06fa1cb200cc373161e241c1a68c6500320b9c6c7897f0e5a1b341bec58f1b02124c6bf401986e62c3c48383471ad6006465a8adf06fa30f466e832302ba4414133804b1eae200c590c7e707152b7e0678ade86fb006421c8cb485cf4cac24b824d8b1e35fa00cc373161e241c1a68c65187a3374191820f02ba4414133824900962c0400c801f01ee05a43f3811d0f461ea43d587d90faa2014126932907160b9c1be8f5723ba19646c74b0f8dde0ae419e9118920f30f40ae910504ce09240258cdd041e0c8c12587db0fb21f4c3ff9329070a0e1c1738b7f0eee196c6c748f384ce446466e820f04961f643ff910d00962e8465a841511e630f40ae8385070e0b9c38c8b210eed23ce88c8cdd174232d420a8267041e092c3ec87ff06e623cc4838c6502ae1f9c1c3490782de03bc0288f610206430447348f3a2322e8465a837311e6040c0e7890691e7446466e8ba1196a1054133820f04961f7c3db87d90ffe0dcc1248c651ffa055c09a88f3070a040458789e9191d2e866c080dd02c23374107910d04ce012c12587d90ffe1ddc8878b7f08720e22587c4151b020b9c133804b161e2e843f3837c974305dc0b781691b0a30f48828c65093e03e46534415863a446466e832308290df607782e706fa27423f3c7e716ff1c644bf4b2192fe443a58ec6471b1d241e6c086930d1606cc4738bd909ca362489d84c9120d2c3e0ae8157187a319401f81b31323069c081899093a33604133804b070e1ffc40187d9049600141078f5719ba124c020827f13173b746bf437d81de099c025834d06fa2c046328019003e03dc0818c3d220a04743d48f571a46443a173c26713a2337410784371a2a10e41738cb50fb2262c1258c65068e05a49848d6a85cf10e465a82e7181e03345ec842d14d52c061a1834d068e31946b5816903a2052220ac31f187a06d46a842e7887232d43e882e70ffe274466e805904ce0b546b58347082a0e1c6a88323036a30f2173c9d105cd2b7e16a8c0e94db073c7ba49d193a2345406d80d7085232d45ec8a6b836e35424e8c2b9085a3542173c38119ba3f5415482e71a2a27446c080d917b228ec0698c0e94771a4c3458a1d89be3faa4e8c6cd0fcf1c846c740718f4e05843118629181e01c43f38cf904ce274461e811d063a0c8c66e9119048a3454154843512651f9e06a89870fce2afc01949d1981e01f406a91d302c2274450e8d1493a300d40b080d5181e011c01f87dd012e1a4c34a8eff083e10ac6b58d510572337410789d118ca01440ee8103190d287621a8efe93e7440c85b8c3d063a056c08e49d387460aa404c49878c4a18a412f8ed5263a23941308cdd1a663454156843505d101c660780cd00fa025c0238011130e26640ee81e5039631946c68cb501f2055461e89ed0f361e647d687dd13a601c467c49ed80fa))) (q (q (ReplayFast.packedGroup 6 0x32d4111811708760df21c3c6a320e50df6376868b0c52189c6c4856d0ea624ac57e8927162e42a42f08b0a849713ac23b40c184e645ca047c0191a2a088c12580c11f5a045c34986ed0d1606ac0d48d5117b2139c6c4856d0eae0abc06b809900fa303c8f685d51231006611180c10f4a188c314801917b200f404482bb036233746a88325035232d40ad811d01ee03e4794805118c9006611180c11f5a0e4c0478c0f00fa026415483a319ba0ac46a88151072603047d6808f181e01f404c82a904960e8c66e86cd1b1e09bc00c83870f4a00dc0ad811d01f2319417387830f3600ca047c3930032092c3668d8f044603043d2804f082e023c66e826f06fa32d40ad811d01ee03e47948c6500de076c173814905a60d0c4838cf88727088c06a80cd196a303c1bec17503923dd200cc223063a42dc66e83251aa2006406a8151835632d200cc24b044603047d68019013201f460791ed1b1a1d7c011875b0829006618e90b719ba092c3668d8f04de0e1c01b8229003205440bc8d8526561c7c3314019863a42dc66e83251aa2092c14286cd0452363c1378223070e00dc3118f5f0e3206ac65a815b0032198a111c24b01823eb4647837d17b20e6c68a82230d9a0e4c6c74223844632d40608fad191e0df45ec839b1a2a05d407d824b0f4a1a4c08e812100b2057c0a9854f2322361463290d1098645a42c78511018e3dd21c9c0c11f5a323c1be8bd9073634541428223196a05d41258695063a0e4c1cc805902a6464463284c322d20d8c1b091fd1ee90e6e06b82eb22350e4e1118cb5063a42dc66e839302ea323c1be8bd9070e03047d68037050a3d7c1cc871907360334607817505a644947ba439b84de446c11486628727092c1118cb502ea323c1be8bd901f603043d28fad0c460174030911b11e604741758d511a2a0ae414286cd19ba363c114801992ca0062111cc8f06fa2f6407d8387049603043d28fad006e188c0ad80d5223a27cc08e82eb19ba0c7468a822904460a143668d8f0736226401188dd12ca1c641c980190cc50df664780fb070e092c06087a508e232d40ad811d063a42dc66e847306fa09ac13785079a2a1b346c7447384961894313805d08e6123c6c782e7092e1fa46bf87b509121e7427585011fbe303a239c0ed007a36149958473092a363c0b58d7f05123b721c3c04b070e4c7467c447188e234542838a6b11e703ec06087a5023a0c7419290b719b9141e0ba824b01da00f406087d302a631947748f9d19f20a0466e81b71aa20aac8904471849600f407d80c10f4a0a14238811d02a63e7463244718c52188c15d8cdd064a29aa1bec24b191e03ec06087a5196a056c08e831d216e33741928d5106fa345414286cd07362454776437d806e32d40ad80db08763cca125c24b261d0bae311862905520ab47f98cdc849703043e9824b19f20bb47d682eb181e141c5ec807d08e232d404c82a907460df466e447185d6303c2838bd900fa03043e9824b19f20bb402584711f5a00dc0ad89d319ba098c8d3450785d6303c06087d3049633e4176804b08e200dc31186290576337413185070362323c04181b7196a056c8d845078c52188c15d8cdd05d60a141258cf901821f4c3d281170d2a1bbc6a88341064a448415485070112323c07d811d02a6319443c82e28a0f1a4c34584df247d0bae06087d3049633e417687a5009e105c66e82eb196a056c283803d010e3ca407b87e71aa21ffe192811c8fcf1a4c34582bd1439141e01b824b19f203043e982ed082e3374131847100960bac65a815b0f061f142838bd88f6305146c4450799ba098c16a8d6b120e3ddc01183f91dfd105e027828501823eb43118629008242dc12082bb063a0aa45ec901f2236054c647913f18c90bae06087d3049633e466e82eb17b20df61be8d51056244821becbd901821f4c1258cf905da3eb40d58c8f1b1205148c842eb836e28ec1758d5085db3604311862901be034c06c80dd1a2a303c5ec8cb5036e0aec51d8d5119ba0bae1549120849711c46c0824b01be034c68a82d3181d092e125931d06c631940a9835f1ad60e1c01b87831eae1fac3da87ff0a0e3452125c24b0f6e1ed43f7879d05d634541698c0f110a13ac27791d51afd0bae13d931d06be35ac311862904d63374784824106660aa46a8841705d903063d880c104971f9c98e40c199f20304632815306fa00dc02587b10fd21dfc125811705d62f6449a88f31b0124d637786230c52037c06e8d15196a0a1415d81b702ea3b6a479c0c118ca1ec407c86ef0dce18944798d8521ba328c80d8d7e91e7030463287b1022e1bb40bc88970ae2223e2b685b88fd33194312862708e211cc2478d8f092e35fc2458571112d123e14487271ea911ce37786e70c4a361424a90dd134911c63118625091e3602175ccf9018231940a9837d01f2012c01b869505d6345416d87e9181e035c3bf87b10dde1b9c31281370ae2200c6518d8d1afe07b4249847308e2360428189b08fd3035c3cc803285d71e641758c0f0b27033401942eb85d6105616a8d6a85d733e40608c650f620d3c89440c18f3210546b580c11a2a0bac142816b00a246e403c81d103ce00f465a8c0f17b22b7c01942eb8c4a189c07280f301d6303c6c08bd9200a13ac277930a818310546b5816b19f2012c01b86950c4a) (ReplayFast.packedGroup 6 0x2ec0028c3d0c4a47c46bf81ff17d61f142bc8f531b0a0ba438c80ff1a66440c98e8727221a192c8b98d8e81ff0d0c0aa8625069a10ac07f8cf907163b5418f8cdc85d7001461e803f0c4a037406d80cf1b02345460791f1009e07b46bf91dd1ad60b4c6c783a719f2191c56a4071996a05ec05d8bd903820354190915301aa0d0c1758d33069a01c467c87eb130d0bae0028c3d05d63454142922880e30d0c1a4807103da35aa190d0c917b10bb60c78cae85d305cc2dd42bf82063ca2126c6ed0c261834115c1e90b3102ee6c68d890456323c2e086930dda1754311868b0c5202ec7689201057d02ee349868b049a139c6c68d890456323c2e086ed0baa001461e86230c52246409780bb057f091466e8b9314b608a450940bb8dda159c0028c3d024e04bc6c4822b191e09345ec86930d1636342e085d5007e1a54154912f036a32d406a90f52002257c4de816113323ca469980bb217509366c68d890456323c2e086930dda17540028c3d0d1606e46a887570e9e2e5a115c005187a08ac0d68bd88457001461e8151181e1a4c37685d51b123634345809709ce06bc0d38d510eae32d448c89ed025e2afc89792a1252d054602789e882731894313848a81fb3eb488d406f8552006615882af19ba0e8c68a40098b4e0f042d64005800a0064699811704e209b468a8b0f19b9001607e8d81003234cc0ae800518ca03e40378bd9027204743d480090faa037c1768d1519f24bf44724139803234cc3118629063a0c8c1908cdd1aa20afc122406f800a319407c804901fa360400c8d3302ba045c01b86230c520364004811d063a0c8c66e8b0f21aa091468a910f055210dc623400981f201246c080191a66057401b86250c4e1e8c3d489391eae443c2498d7f091615c409c8343069a0e4467c400581fa360400c8d3302ba00dc0288151049a1ea40028009181e011c3bf8fad00de33741919157023a323c07b822b05cf18a4313803d1d2501be07e8d81000a00dc0a880191a6605740048c0f008e1dfc7d6824d0f5201443148627008201bc18e811d01ee03ec0188c8f011208ae5ec87b11d6d01be00c8117161e34540238d3302ba00dc3118629048a0aa43c0400981fa3604002824d0f52054402880191a66057401b86230c5201bc68a800919ba010489f8c8f01f6047418e83211e1243541228d5119f2363c15482bf07122f647d68222801309343d4806f1a2a03f46c0800502a2014400c8d3302ba00dc1919157023a323c0048011227e1dfc01e87d317b20ab4115406f80a20064699815d022e2c3c66e832322ae047464780f7227e076c03792df0291001600c8d3301be034c68a8c0f000a0b9a126c0fd1b021f5412680df01a60bb468a8c0f05cf0b4c67c424d806e03f46c08151003234cc0ae8f57009a35fc00486250c4e122c2c785711b0a30cc2ab8d8882a3127c249824d1b0903f600c8d3302ba045c37780fd191e03ec0a8831d067e047458787a31a2a2afc17392c5181d0b9e00c81170dde054419f8b0f1a2a34cc21b80e701fa323c07d80191a6605740a8831d023a1eac40281170dde0cfc07f8625209e0d0c76a8cf922460d346b58c6505ce4b5c65a42e781fa323c07d80191a66054418e81170dde0cfc0ae811d0f4a1f0c5878c751a29054607e8c8f01f6006469980ff02ba054408e87a90fda0b9c65a82e91a2a10d406d82ee85d30b9c65a80191a6610e400c80fd191e03ec699815d02a204743d5880501fe2c82173c0fd191e03ec00c8d3302ba054408e87a30f761a4c312862701e20b9c0028cf911ca4bf40b492df041a303c0e98147250a020c0c18d8d0bae2c7a173c2e719ba03f464780fb003234cc0ae8151023a1ea43c88d1505d22f64156822285d334541738cdd01fa323c07d80191a6605740a8811d0f5620143d487d501fe0df417482ab14d50ba600c8d3302ba188c31289e513ce3f540db82e919f235446c78ee706860e421bec2e70d2a1a2c0db82c085d30064699815d0cae4072173c0fd191e03ec00c8d3302ba054408e87ab100a1ea43c880ff022e188c3148b0f21aa091468a8d8f0552088c5ec82bf1aa210a4390838a844701fc06b809882a303f464780191a6603fc0ae8117006e1bb437786e70c461894314862706460c8466e8d5100822c3c86a8021048a3c2415f8d151b1e0aa467c8bd901ae012c88d878f0f0645cc1738d7f21ce327a07ec0191a6603f465a8151064206ac6a841518032045c34986ed0dde1a2c314862704462f641748cdd067e05446a8912f0562238c46f90a91b1215b427389e113be177c4ed42e981fa32d41118019022e1a54311868b0c522c3c174824503560b12174c0190dde045c19e815181fa0542111c0fd035232d207ec0191a66057408b80fd01b603540678d1517b2303c587803d0362013c8f6913f2266363463288031fa103f600c8d33087203f207fc27504e2141a07ec0191a66057407e820680c700dc1568099203e238400680630efd03f600c8d3302ba045c5dd86190c4618943e287c71ea61fb40478cdd161e345413880fd063a0e2c38c87211de2363a07ec0191a66045c5878d1504e2188c314824505520ba2047c7c51ea61f0c3e987a502ba00dc136832323ca04741c583850012004407f80fd0e161bdc3c1822b045a1f34352887b0c65006600c8d15011e)) (q (ReplayFast.packedGroup 6 0x31ca385c3d30ea11bde29685608a0f1a4c23780af0a26142c31986930d2a1bbc311862903524b9c0db81b30786358c6248cab1c4e3fd43118629048a198c67344738d2611bc05785130a16124c00286950dde188c31484730a0e18cc0d492e7036e06cc1e18c8d184e32ac71391bf1fee09146408663864a28b452383d313b918ce34986230d16189c27284668aaf049c473450798fa141c0698bc900fa132492e809a8a0f1a4c05785130a161a2c0d8875716aa06c4279c74f195913662c6860e88e7188c31384730986119a239c493082f034c20b44718e462712211c0d30c4a331c27584178a321ccc42044158d1625fc36a439f8692461a1cdc6230c4e13621c5cdbd1b3215fc639438980461bb43128cc70b3a295a190cda909de367218fcdb5063e15cc2bb8c66863f36542bf8c6e85d7014408582e680df33340378cc0828b13cc27a8d9081ff402c04c40bb8af22faa037c72900331c7c4e24005800a30f405d810302ce01bc00c8071007e1bb46c4856725c60e2a05dc06f003201c434986ed0d1631941c48d890ace02ec3ab891921ba137a05dc0191b12001461e806f00e20e243768567072632d42b881af03720c8464740718dda014402a8598803301bc2b880bb0c4a43342c68d7f21be319400c804f00a6303c67c8071196a055406780ff1b1e125c323826911a6236c3bb82eb1272323c080813681ff00640298cf900d601bc05d858d18ca1bbc31186250ce21c9c699836d069a242a038c01900a633e4035806f017636248668d7f000a30f434986ed0c4a069c2ed839312d216c43238f551b1d006605d8d89000a30f401f8071025e049c7948b1501fe32d40d981b511ce2f648978d51239e00640a289fe81ff001461e803f00e2049c794812f00de02ec2c68c650ae203fc647831f06432f6406a8bea863f01bc05d858d18ca05542b88005187a01c4097803f024e3ca407f8c8f020204dc3da879d162a43346bf8087181e3f1c7f791091b0103fe0028c3d035e06b40c58d5117b244bc00c898c80e301bc05d858d18ca0e246c48005187a05cc2b8838b01ee0e4c65a807102aa4ae2038c005187a01bc05d858d18ca36241c48393196a05cc1c58125063e01c48668d7f0d261a2c3128805122a0bb448c832109be139c69981b90b7a354438c80fe87271a4c3458392871700fc3458f2902622c549008918863f01c403780bb0b1a31941c48d89219a35fc0028c3d02e600fc34986230d1618943148627071635443ab831f05da246426f8b1509ce00c407680ab0b7a03dc0928079048a1c64190839a863f01bc05d858d18ca0e2c6a88071219a35fc0028c3d007e188c312812f024e16c47948a9b064234cc1cf8d8f0c8e33e478488e519ba23c418f8d14873f354434a868b12fe435468a82c119ba0c7e155831f13a90c8698e839f163a33e2038c06f017616346328005187a0d0c1c58415025e01c419044158d1601bc05d858d18ca0d0c1c587571aa20e246c48005187a05cc01f86930c4618a4313891909be2c54273803101da02ac2de80f7024a01e4122871917ba0e6e1308cdd1a660c7c893438b800a30f40da81af037232d46478bd901aa454a190cd510d2a1bbc311868b1a660db497e8f091a2a0b0466e82ab063e278a176cfe7174d01c60028c3d007e049c7948b1522061894820868b0da21b3c72c85250b5101be05d8005187a1894038814b05da33e419090cd02e601bc6bf8ffd220641046c7864707160e242dc812707350e2e05d8321219a35fc1768cf9000a30f4038814b02e601bc7fe91030c4a41046c7864711b50c860028c3d00e2052c632803f1b0a0e2c97180551afe15e44dc406f800a30f4038803f06424b8c65781af035a16e46a88bd9025e01bc89788d4864302ec8668d7f05da33e403886930d2a189430785b90642013c28589690c8e363c3668b7a864302ec8668d7f05da33e40028c3d025e049c190839f1b1e191c1cdc005187a00fc7948b151b121a2c3128753172a2cdc2f18ba68643001461e80710296319401f81271e522c5405d860f219a0bb467c8d890d1634cc1a6875306420ba4395852520ad0c86349850b010e051453f42ed800a30f403880bb00a60e241c5817306424c741c882ec872706cc0da84e70eae24621c5c6ed000a30f4038814b18ca159c6c28d8901761a2c31289b7137a26e42ef8579135214146bf4389800a30f401f92e28643052c308832106be3dda190d0d704fa0bb639585ba80e302ec0028c3d007e1a4c37686950c461a2c312862900e201440b3810303a645640a681eb03d23ca465a8c8f068648946b58c0f012a028c0dc80a11b12176c6a88757074e106448c8ad5025e159c12290cd19ba35fc17683631a660584829826d063e391a176c6ef0c4a33e41b486472082363a038c005187a1894314862718ca0bac647807100ee05c40b9848b1a6643146c28d7f04be15e467c834d15210bae05d8005187a00fc082818b03ca108c794407185da02ec0028c3d007e1a4c34a86ef0d1605ec03881b3036a075c0ec8d8909ce35441e187571ad624641d38127122e322a038c17b05da02ec0028c3d007e1a4c37686950dde1a2c3148627196a05546c48071037235441e1875705d60c846c084df123207fc09385670f82433455f8d7f1f8e303c1bec04f1ee50c868a9834302aa) (q (ReplayFast.packedGroup 6 0x46fc2a785ab242e0144027805317e22fbc60288ad17f916ae86785aa8f3305dc078868b0da208342c985a90e5616ae1908ece8b27189402780531822308c5fe864712d10c862e388da858b1bb40e9c20d03ae073c2ce41d189d605140b481cd8d161b3a0b4d1bf082a1a2c9808cab0d26139407481770086073490b875f196e01440278389183d05163768169237d006661187290032305a090c005024207440028145237d06ae376820d0fda074c0ec8ebd0589051600281ab0f320512162c59922fd051637685690c4a13ac66381450642010c34986230d16189c23384e503520b1226ccdad09de3682162c6ed0dde13ac34985db09b2045434584e501d218a4313840700624624029869522290736376868b0c46189c233869309ca06a437785db09b204540748177008618a4203803100a60734283820c839b1a5488a86128357001434986ed01e216ac2b48177035646ec10641ab8dda15a42c984eb035617ac16241ab8a9e1bb42b4859301e213ac0bb839b0c4a331c0218841041a06ac0e181cb039a063463b8c4d0ec635e448b901511a70fec01141ab80d6188c31481ab04860fa412041ab8dda15a40788177041a014c03584eb0a9e1bbc0d5848f0c96234c0ec8371074216c48bf48d3808e31dc3f48d9d189a370c06684970f3d06ae0788177041a014c0d581d918ee31346a38d09115b0d3480a41ab8dde0cfc0d5806b0d2a0f144698ed1115a1b343958f7711b7188401148d582a63f42469cdaf20f5221689988fc90831bb42b48177015e010c37786e7193e1fb620b820c8b2703c40bb839b0b26071c10645938c46189c23384c30c4a13ac66386930dda176c26c87e91d6e1e2c55f85928fd713ac52b47e997b613d45f444d983a613622d5c005073602bc0218991000a4c0431284eb198e16ac18f86ed0b3202bc4ab85568b574c043128cc70dda166434981a70bb61834307850783b23dda0e8c62509d6331c65c84ef09ea32f466486230c4e119c261839b17923adc3c787a7237e153c37681d1185215a40de902122c2314a0e8cae107362f240668035237e153c02186230c524c040978cc1092a0744629857923de056413085ab04861c6464e8f5504de33320e8c12f024e04ac3ee8bc9019a00d405786230c5201449708f29191644bc0c59135048a141c1a18c9d199a1b344818ca5194209ac8d64121800a188c313812103a232e423384c30fd20e6c8018bc88fd3188c3138467098642843128cc700aa02bc34986ed197a14348668cc1093e1ec42b490ab084631f23d8c6930d1613920e8c0050c46189c0e8839b08ce130c331900317b5198e311862708ce18ce31284738a46331a20bc1891309074605780050d261bb431186250c4e11a420b81d1198d105e0028417015e1a4c28586230c4e119c34a86ef0c521e647138633187e3c440d481b725ce337c76c8d530786198a20bc79908e602bc3d88da10c6632ac26181a91922128420b47b18d261bb43118625198e428428690cd0ad111ce05786930dda188c3128d91198e42840e8c50d219a05a63cc85688243001423987b1024205a40e88799836618ca0e8c12102d211bc057869503a21e640ba87e901de0b8c0218ee88fd302bc34a82de8f331a4c23780af0a161a5416f8d39188236b402186ef0c4618945878ce1067e0c8c5218a4111f24cc432b8279148a23d439741d198821a4c057850b0dde18940e882d126721e6469c8b0f19c20cfc1918a428f3318944a480431121074634586d282d3188c31384670986400c1cd804717da125c0e88bd101a209cc3cc87e902d2071c83047e9a37e153c1cd8bc5034e2f0c3cfc15325951e6606891bf0a9e0e6c0218bc70f322f147ef879b0f4e1ecc3f54799978e020c13980d1092e03c402380af00a23e740b48c8b01ee040c5e18fc302ba2f4c7748281179e2f3410780b50f121f7c3cf41d1873646fc2a780af008607445e380830f32016405a879b0f4e1ecc3f58bc500a2322c448810317a605745e147bd8b8215fc3de41d1873611bc34986ed03a246ec0e381cd039614445f4876307111e668df854f073602bc0218bc7010602e43cd87a70f661fac5e28051191603dc081811f178507468df80f10f3104862378121019a03440e8839b0d9a2f42090c1210f3622123ccc6ed041a069c0bb856883a3188c3138467015e1fb2090c6230c4e119c261846f015e1a4c09090030fd21ecc3d386270c4611a42a784670d261bb41cd91bb0a461e645e387eb178a07440e988038ec62f5c4aa8be88fd740840808bc3203621023ccc1c7039a2fa4162c75f071104863d386270c4611a42a7846f015e1bb434a868b0c521fac3cc800b00fa020c401839b178e069c0d5856917860b1424781211e2244ca3ccc0af08de188c3138467098611a431280b50f323eb404d880301e23b5c1068077185619c2420d30117c5200e311862708ce1fb634987e98a162f7c34986950dde188c3148e2703524b9c0db81b31e221fa23f5c6230c4e119c34986950dde18a436686331c4e06a497381b70366142c15d87e987860d046ab8c410cc633823e3c49523d11ec63118627197a0e6c2338bc90986400a3c0c3632639141e24b87dd008e1bb42cf91eb0ad232a48818c9d04de47bc6298f6106860d8c8ba8ca088e711cc66284730a0e0012399cdb10af2) (ReplayFast.packedGroup 6 0x1b3498a826b04ca334c9538cce86c7437c1b182ad18ae0d8466f43639302027a126c0190242001434586230c4e119c34984e50d9a23cc37684691e1a43543d385690256153c3128be317a22f340b1826b049a43745e28a2b00922f6c1b0c49511bd09363668bd121aa2f34135801902c623cc3d38051049a0fb45ea842f0556246a126c01902c600143668bd111e6189407381691fda2f6c144804d092a2f4c0a2c4351e65048600c800500861bb446e839b237e15a409581270242014435a8149028a032c06d80d500f22efc5e8828525bd0516002804311ba0e6c37691bf0ad204ac093812102920d0c35a86270c520144018807b0c46119c26180190c4a051402f81630fda305c5f1910306c605a404d8ce31a063f743c7820f24cd0516002804311ba0e6c37691bf0ad204ac093812102921ad4313862900a200c403d92e30c46119c2618f0d0a9e09341b08151082e308c60b8bbf0296128c04d8571028a169a1b0c627000a010c028862308ce130c37691bf0ad20e6c00c86251916039c0b4807911ce098431183611e121e9c8d3804d192246ac5ed43618dde0da488187a7115a469a0a4c6270c52014401891350292053464580c503d24712126c051000a46fc093812b0736010c126913525ee0522126c051000a46fc093839b003207ec02186ed0c4a0d0c1b083670f16322c0b491790b2a140c206824c8f1705440d78c23182e2efc60292f92202128c01a872512411ad600288dd237e1bb42b481270c4e18a4021812100a200c403d862308ce130c786854f073600640fd8625015e0fb489786b5048a052c2b8878b08e6239a3c5c0cf008e1e2c3d38bed17c62f340b188f08243001446e91bf0dda15a478686230c4e119c1cd80430d2a18a409080af11c2091401092e11ff1238600c80cf0c4a001486e8a2b11ce238c86f91bf0a9e0e6c3d388e117da2f8c5e28bdb179a15e4478c26f214923860028019019e188c3138467098601f43c5ceb721ee1e2a090c625000a237486e8a2b237e1bb42b4812702563c342a7839b0032188c314812102a206bc470912f0489048600c8005073646fc2a786ed0ad2189486e8a2b11ce0484021862311e223840108c8a91e3006406a80350c4a001486e8a2b21be010c02780e700f209844784121977e2f8c5e28bdb02a215e40908bc691e7036c06a8bd091e3238c8d348e7a66636542518da091c7058c0aa8c6e91c31e9c86f8c23182e2fec5df8bf11822128c0b1826f01aa237e2bc90a491bb001434986ed0c461a2c31388dd237e119c93e856891bb001446e868b0eae237c312805100a601544b488eb125601c44b68fdd12c6255c1ec85791aa5237e0e8800491bb1a4c31186271c4e119a456c04d009633ea399c7331b31210603581d08fdb058c3e3c1611a7d1e9e01c803517991e6656691488ce30374898463997de30fc62085ab89de244a2abc037007230b2203cb6d0cae2daa1c4c3c11499074e6dc91451b41074602186ed0c461a2c31391bf08ce15a420381271e51073e63d849718cd0486080894480df32c464e82d31942083c07b8c290dda1bbc6298115069e06c48238cad0f461ffa00cc121000a00640378bf6828b1e4442f406f828a188c313846701ce0e6c027804300de4c040de8523082e34da037c14500de0e6c5e480350c46189c23384c3237e153c66280e7009e1bb431286cd194a035c0e781d1198215a40a88c7d22361e3c3ca88712136179c65685c11992140c6638cb9009a074c64e826b0f8e32a4190c2891ded074e19c90d483a30e6c36681cf1792329406b86230c4e119c26191bf0a9e4c042478c291952057404f878f0f4e048c18e90d52165073e311862905523c445654145809e1a4c311868b0c4e07342348415028a119c86785b509ca038482b41ab8e561c844e241458c46189c233841508d2013c345872d266a1b52031cc071e51006600280430c4a00648df90cf00c605140d585b114561e620d5c14501e205dc767820d219e0c820b4c501198d05160e68063995605dc8df86930d161894031841502d213942d880e91456142c8cc850880c7123c9808cab0d9a0e6c07891bf0a9e05dc37686950dde188c3458625028a3b3c33886390a46098419f82c300c6331c0e94145891e32ac07890cf02ee0744345852320ae0144027805322762fc46028bfd069a242200cc00503a21bb4311868b0c4e00642348467219e0514078856902de06ac8768523128e415a0d5c6270c4611a423386ed0ad2069c659816f01e2010c312872d0ce20f84291806b198e155c10690c10356073c3af91c5063e0e2463b8a831a8e0d346844019800a051400281d1237e1bb42b4816f0c46189c23380f10e52010c34586250a461b446638019009e0b1444890d90356274418f8b4a83a3010c37686230d16189431384eb198e074407891bf08ce16ac2b4816f0fda1ca400c804f00f21b4416288911f2a0bf44e890d925fa06ac18f8a0d17122a547868b05268629523f6c1d1237e1bb42d585690c4a13ac66387ed182218942ab807112d211d44ab47ed81e213ac311862708ce46fc376856902de433c3128cc700861a2c027905703561d7c46d45ab83a203c40bb85ab0419018e5f78bbf180a30045fd815d23ca0c8c06b8fcd00c516ae0e880430c4a13ac66390cf260203c43cc848f02ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ac2618019000e30c406d8c3f00863104249852110961f2c42487ef013e081c02f82ee813f001405d93010032001c21d8c3080870064003800501764c0461880db1956130c311862907362f0c0218c4f091e30d40b08435040e1f0c7d6809f05520ab47888c2c8087001405d9301000e010c34a8145186a05e4090810b01ce0b720a2c497000e001405d9301186209cc1cd8bc3006a006402680db02c20512085c497000e001405d9301186209cc1cd8bc30032013406d8cab098607ec021817902162fbc0278f8d050230b4156863b037a055489f8c248217001405d817900863ba40038695015e0b72003c00501764c0465580430d261a2c0a484e501e61b340038c4f021630fc0a7827504d230d47758c2e829f0064003800501764c040a78c3502c205245e180d5006a1a2c655869309ca1b3462784c3009a125c8b98f330f1e107c75b8c3905aa2fba0a7c0190292001405d9301000e2f0c06a80350d1632ac34984e50d9a313c07984c3008616442d48bef00a2011402a8eb7184a30fc3c78155205d001e00280bb0d164c0465586930292139436680190dde189400380d5019e2fb45df816905a616445ed8bcf161e0cfc5e98647179a0c8c52f4007800e00640ad8980821700143458cab0d26052431984e4800f1a2c0028cab0d260524272862504da09ac003847317b5001e136826b04c600640ad800501761a2c65586930292139436684c3237e153c021814f1d6e026c03d800700163f0c8bd81cf00a2163c794810b1921073e31281cf02d22fc2136c0050d1632ac349814909ca1b3426191bf0a9e00640218bed029e3adc64d8c23009e44fc8bd8c7a84d7013400c815b006e1a2c00280bb19561a4c0a484e501e6130c8df854f0086125c131879f0efe3f0c3d2800b0246026c18e8bc5223201445e685a923ca2f4a131c68b000a02ec655869302921394079804304ea09bc134826317a63bac5e74263800a1a2c65586930292139436684c300323adc7cc82a90746192c1698bfa829f035480c8fcd2321052613581b101d618a431182bb000a0e6c05d93011956130c8df854f0032010c37686ef029203743388da718823384649804f010e0b4c2c890191e5233fc69c87ab0f5a0454191887102da179c03c85c1050e36a46d6858d03d240941a1814e829309ac0d88005073602ec9808cab098600640a48c41184e098c5f7826d0f422afc42587c103fe018428c842309de30fa136c00501764c043128fc71fbe4cdc61f42638c52188c15d800501764c040a48c2d0736310413581b10aae006402186ed0dde013c04382d30b223ca46178c35022a012c13181610b1e30fc2499048829300148df854f0032010c0a4804f010e3ca407b8f02829309ac0d880eb0c52188c15d8005073602ec8df854f0032010c15f85a906c605241368c510c52188c15d800501764c0407580430b5209ac0d88c890736324c377833f0d2618940b6858f00f2142c14382791906324464d84ef225509b607d8f02829300640ad8005017646fc2a78c0517ea304c5fd8bf104da163c608804d0926052215fc01902b600148df854f00a201541af917b000a32ac261801918ce2fc424985aa84d703ac3148623057600141cd80bb2602006402186930dde0d0413582bf0b2216a4338805100aa142c1af836318ce2fc462b8c5f09de0c9447c4363803200148df854f22f50d7e00c8671000a46fc2a7917b18d50afe00280bb237e153c135801902b618a431182bb260244cc09187ab100a0e6c1af805b01ba19c469c82bf05a60e1467f834706c30b546b7435f800a02ec8df854f04d600640ad86290c460aec980913302461e943e1930d040d0afe69c842b1aad09ae00280bb260218a431182bb0aae03ac1cd80190086310461b80dd04d601440b6858f0b5201e461f8c3504c20134249816108563cca135c019000a02ec980839b1882037461b86290c460aec6168c2504d64bf48998c3511ca09b42158c2f069a3942135c01902aa001405d9301073631040758cab0986010c2c885a900aa30fc2498638849b188c31490ff0576192a0e8c8ad0f02437a0a4c0fb1f85048634a86250c5209ec12f8ee906be03cc7d0411380a20afa05dc019000a010c37686230c4e048423484670a9e15a4786812b09864354089839b035a02a442081d11eaa3b74028804f008a014c38c88e30ce202ec6d18ce31b2a305c6818493007213bc28d40bb914e324c6c880bb18d5044e09086ed0c4e001431184691e1a43542b481270256119c00c86930d1613943d386cd11e609341358d1d19a2058c08983910292098c6774113a1aa001434586230c4e119c34984e50d9a334434a82c306c6044c4b388fd045223aa0a4c6cd1a3a189c31184690a9e010c3128391029233bc86e8c5b009628ac1b08d1886c7001434586230c4e119c34984e50d9a00644798469024e130c0fd80430c5244ec018807b01363eb4178c7c32162081a135c24d00320484002868b0c46189c233869309ca1b3447986ed08d215a409384c30256010c314826b00a20524018807b01363eb43e181130fda1b340fd872d13ae081a089c11321d909ae00280430242188c31384670dda11a42b4812b1e1a4354345869309ca09ac12680190d9a23cc3d384c30a9e189486e88e314560d8c67182ad013e1e4c3f782f084d7) (ReplayFast.packedGroup 6 0x59c81e8bee828b001421e863108f220ac3e9881f22a2116418e854f0ab2332c5f7412389d6033c60880cf17e2001421e80190d9a308c318805d0196188c3128123182e43742bc8477170e25644158647103e2ff422c88e504f2156497e807902e22fba091c0cf17e20014318801900b6032c311862502162ff423c8647106225dc3ef85a9201a3012085c05311ca16a497e403780b2017401b409f8196033c00c8007000a1b3461186290c460aec5fd86310272475427f8c1f00aa001422686ed0c46306c2fc809f05d6163c5fa8c170ace17042aa8b66813f00f40fd86ed0c462fc42cb85a925fa30144728bfd069a26540f8818905cd001e00380438a024752003c68b0032027c0d88757000a113402790ab0dda15b434991ed0baa0bac0bd803d010e3ca407b82d30d9a18a431182bb019e0164312859d021613ac0038043024630946268c2d185e30fc31886470afe2e1a021c04318e5048e02c805d000a188c2ae811f0f461ea4414882302462d9c5bb85e308b5048e002844d25fe11e4983400798f633b40038c4f1ace36842bf811d864a3f42085c019009e00f40438f2903122fca06dc711060e0eda04fc04f007a021c794801905a61b3431486230576015c377809f01b62fcc16a86490246475408590d3023a40cc675895519b1042e07b80050d261bb43128c5118ae31646338963041e10f43c48ad50bb6042c3ed411d800a048c318808701b600645f9804f007a3ca416986ed0dde188c312811321a6050c2ee90330272008c08e8c4d185e052461f411d810e2fcc81980230dde1bb42ee80050c62013c01e8f2901ee0b4c3118625023a0c940a28d6519e6354c0a4cb490c8e2e6a0a2c0050c62013c01e80871e5203dc169805900ba032c15e80ad0986051441288270fbe1eb408f855d1a0a36641078788828b001422d84570aba10f46cc411d80b2016c311811d0f461ea43dd87d522a208b46418d09001a2d240c141238032021c06d82d517e6027c3668c7b1afa434c81989551b85036e04f804f007a021c79480f700321b343148623057613ac281850101b6048c16a876312aa35f2091c6290032188c15d84eb0a06140437782d300b6001422686950c4a0b543b183c5018e008c09193070c624bfc23c8cd90c8e20c456a87df07f60942091c6231381042e002803b0c46189410786310ee205fc5cd40db8dde1bb42ee801905a6015c002803b0d2a188c3128d0919d6326463b8d9d1b86083c21e86310c8e11e44e58b9b1056079c3b883c502fe2b6a01bc037026d02ee21e8476813f18a400c86230576021c027803d1e521bb43778133022a0b4c02d82d501b61edc04f87df1906320405d91ac81b703dc00c82d3009e016406590e3026a15c409c80db069e0d34697828502e23e3206dc0f719ee33ec1a4901b19e2340c14291a8813f006416a81b9009e0b4c31486230576016c3db89390f82027c05d8cf719e6030620c8200817700f4065834f069a34bc1428ef4813f204c3ef80bb013e33648d68cf6817733cc8d68cd4813f10641d383fc80bf35b409a40438266016402e800509d6140c280838b1b3204dc21e80378f6a20b423b401981b6348406d890111e6037468d8019009e00f40438f2901ee016400280370aba30c48558c85008613ac28185011a4a34642e0857f0bea04da021c0db01ba346c00280370aaa34742ae8c3102e623cc480804f2156156c2a8854f0196006401e80871e5203dc02c86950c4a189c7ff84890aa6010c69281ed0b7a344416d92170e3204846948d0d083e0e7a021cd190dda1a4c2ed8c85026607ec30c86250bd6010c2e087bd0afe07cc819859d159202145be840b00462a3c38692e90f5d00de4798901009e00f40438f29000a11343768037024e15b201bc0db11e6240406e8d1b006e0064099804f007a021c79480f70dda1a54377899d008634948f681ed190a04541e28d1105b61a54311868b037204946878f09074e33441608a2f158a08a44f7404384021f0449c90e30ae215fc09c8d18806f036c48088f301ba346c00c89b70266013c01e80871e521a4c37686ef0d1600dc68881e103da321408a85db1a4a17040dc81250eae343c52583d716d100de8a18037037230c201bc1330dda1bbc08b92948033013c01e80871e52001422686ed0dde067c62d811705d6434c64285dd1a4a006480c87a30f4a1eec3e182010ada34842e089b5030a05040f38a8b07ea344200cc04f007a021c794819f000a157469040079936308c8f68dc2800b0064021815b006e001c0028cab098646fc2a7805f073623cc05d810b02461f0c3e2809f17a203045ed41238032001402f839b000e23cc021815b03fd042e02f8663000902ee00c800500be0e6c00388f30086056c0fd80bb02160bc400c8005000e23cc021815b1956130c8df854f0f4a027c0918bd3063a0c8c86a8bcc821702ec00c800500be0e6c00388f30086056c65584c3237e153c0fd8bed217e027c8be40bb8032001405d805f0736001c479804302b632ac26191bf0a9e123c5f68d29013e1f0c8f0409f9f5a1e94804809a80bf001c9874043800e001405d93011956130c8df80190c4a30c406d8043198e28ac2c784eb0b6230940aa805f21da30d4291843518820814498851680bf00143128043198e001c655868b1df5010e00280bb2602)) (q (ReplayFast.packedGroup 6 0x2a84487863111ea09fc5fd409f800a188c31282d30216308c020809e81831b340bb862500ae308c4b480050c4618942d48f95013f25d4031c63117f5015e0bb820d050a1a2c02791250b523c041cc933b0ec100de00a80d7019a001c0658005089a188c3128bf7194a013c02186cd05a6328499780370b5201049788974806f3334629862519524bf4395834d0e422a9a00cc4cb0aaa2c9a00ac01517b6001c5e48019006e43340eb8bbf01a62f7c01fd0dd027100de00c801517b62f140038bc90c4a189c09c8571006e2f0c244889709d61ed43ce803f177e200c0e58bc7010602e201fcbe9000e2f240ea896117ad00de0038bc9000a113437686ef006e069c2ee839317c900de312801517b6189c24480071792006402a803f0d2a069c0938062803300545ed8055178a001c5e48059000a113434986ed0c4a189c00c803f034e2f942ed8bc70726159c09390cd1e522fa4245807b0b824aba00cc01517b604e4002844d002a2f6c00c8be9219a4bd45e18bc50ae203e402c9016803300545ed80071792032c37685eb027246242cb4015978a1bb42378015178603e400c85eb0b3a00dc2bf89b8806f15fc2f58005087a11bc0038bc90dda1bbc01b87e9177e07540e487630bba1fac0114019802a001c5e48be900322efc0eb805717be037c5e882d3179e027c5e18bc5000a113437686ef02ea05dc5878bd325fa4bd42b58bcd067e0c8c511409f800e2f24065820c80af2fa40038bc900322efc0eb801500b2032c8e784c323122f145e180f9000a113497a9030803300545e18005087a2f140038bc900ba032c22686930dda1a2c06980d117be2f443668bed0032015c2b684e717ca027c3188bcd07460ae4768820d1232063c0e1409f800a157422c88270f5a408202bc6cd17da2f0c377817502ee43745878bd3067e1cbc5f191b3179900660038bc9000a113437685710af22f8c0bb888e802b2f1402e805b019600142268693007e00542b8857f0af22fa45f18019177e034c0688bdf17a20ba4366810b0e322fb45e78647229a13ac23c888d0cc10056002843d178a00545ef80d3177e05445e3810100ae2fa4276803680af034c5df8019800e2f240b780cb233100560038bc9007e001421e8bc500b2017400a8bbf01a22f443668bed034e2f1c08081370f6a1ee4416886108f6191c5e7805304f2322c8ce800917c500560038bc9000a10f45e28151178e040401b84eb000a1134349868b09ce45a2003c05d0196001406a80cf0032001c8838bbf0d9a0b4c5f68bcf00862f6c21e8647002a2f1402b8bc70202027c23d903f21c5027e0218bdb000a1134349857f17d2140c8a64057800a010c5ed843d02a247b45e18be90afe438444b401581aa001c00c91070d9a2fb40678bbf05a62f3c0218bdb0c8e015c027913f0029015e00286230c4a010402b8974802b001c06a8019019e2efc1698bcf220e1b345f6804317b6191c34a86ef0c4a2f1c00a8bd507862b541d382d517ad015e3188bcc802b005401f8113000e035400c80cf177e0b4c5e791070d9a2fb40218bdb0c8e001415c8bcd0c62188c31280c31395005606a8007178e00640678bbf05a62f3c88386cd17da010c5ed8647009e001434a86ef0c46189404f82b9179a18c400a897505aa3ca45eb83c515aa272c0f481410ec6234c5504015800e035400c80cf177e0b4c5e78bcd041e001488386cd17da18c45e180fb00862f6c323843d00ae017401d86230c4a01ec00a8775139620cc3df81e908f211ec0c185ed17d1027e0fd81ba800f006406e80cb000a11343118629007a0aec00386710fce3384027808705a6355c67f809f0246324c060811305aa31046b7832508323c12091c6290c460aec6708005089a1a4c34590ab1882448415484df0159030606e800718d600640028671089a1f9c6ab812312721f0416a80c11add048e06e8007003219c4027803d010e3ca407b82d319fe016409a834f06c1027e06e8007000a18a400c86230576338433882d319fe083c027803d010e3ca407b844d0fce01643e887d50f52048c635809f06c1048e6ab803d02261ffc620409f80b60d3c82340078c52006431182bb019e0014366800718462fec318809f1822048c0a28c17029e014c47282d1068605a43c0872f180a05243928b5b139a11d40a38b8882d3305c60881fb000a1bb43118bf10b3215e48138bef137642ac0f7414f819e001c0a28c17013e304400280190d9a308c314862305762fec318862517fa191c0a787291761053e366871f1845052660b8c230c4618943978c050e4a2ec20a2c0cf000e027c608800500321b3461186290c460aec5fd8631007a032c312814517e2042c5fe864712ee16a497e8c05069a2a820a2c123000a033c003809f182210f400c86cd184618a431182bb17f618c401e805d01961894028816d0b5201e4602827917fa191c5ac8145104a11642a790d10ebe20c460f80230be611ea0a2c20f00ba016c3ef87d710ea093c8a8837b0cbd048e00280cf000e027c608843d00321b3461186290c460aec5fd8631007a0174065869309d614440918051028a43440b6854f00f2116413c881d17fa20a423c4145807a001c31480190c460aec0678bfb013e048c02884eb182200143668c230c620174065844d0dda1bbc60b814517fa09e43c08079180a) (ReplayFast.packedGroup 6 0x17bc7b140ff85220f2c1d740c9a16a3ac203ec07d12dd030630d8b50813f0abc71f407da396235a037c6a70b99018e35f82c280bb1aa448e403380fa033407f803280b71c04698403f860a1c142f286a7007d01661848e8e8083114c758403f87a23da41d8403d80a6013c34d82e2806f3adc277925c8033066c18c9220802f043c8079156802b1a8c8444011800e001422686ed0dde188c3148011002a314c0d981a9036e31cc612856d022a317c2ae801917e2034400b8c5b18f60aec62b8ed90c62444a00bc01501a6034463586cd18b500560088007000a113434986950dde1a2c00a81b3035a06e463e8cc50eae32b41e18017006e32f426f80d3098a2fdc2798ab9074e027a01bc007002200540d986290c46005c15d81ad18fa06e4656868b0eae3314002844d0d9a4bc401b8bf7010600f43a786230c4a273c5d981ef05a24cba01ec00700b204e48ea84ff0ae2404466440378c52188c15d8005089a06cc36692f10dde06b434a81b9078632b434587570c4a0b4c00c8043265e049456a8a6507a22eca00bc011002a06b400381b303721bb434985db194a03445fb8019024e049400b910321aa32a40d58ccc802f1a2c3ab8cc50d2a0b0464e806d20a90056008803d000e016402e8005089a1bb400a81a9036230a4662856d01f2157408f87a31052005c65280d101be2fdc65e804f008647b420b8cb919923ffc21e857f0495005e0038cad18520044002844d0dde188c31482bb006e32741a0803f17ed005600a8011000e001422686ed0dde188c31481150032005c5fb80d301a232f465282bb0d9a4bc40658011007a042c0038c29000a11343768623198a15b42ae8953202a16a443f40178dda1bbc08a8015002200f402c80cb000a113434986230c5205dc0db92e70ada176c00b80d301a2018c2dc857100820aec366810b1db2016c6248d63023a339a02dc005089a1bb42b6862505da24642618b151e5201548a38055000a03e42ae903111f6354c1928cde808300146428d21186204042ae9016802f1bb4002844d0ada05dc00c8bef183615742dc8571229d0056008803d000a113434986ed0d2a1bbc31186290c4e15ac00a82bb006e010408a805b036e4b9c76c85db0786005c60b8bef183630245fd8559064a23ec5178a4b14a200c41e985e30142028c4fe40178dde004400a80370082016c0db86ed0c52188c15d8ed925ce0014226856b01a6018c36680171b7231146718d5d1b6218c419290da80c71bb434985db000a113434584df1232369a00bc6290022188c15d86ed000a11342b590dd02721b3400b8c49185a43ec627855516c5005e002844d0c46156400b8da11aa6337c97f9112802f03e400b405b800e01640028cc118522fdc2ac80f901a6047c65e87a321ba04e449c901b19710106314862305761bb4002844d0ad6001c37781a9036233046148c9d17ee32b41a08559007f0c940698a4f197a1b3497840378c52004431182bb000e016402d86ed0dde006408a81a905aa01ba00ac007002a32946608c2901a2037c07c8bf7197a010c65c80178af2005a00ac0110dda1bbc0d481150032005401f8c170af200da01fc57101a2347409c85791a3100de6008c11007e445a00ac05d002a03445f780f9002e305a00cc03d0c52189c1be401780ba00142ac8c32802b00142268d1d1862474407c8c328023001422686ed002a035c00b803721ba04e40088d1918b634742bc8567000a1134349868b09ce00646904011806e005c00a80cd000e032c0208011068623940318c5317ee32841a7809f85aa32c2008c037002e437409c8015019a016402e801105a62fc460b8c110af204ec3dc88610011015e2ac90148023010401b86cd002e437409c800700b2017402d80cb000a015c0318cc119424cbc65c843d0af211ec8d0883100224552031c6cd0dde1a2c0ba8ed70e5248dc7af83712402103c46d4057808200dc366801721ba04e400a80cd000e032c377862518a62fc44b190ef1dae0dc40eb831f1525010601b80170d9a4a8a01bc017002a035c06680d9000e032c65e8c131a3600dc69c8da30e5a11c201bc2d319fe368c63586ed0d2a1bbc0ba90ef041a35bc1b881d703920d3c6d485970ec60f142bb8a7914e20fdc0114017802a036400380cb0d2600dc65e8177002e01048668f450419010600b8015019a036401b8c13000e32f40bb80d71a361a4c28481d71ee9005e01b801501b2035c68d80cd1826001c65e80cb05a633fc027817718d6001431186250c4e122400b85a900f234e497e827f050e0d346708dad267218c455040179b2231ac37686950dde005c0649115206607246d4859d004617742bf87eb128500de0658005089a1a4c8a680050082005406b80cd1802010c68c8c5b006e05dc37684eb0a06167469285b90afe153c30284cb1a41010601b8177002a033406580050c461b3402b805500862fc4611809f25fa30144728bfd069a010476e827f17f618c454c4041800a188c02080631219027e0bb80cb000a188c14285a900822fec3188fa880af001404f8123050a015c02988e505a63bdc1a18bf117de40542ae8c1a80af1b3402b80c08247027c36692fd11ca04d4060cc231822191c5fe409f8d9a027c0608123026b1b340bb872b058a3b3a091d2fd000a188c3128bf118462ff4602834d1222))) (q (q (ReplayFast.packedGroup 6 0x2c5a1adc8b91e9a2c4a15ec03108e2112a13dc1bd057a06fa10cc27b06b608621a7c349069e39323ffc9a9137a178c4e34115822a11a218dc627063512de286850f096e122a007c03b0f061e3c265916d001e364a3f7c7ef162d085e10b82450c521bca032c0390c62127403246bb872e0e5403c40cd809e1aea065c0cb019a013c03c40dda0de15ba06ac4770a21033606a80cd01b2034c6e240cd9b9a03346f440d581aa03740678dc88fd304bc3f48f82846b08d423347ef95d6178c58547ed886231fa3f5cb1707a627da3f4c28106811eee6d58487089215b219fc6290d161bbc760833e89df1ac496644e98f76298a05dc4ef1f8e13a405d47e782c24bba0a9c16d08b1004e27a81528017312c2ac800b00260432283c5070ebd1f7e22e80308fb705d407882628faf10bc7cf4663809e198a11fc215047d02d6349850a800301248e180b500021dda3eac05506411f4e07691968f9314f494f45d7845231543e48f8a86e312e41b88ffb0892175a10cc21904bd1f4671984cb1b991f3e75a91fa8f7b1ef450947cb860a1f2a35dc0e500f107e635d89c883e70144029836e81c7423c0fc81f301c601e23e5c30314e509f6029827d00f11f163808ec32475085e10b82448f830c140c2c3cf03091ef62f78a0a8f77296c2f78a528f731c043828a668d771aec4de409f9c8a027c15582b11bad027e04f8dd281930f3c06447b782d2217475847af974a0ec450c47ad8d4a3562064c3051f0a41a432a880d10161cc41a287f306e603223d5cb1f15ed01de03b85b88f531aac39042d785ae46923cbd02d19761e5a3d3c4bd097e00c23d2c38f0e55191e25e86468f471bcc2b3844d00091e363c68f0c80e701cc1cc479f88a634b47c5479d8e723c6a3ccc28305120cfa0a6c1f503f208240a647938bae102c34d847704b247f23c6c3df0aa1030618280c08f1717bc5cb448184ba120227fc4ff0c191e262d889c48cfb19f457d85e315cd19f62f085e515d104268c585db021204c233dc3c320a21bbc18c8632830719f433d9226821b464c263903a816304040c1405f86120cea006c265021a1e6c058800b001a017a2b2c1730aca16e23b4c7691389194e0f98fe903e112063298481018e102c17182a3053e188401881411f910d5638885b1182a14ec91683730caa0d5409988888ec7199c491908724c21cac394817903c11606327866708de1ca42cf85808ec3199c491894b04f22fe2392c6c11f611ae62f084ab033e480c33c8f78811b023405643dd8316301a13cc28704f2194211ec3dd24260a6c1858f870d7208f40d682c68e431ce4964470b8962112a33bc66b0d9d172633b85c88e0f19ac7ad46bf85020e6235bc3f92551041e08392308d6b3b2475846738a5e496a26bc32d14ea0ada090c02f042a135c233407d80fa0482338c07d25c1105e03e8416822701f4089466380fa3e322a9c07d0aa5198603e8bfe8cbf01f4971464980fa485a323c07d204518f603e91f68c7701f4731419d80fa0672049c07d012516be03e85ae8c7301f47bd45a180fa1682230c07d08c118ce03e8f808c4301f456945f580fa3d1a2a5c07d0a95177603e92748bab01f491745d380fa48d22e6c07d1ea1172e03e92188b5701f484645a980fa47e22d3c07d2391165e03e91d68b2301f42d4456b80fa36ca2adc07d2151155e03e85d2859301f4164455180fa3a8a2a3c07d1e59146e03e8f2e8a2f01f47bf450180fa3f6a27cc07d0a8d13ce03e8c94899f01f4636449580fa322a247c07d17b911fe03e88f488f701f4448447980fa3aa223bc07d1e6d11ce03e8f2a88e301f479e446980fa3ca2231c07d1151116e03e8ee888b301f476e403180fa00c203cc07d00f1115e37692bb000910be37d8ab0862f01f43758319062e0a6c7c0442b80fa3dba211c49f1299106639a8672826f1aa409b440f87a240da1dbc70f076d103638785ca87fb1bfc92443ed8dfa38721d8c3cf25a90e9e37f92ec87471aa4385439f80a20fb21cdc5fd11290e463808dfe87171a8c96843858d46378a1b1c3cf06c50df635192388177124405d43718c0211fa1b6c6271d310da6380870684071ce410143678e1a1f3a1b1c7031a790d8601d9164849701f414388f4811748fc26a808b2121054e0a980f90afe092c87e40a58d72118c35b821d04660cb4770807d08c6150479e8f2b014a139a1afc07d0d2a4c0a191c199113d0bc629d85b10ad10bbe6e78e39098e38d2165c76712550b164b9892b0ece0afe6d7896c84df211c83a8b5e84db148c35884af09be11340028f48841f01f476a8667215e16bc65d4017841e005a135ca7d001109a6358864f12d618940598923210e0b2c777909084470abc111426380fa4632127c0cf0f31092e3ce882d016a003c23b402b85020cdc0159042845b13e484842058a76133a100c5950b32051c30941ff856202720fdc621115507a603e80790b520a1c39541e180fa03cc8ee85a90e55073e356866b0c79070e03e80510f1906ae7488de1098e3a2a0cfc6fd0bc2353c915419b805212d423484e6830b41a411488ee82d31c0c7c9414f8dfa17c470e41498bc21bf43538d4f108d051622985e5026904ee3338bf8826f0fec1e98982826b3d6445b8eb080fb01f46d7892e824b1bec7b141238cce1ca208ec7110f5d043e168836c8217) (ReplayFast.packedGroup 6 0x2ec6cc42cb817a1bb48f980050b66053c072889710620cc460d8da717ca46146de414f817a008c34585b30b621b4439381fd21621d6a05ecdaf017a17ec24b40bd829e0f9c0a78743017a3ddc3af83b91df102f605e89c913421d9c4e380bd829e16c4947869f029e4a3c16585b3017a0bcc1dd88dd0b6602f417983bb029e16c41ef928d251e0f1c29785870bc21d9c37e8b9f13ee0eb451b8a7b1a921214181835a8b0f053c2d980bd07be298438282f307764a3454e8711142e2c5c297928f173e0f1c2c384850b5e310c83f8ba28777053c94783bb1731161e58b814f251a2d5436285f1031a1aba1ddc52f251e4a341e3859f175e2c6454f8a190bc21bf46a488b9109e1fcc2af844d016e2e941ef8a6304523fc20a7c14f017a16cc46c83ba8b0b1d9c56b414f9b5e053c30484978596125a0a7cdaf029d125e2d983bb0179053e3af85b10d3e02f43af8331029e0b2c05985b305e60fc40728897092d0cc62d985b110ea246444b8584829f1d7c0a782cb92da055e1658972829f1d7c05e85b30b620f1c17983f1075a07a403a81570662053c1fb8767172e14bc5d3924b16a9161635884e50d9d055e059864f0cce161c3d2815687770bec0f4414f922e2b3c56b82f3029d0cc656c8b9912e62ebc5d48b5705e6286414886a9200e3522187c319077618ca07ac2f905f601e205ec0f51e6a36bc07a875f0bd611ac2fd91810b8e16cc2d883c7017a1b4436a89b70caa0c3c5c9895f172e24fc82b852716610c3e4e388d9116e0c362939056817b1d7c2c5864f0b0a460439f85b30b621a3c34886b10d6611b41f8844b20da3be4198830f061a2dec39583770062192405e82dc8d3f1a7c5b948eb88a62e8a473c94b1625239634786d4847322444e440f5847203d46d7889091bb2e5c46dc767161522464d0882b8ece271a11ec82b133508e64e480f584721d0c07a85430bfa068c90a85470de503d611c80f5047a0f9c2d8869fa4e62bf211ec23907ce03d411c85b1078e167c11e869f123222443b38f2116a922465758b1716161a9c37e852f0ea222e442791810abe114c588469f8e7a1a7c579423d81ea08e494685b1078e167c27586c5112208f43b385f1953a302c5cb8b390e220fe46aa423d89d623741d6823d0be1224611c83e3112117c653d8b17161628dc38885f106061062448c23909d603d42d883c711220eb2454ca9d174e0fe43924891831a1d9c357c96d0c710eb644889f70d522c5a07ac5b116e608e41f380f486d319ac634423b817e3e8a11ccdaf11b608e42d892730b622dca11cc187173e236c2d985b10b3e03d411d88a91232239c3b38b3915ae25b45aa8485174e1874360870d06d22e8c0e786ad0cd608e4369852500f10da6297870108a61a8c35783690abe0eb4390885091531cf434fc76716a91a265a68648847703d446d85b1078e167c472891911ce1b142f884ab0476483c34f86ad0d661dec1f688a917461a2450b48e591ca239e3b38b9691cb1ac42d985b1047621d496084e58d6219ac32485270152139211dc5f1241e1dec465876712462b5c5d383f70e4908e611c823a91c31ac429386d481eb16cc1e3859f175e2e6437e85e10a5e03d459d86a70ea222e4427855f089a237e22980b7174903d696089730cde192431e8527015203d246dcdaf11b523765858aeb15e62c442f88cf491b72c642d881870eb72bf458b8b0b155e1bf42f0875b07d227dc09b88d714f51d6e2978b170bc21bf455783c707e228dc359830512462c4c38684190eb622c246bc14711a7102c82d48b78292269c4d586a107d922ae3508a148f831a943e048a994d22b4244fc5e51675053e5618abd13e21aa40a7489da26e2c62272c89d09c9039602780e4913b12c46ed48978b66078224ac0510286079c24a4895938a0f04594481d8202438a3e2c65f1231124e310836a862f1bbc18b419b8146066a01bc493006d18ee2fe863a8ec71ce493d46af8bbe1f12336c6af0ec5083e029820e869320741a4435f8dde0d7a11cc66d0471173620585cc806f036401b459380aa164a2d4c6ff1f9d152e3a0854a8b4f1a6c2d4450d938e26f42f089b6892f143c24b850d00aa169a448c85d111f2c6434bcaf30be22c2a346c68d0d2e139a11dc23b07e121d64a8896d0bc2257a404c809162d125e287891f06931a4c28640b1810602c21a3c349068e381a009c49700251f4676880ab12311ef63de8a1885eb2e047f18ba485df0bd417744c99bb213242658e6885eb21d43e842f385ea0bcc03c488d831a0664308484187b60f3c55c415b82b637f23d3c7a7231508e611c904a8fdb1fb4420487f8952067a420c84118fd21d626484c51b9521864db89c70bca26a2047c08f040d217658b8af316160fb457e44198dfa1062424cfab0b712106219842d1c3d20ce49d896d0bc6257a418c0eb03d120b60aa8c72905726744d18149133d19f633e8aff15da177c5864829866a1caa0abc6f30e560cc45fc40e581ca07a2006c1570019209e04480ac904b46fc3ef4095896a02523efc68b0d26137a231c68b0d26139a15ec4730fbe0af208ac6ef0dda04521f7c29908c5040e08183ee90472bac58b85e515f9207e03485b8846308c4018400d869a0032066c2870199207686680b4858f1a2c34a82c690270dd4542480585222e42401c89d2542)) (q (ReplayFast.packedGroup 6 0x2c5c57584230a6a1a9c4618097111a0702118ce2d084e101473a41f99d1207e40c681c1037e3cfc7f5810303e1048609082311d11048630881210c1908c60fc92230f55023606d801b017208c411a81fb049e10cc71e8611011a1832127c23516062c2c58c8b1715d627dc68b85350e1e0f6c433877b146e2154465858116261c941f9921c811b1d0c950888d1cee070434882a7011a48fc5a64235937e1ef41ec8a268463036c00d80b9173e07ec11887ab0c1a36ec71e843316062c2c58c8b1715d62bcc68b85350e1e1d244338ecb11460fcc1808eae84631acc14d8743062e19ec757817b07e608c4219843105ee388a118c6b316062c2c58c840d0d820bdc4918b12830703b404641218e860a6c35983170cf6079475740db803602e45cf826d0f56183471e8dbb1d1210cc5798b0316162c6458b8cfd09561b1438785350e9a1d2443488671d9621f445183f3051a3c5200dc01b01b620043b387ee81b7006c09080b904621d2c13680db0a9e17841ef885c81b702e4118812104da18347438e2f03f61c6435884c30036229c741852703062c0c57e8af301b61d84589848d08ea3a020c1ce2f03f61d9c21c843b0306397c72b8285091e1b345fc423184da1eaa00dc12101722e0c5cb8baf003624640fd8231046a49a43084235967212a42f78535162e38bc21c84270876397c1868e570ba2174c0bd812b025e15447e08d74846302e40908b83172e1d0c14d86b304621834446867a84632ebc2f78b171c5e10ec17b8e5680372ebc5c18b970bde1c3c29a8b17024202e4136860d16aa38bc74384ab084e006c21d81632556395c46282d510ca37cc12785d082431d3c05c8b83172e2c5c5d785350f1608c448c8b39095208d40fd8433085a106c218830d02421744306817b1c4a38ac0df82fd05fe3bda186c70f10ce1dec42a88cb0b021c945d34235a5423aec0978f0d032a15bc762853f046a11c2118cb83175e1c3c3c58b970a6a2c5c05c841b04da2d5425592ab118a21942e8817b20a2169c5d6420387aa287a090c6b305361d0c33d909702f612942e840dba0ce1e34786812f032a14fc2b781c51e1a04bc2cb86e908e204841a040899e1a04bc75d86f10a8214fc0e28341011208c2064c76715b102e604180b9040638b40fd80c9087610e472a8e5d050a0bec06d420383f6020c064820317062b5c5cb8baf0bde0fdc7da8a9d060e0edc0bd81c11d761f4448c905504d220dc75a88a8840707ec04180c90ece060e5cc88010bc22dcc0978f0d038a1bc40548f830fd2036e1cb807881932c0c5578b17137e032474486111f6a29ec44e92651cea2bf40f28eba81932c5c58c8aaf1616178457e812f1f8a06fc53d889d02f63eec78940b9810602e46b080c901a6020c6b080c91d0a38b40b1843b0872109c72a8e5d1cea0a1443c8e0f01b62e0c5cb8baf0bde21ac74489c703da093c6f840db8ece0f7c5c28a630a6a15ec18286ff116103265cf8b0316162abc58c8b17146e26fc3878535060a1bfc40c82030ef617243a840b9810607ec05c80c901a7161456c40c981a62e0c5308b97175e1c3c29a830507ee0edc0bd85c5038206fc06d8b710fa21c1482a830d0cea0a44064880d06ce2e8c3f28ebf174d036e04b8a610256036c59c8183142e0c3414880c90d5620345d187e5248a073a0c1c0a70203192439440db8156419c50b80c91745034e3b383df14c620042f08b7320ce3e7c06980c91e822862069c4270842109471083b105ee286205ccb9f16062c2c5578b19162e28dc3f785e10a6a1c3c37f830515fa1d2c8338f9f0c361f347a08d5913ed020e0fd83b91f6a036c0c184330776106c71d8e3d1c62184430681e503d607b42758e191c0637ac080808301721e6c3d087b31096406c71b84ff1c72127c069851e83070ee45cf8b0316162abc58c8b17137e29ec44e85350e1e1d241e98307030627dc3ae8707118e3ee47cf40db8772105c3a7841b17062b5c5cb8baf153a0f2c1838a17076e036c0bd812f0fa2070206dcfc5037e2a740bd80da882f0ee45858b170bc2105a1ddc3bb079a289a20bc7ef155e2bf458b83d3025e3a9c4fb43df8ece2e621ddd07915b10ee61dd83b9155e0f4451b43bb95ae29841e48b1687730f341eb8a30875b26844cb83cd138d0196002806506c2337a1bfd2b3175d0dee00284cb098a2f7a1afc005089a02ac23143318d821b147528b52861b29848348a1684a7094c16e42cb800a12742488da0847b08f41bf8381144108f653b837b146902f693b8b70817702ec48a80bc829f25444b38453127502ee2d880bd237e001434986ed0c461a2c1e380bb12da25448f989670bd61a84229893b09be148c4a383ed12be17ec1d640bb817602f41e3814f0cbe16c42d991bf061a2464002858b047a366407288971062306c6d38be5098e00da0a7c75f029d02ee05e84170cbe16c48df85b30ae2171c1868919192e02ec1af83310b1a07640088c7317d6331205dc0bb0b160b2a186c6930d160c3484a81e8861b1a2c368830d0da90eb6162865e86b7039433186d4866316cc1ad80e503d220c4077833086b71a2c2d985b10da21b5433781fd0d12139485c8663066312540f8423d8bd61a2c368872703fa1394858823c829f02f44488022817702f400285b30ae2105c0a780e5112e0cc460d8da7192e) (q (ReplayFast.packedGroup 6 0x355c5ea8c09006e354a098c1050dce08cc098457f989631222bdccc1185243e463e45798e3200146ae8c4b186d0566471815882cb05943e38cc08aef01340238c108ae7188c31490d507d23c422b5c0050932126c6d14557a23e44b2005c719000a36c46d38c4900162f922a9c005089a188c3128cc5195a4cbc978874f17651546141833a82cb05940b18ca882b333040ac8c52880f27141e084068a8f27144b3865712d115060358f5488e311c42b4453f8d5a190200ec027003a009414e86328a3b26847f289c48a17124424d8d948a03070c1ae44ff81761cb227dc6910da90d3e2cc84410acd0d1e1a783471c11056e27d816102b513ee714815d1bf5135629d859889a7166c02a8500845708ac2ca4493800a312464b90f91b610dfe5548b18847b0dfc249823d102512e653d8b19161635ec57944978b6601e224ac1471fb23c7a1c4c3891389124e11e8af48903127c2d6445f9d0e15e4708437f847a2912039c07500e50a9e30682a68347068c1bf443185221cec40a442d8d5a19da211c48f179630ac03c441b8ae615fc70644178d8611d441f8f6b09ee46f4326440d86ea1a9c2d443ef8346151c2d543df9f6a416c2cf85828777102c92a43b78e1e0fdc954836711890ece5028a1a84af095c3348650875b1aec39643a9a4c212021c3c70108a61acc17b90af0daa1954289838687331de421743959d0239f42bb8e0a807b154c2028bad007a18e205ec0bd016e117c01843818dfe01ba1bfc553003210147a482a506fd0dde1bb872886ff12fc25e803d00610d9e296836686df12043c9436b860e28921b3c70501810c5e38b830711450c3617b921e83e307d443c81f0855f37442638e40801b034400642a78f563a2214cc4fb0a15094e37693130009093e095812f073108fe2ab85da846b0a041b742338dde1bb43d141f383e60dac24986f10e1508c606b827104470abc5f38222812b0a8c04a4167a026059a117cdab1dde452a087c10f06d502c605890851fbd06fe3a084b907de425a001c4711dfa00c2000d1c300021ddc3cd80030a3906762928ef682cf08fc16e41098dfa1bec37f8a4e81a708bc19d40838d5222aa011c29f04a5006e069801b0dda1bbc37387a30d161d5c084866101a6006c37686ef0dce1e8c3458757004600140418d5d1ac61554939412186be2462084c005089a188c5858b17137e2bf407585e109de18346de40eb96222d3c57e40d38cbe006e3aa801a81830c141e48eb881731cec060408986120e3c8268fa68037006c2b580eb01a6022407580b91dca042400d81fb1ac2063c2ec81c1012e08d40b38b85175e28645ab8b730d520a446a481210dfa14b445d8dab24ae1f9405b8a9f056e2e9410e82291f4e298a0b3c767170606745aa41219cfe193c5a340bd8466073a05cc0eb01a6042400d818f0382029c0df85d923b6022407580b91d0a07ec09081671c1e02f43b38b8516762dcc2bc8e7f1b56237c73c40bd97062ce45b885791cfe36ac73c80b711d502e6084801b01d60ee41e680b8811303ac06980bd02120224075801b04621d9c127425b853e3b8a127c18f038206fc11a8b731ca6227c05482a70e5908d60c781f723161a3c25f84d5247e1b52118cb83175e06748748b54833b285c1fb86c51f4a4aa453088c9118a3acc34183b3106e19740bd8a9d167232cc5b88fb524ed02f607580d300360424118819d0532036c07580bd0ece093a05ec01b021208c40ce829901b602f2118c0eb01a6042400d8601046208d4127c1090036476c44f8b73024207ea11ac2310ece03aa0b3c10302ce332c324926a8463042400d8601017b2e0c0758baf07ee2d5495488c9068a1acc084801b031e476c0e08b3904622dc405e82f7052e0b0410e8f8b174619ac05b87d323cd08c6084801b031e06fc08b8b8301d62ebc1fb8b552552231c3f98089024241744e28a61060a0e0437c832a821303ac41589c8811b096c4b5408981d6006c1dc8ee5011a022405cc23101720672044d1db01120422118c01b0c0203ac77283b917062b5c5d7837f16aa1c3c39d83f7138a1b1495487071192231c8ed812117462ce45b8861b0e02129c351852d075221f2046c0eb1dca0ee400d82311dca1acc04685ca82130f3456185e5156d03ae00d8b0316322c5c075810903f6268411a8e890be62bcc0c7926e846b3a1458c8b030c022bcc11a889d12962c4c23a848d1cfd08d65798b031cea4aa40f588c51c1e1de42bc842f1cfe2c446d580b682132c5c5578b0307720f4c4fb808915fa49dc37e870716221a841d6818f23b617640e081bf15d62bcc04b8117094e114c2698d9f0ded03ae00d80eb1342063c7e99177104503ae00d8b1716320c3408489a10eca27140c781c101d608d2084cb17163226843008765138a2bcc4fb8b19155e2c0c0c7824f038206fc51b84d51f4a04242ed83f3113a1bc409e430d862e006c3008b19162e0c343b289c4862f08c400d430d8036476c090882285fb19bc1ca873085ab149c03c42a786421ca2075cdb723163c2c34780eb20ca19ac369424f831e417411ac5f5104508c63a090810c2907e614c8030824314f42b4812b031e070405386b30c92159c3e982f70da5036e3a08f4a81731acc046c2f71d41006e00d80b901b602347428e2d024207e42f586110c1a13ac1188b031616) (ReplayFast.packedGroup 6 0x317a01bc08f019a002c0238177006e0784395868b0eae07f200bcd631a42350c6828ce71892325c1558016819b002c01b80f10d1605d4131847b0da100de01b800b261e092c0e640cb9ac6350c2148d20811f011c03ec0bb001606d422b9194808f011c394404d8d2a188c34582c326322852023c00b006e1f6c39640378e5a4c3c00580ef02ea040200fc00519aa18c46b3400b808e013404786ef0c4618a439586cd006e002c19e833b05761ec4097806480170134023872b0d9a00dc02a81590016013c1a480510022011400f8005089a446403e92310b621f7c0a88055000a18944ab8969128e24ec23a84c51b2101f60269119008e00dc0478884806f0134023872b050e1b34005808f0d161d5c03e9119019605cc1ad82f310620d248ea8661100600da065c005089a1f7c8998457019501f6377833d067605cc7ca4047809a023c00580050076113434581790e4e0a143ab80e5220603e4079807d03c211640e1864b008a0b2c2a98011019a05547ab87b5008e04bc40f8571103a019423181ad195e21d464b4065800a188c0a74047811e002c39380e5220605e407c807d0d161d5c026828501e611642a981e1038603340aa864b248e011c2618064819b18940754047801605e407c80e5009a0a14079872700fa078404781c30cc614a42759103050a05e422c868b0eae154c165864b0c4635d41a18047035a0b1c0664047802232bc2c9804702aa20cc63940e5811e013437786230c5203941a082bb03890396047800b009a0a140bc8005089a04543ef807d03c2198c1af81790d161d5c3118d75019b0334072411588ae01340058179000a188c07c814f03c103e60058727039903960bc837305ca35d449688f711d2185c1d88916819b2264408896c809b023c377804d01ca033419d872b0c4618a417340658022001431286270a9e16c41b0848b1b42437c03240cd811e039406640eb92c625a2072c00b0d161c9c36840cda2821a5434587570e56435416080e4819700143118a4d14ba28f2026c68b0da2032c047868b0eae002c39390b1019a16c402687ef01d604bc86a40eb822e1a54377868b06760b04075404d809a002a075c6930d2a188c657865f064605ec48b892d11ee0d8c47440e58c4628dc58b8b110d3227da066c00b0c461c9c85880eb00090136662804d1a41032e34586d1011e002c377872721620cf486a9133146d023e002844d011e050c08a808f001605cc31286270176122c1e386930c461a2c3a980cb01e614a40f080e50a2206bc2f58caf0249032e3458753022a023c0dc800b02e602ec065872b10520a140d78d75195e03941a4839f019a1ffc0f892930c19033607c8cc481971894313800b0176122c0ac8115011e06e40b9813105721c9c14380cd0b72032c0a8837b127619c20a8ccc519ce350c0a887e681f320b407c4159800a124424c8d90811f045400580bb08ae023c41286cd1091023e22b800b0176212422b800b0176207c3458753022a0ae4393865f12322ef4662808f02a310e46a14139800a1134349914d239a019c33841158d161b44002844d022a04e40a1c1b908c504e608a800b02e61a2c3a9866f06b6002c05d81730b7204e40a188330ce1050e0d78cae822b002c05d8457103e16e40b68143000a113423181b1162a04520a1c00b0176115c40f868b0ea61f1409ccd21001602ec662868b02721b44026c0050c4a189c2458d9909220134003803b0e4e350c0b082711e6504e6662843b1a41023e30c8cc51a863124673815b000e023a092c95712da259c4af81251275002e005872c826315dc16988ac81ef099c1328d0c80171ca407b800b02e204e4098838f0c4a18a484e81510d2a1b3416e413982860704005833501ee1b9c119800b1996437409c850b02b20044002844d0d261a2c0a184e7195e1d4c48c8db1198a1ccc13541438d16002c373823303721d5c07b80ed195e05c4394828904c61f540e1807112ae21d439941058fd62aba07bc00b220605c4002844d0dce188c34586250c52189c07b81af020a04c418e838f213a08cc3ef8757035a053c32f8031123201ec6d38ce717ca358c68284c703fd03de0058005089a1a4c373868b01ee138c1198caf03820cd466581590b0603e60028cc51b4e325c5f284c7235503de002844d0dce03dc6608cbd04661f7c8798cc481ef002c002844d0dce188c34582330fbe32bc3a98919037210cc6b1400b8286002c0e881430016071431187290d9a1a2c3a9862905d603dc86e80f90e7a04e412982e786be3c42129c2eb0d2a1bbc34583410582200c0cc8661077a05ac18f895683a31ca4366868b0ea6094c002844d0d26188c0d884e7029e197c48c8db1189215642b986950d160b0c98c8a0881f330dc2bc80f918bd05ae30784090c19050e00585570e320b9c24981bd122a03b4657800704a60014226862512320bb443a8b15022a11a40b5878104c609340e88139028614320e8c005007607442858fdd0aaa3e6a173c7190af60012005c253000a11342b587df0b0a03dc005837b165215542ae8c4481ef094c0028623029e197c38c868b03620b9c3ab80f7123215fc6d84585995e001422687df04a61c642498583922a2462219c43301d5011e023800500761ddc55f800113b1037e0038cbd01be3292285c50b000900de002844d151a))))) (q (q (q (ReplayFast.packedGroup 6 0x34034800f0b7a115c00381b5034e06cc3ab8caf09ce20ca007c071001b197c0078001001a05dc003800b000a1134349868b0b7a115c09781b5036644bc33084e7003d003e000800d02ee001c00580050d1616f422b812f036a06cc89787570cc2003c265880317a9003e002844d0d261a2c005800d000205dc2de84570366139c0da86610eae04bc89780b5050625fc51e89ff10824c82006c915001e0034003865f0dce08cc000800b000a113431186250c4e2464261846309de06a42448407000a36e46278c9b1b42057c8ad400f8cbe1b9c1198007000200142268392801b2454003865f0dce08cc000800b000a113437786230c52246409084631e2243b40db8ed922660e22003c007001a00040bb800b0d16245436781fb0a0e4182006c00102ee002c311862512fe16f469090eb08ae350c0da81a70366358c0658c9704622f92003c001000a113400387df08c606cc0d481b7002e003a003c6e70466002c3118625019a36c40008005001a06d40d381b3192e2f9403f8011000e369a008cd6300161b348768f551a42032c13080d70445001e24d8006801b36c4624815f00222f9400580051b62126c3738233001a225200bc00b0d9a43b47aa83e10506005a008cc491b6200142ac800125ce1b9c119800b16dd003e6d88005189215646e0844d08c61b9c119800b0c4618a496082bb0e3e4ad45ba400d898e369c36690ed1eaa0f846908d4304c2035c21b80ea800f131c06c91931f5e1482000c00b0c4a001c02980550a82000499789688003001c00586230c4a151c00580070a82015416580510022019c0298045000a00ec22686931b8231ec0478155000213ac8a6824d234d0006005854100a231ec0278c2302aa014c6858dc100aa0b2c0088069008a01ac00291e317da09340008343069a0e846a540078016001422686230d1618a401b800d001e0d7c58a84690042115c0038f250b7a30a405a8ec102f21574666833f21ca42cc527402182e646ba003c037001a002c311862508ae101c003800b000a115c79285bd016a05b46278c7b0aba45ea007c04900960034007802108ae04bc32f8655000a010c265804d0cc244bc00f404d8c52189c22b81270062197c09c8671035e140c0628bc7231e2fa2025c00f0caa0732024c6290c4e0034007802108ae049c018812f0cbe19540dc80a10cc2007e3148623048a1a2c3ab8803003e458a010c00b0c461894203400f801a00dc00286290c4e00842a78457001e33340038127025e00c403d804917da132c04d878f0f2a3eb441088710f86012c003800b138a17a43b5820680970014030815508aa31ec21e858f1b4101263148627009200c2007c00b006e008422b800f05d200344bf80650a5224544eb85f90fdd003e01b802108ae05cc2a7800d0016001434a86230d1618943148627009a333465e897f00ca02d413e8499098a037c8758261050632846548c9d0096049c018807b00da2f2456582c3001e02741c18a0080db06e4050806d13fd013622b854f000a113431286290c4e001c03e910f1b5a1314093812f006201ec0248bed021a429c21e88431b42476428c40498d1606e4050875701e6359a010c00d006e002c2db8edf1e4a02d40108dad0a5217e42c14021801600142628894801b00dc005800500761134662800701ca153c22b8173001a370424e802109861f7c23182e901da42ac2b88079192e09840268c730092055469d881c809b15c4002858d0b1e044c6de8d99010e181427a8c1a8043002c01b80e508ae03bc1748173001a37043148627024e04bc01880f7009a01d4294891500410136002844d0c4618a4121842b256a013207bc68b037202843ab8d6301e7198440140ef806e039422b8173001a0732021c00b138a188c3128b350cae2cda006ccc5000e002c002803b0c4618944bf8065016a3484875827d04c2350c85e8d0502c2012c4458005092212646cc8da70086163c60d800d18e503ae682804b1a42001401d888a81cb00dc00586230c4a3c9405a80cd880e370205ac00b1ea900de00586250dce08cc3118407006e1b9c11980050076188c6e08ccd1b72001c24d855502c62dac4a7865f122a048482a91a70c4618a41308225048233b201bc6e70466002c002844d0c4a189c05a84c30fbe13bc36690ed07c212240b28037138a0f045b68b45019a10f41b08475000e427c66040cd9b2a1c8c69a40b58dce08cc00590ed122a27143e28db10e46350a047c04f00aa02d4002844d0fbe002c2a08dad1846131426c893680fb002c20a40718016150402a80510c46189403889570a8e074a032c00b263d01760798590808f22640fd403781ee33bc1388cf0804311ac0fd400b806e002c002844d0d261a2c3a9804709ce01f40d38caf1066011c02e807d00ca04bc8978623006e008434a86ef0016069c1e189170d161d4c6b18be519ce31e415888ec80cb1a4c01b8005089a011c34584e700c901f63498037000a1134345804709ce188c22b814e808f011c005805d0d161d4c01b80510c4606cc0d48457195e465443a85711ac631cc62488d5063a0c940108ce680bb01f4023405787a60172023c0370016001422686ed0d2a1bbc345872d0ace1d4c032846306be06dc0d981a907861bbc01b806b0c52188c120834100d201440028edb10060d0c6ae8c3700ae) (ReplayFast.packedGroup 6 0x114c02085d70f6e21ec20e8d9a853314bc148830506c60ed4406880f068a1dec758855d0b9d037606e85688513472c00541d38a4a0962050cdaf15ad009601480250142074a13bc7011a4e157a0d2c1a5038103f607e885a846b09dc11a40a7814e14a2142c29705ee102c76342838c9e199c091872b0b1601dc0d0839708b109f60a38fc882af05b411d40d382ae034a000c157000105860ab816084e3055c211426b82ae18ea090c157024101560ab805480bb055c02e426782ae0eb2132c1570fb5098e0ab847084c3055c24b425b82ae0fba05ec157017900460ab8010833b055c0ce400382ae000a12cc1570d75006e0ab801a84a7055c16a409d82ae027207ac15701e909360ab84e48497055c179424382ae1e9a06ac15701a908fe0ab836e8477055c21541e982ae07a20f0c15703c108e60ab83208467055c93c423182ae1922117c1570c8d08b60ab863c8127055c049422582ae16ba111c1570b41081e0ab846080d7055c035420182ae18820ffc1570be907f60ab854a83f3055c2ee41f182ae17320efc1570ab5074e0ab82c883a3055c28d41cd82ae145a0e1c15709f106fe0ab84f2836f055c24741b182ae11fa0cbc15708f1064e0ab8476830b055c239403182ae00c203cc15700f105c6297813c82b30f4445840678d46019a0abc2bf02b23ddc0ab4159858a1044005410d8bca04f2069c0270b2e1aec06940df8e0a1b82000c6b30e82000406f4107820e2b8c1e48b22814b041c53740a38d5a0da2033c52f09523692010c53b069d002e6d789c7134221144d089c7001604f437e8185132e22649488993060e00844c68057036205644e088ff137100860c289971132264c183800b0ebe17ac4e389a1079a04f401089c30e2a10644de85fb00ce26e443080f68043002c0108154801708e444c89c7036e002c4c7812f13261cfc4e38185132e1cec31586a1014626a4052853d0bfe15b44d7844122ce129c8c5817b134205c4928876b101a271432789c300c24934148898c814b028c4d489c70016263c4c98185132e04344de8185132e3c7445d88b3068a3b344d08837131a0fa431a40a38016263c0978993138e028c05289b905e227143b589a0821b0f344d040a58c3606144cb86fb137a14d48fa89a124ae2632051c00b131e04bc46c85ff196601943018193032e1eec14f82bc801706144cb8993060e1d642a789c711b20f4437f80a3014a06fc2df800b098632cc032860302f60a3408683b52506263440585e70fe621bc43981c313821bd41148ff10ed9070e2d78d448017271c0db8993037e17fc0c28997060e028c28e800b131a0bdc18686b3124648f20dfc9c7030a265c18380a3014a1bfc1e889bd134206fc4d487ff09521d449418057117622e4146898d05ee20e43f986b31fe20874161809709a2144c90f41bf934226f44e38185132e0c1c05180a50dfe0f4439d86b10362270430d81bf0fe21fcc3fb8ecd117220dc928876b0ea226344e285c305ee1b944918715138506fe0c28997138e0c1c0d889c113420dd437f83d1065605a408b898d250e1474178860f0ebd029637f8185132e0f4446c86790d4e1aa435083af135226344e0880b0fe60292051c185132e0fd44d04095814602520dbc9c103631d1446c85af0a39061679a8e6f0471060e353887e82e30f241e583cd131e26341f589c6811f2acc0478b648297052c7b08ccb0b1202d20b2c3e31e81058e2f28f6482c3123c39641098d4e04243a8415b81761cba0acc5fb0a1905564e283c1027905467e290591f6904f66d78b7115fa1d9c5b991cb136d049618080430e861f2c1b58a30815f36bc304815114c617ac2fe8607024a04f454f8b99138a2ebc05785e116e614ec3c48d970402048c66340af975e04f454f89c516320f245cc8b5702aa28645ab8b99095625cc205894b001e4adc66b8ba904b2095405780c30d86125c27c820108de331c27b80b7107a0e645d241558d520a447ac88bb0ec6252c5d441518c1217ac2fe8607024a04f454f814711a6271209ecb99027a053e6d78bae827b2c641a18b57138a04f45b98143a45a3054178866f049d04f61e68a0f07da21b433c8f6d1ecd04966d7812482731b0c30e84ab0e761aa41488805086241dc45985c3074504c63328651202646d2092c7190c1207ea090c5430c8e330a08ac1df20b5044e0e5921282230c247da813d0b71043665981930c7e0a740fc40f787ea03da083d2c7156a0f5c519410186ea0ff202ac4f900a903e63e7872481ef0f3493240f3872a106c22f40218cce42ba00ed22d182a0a24010400180020072077c0010d8d03ae0008bc081cb000448f40df800206fa06dc00104b5033600081828197000406d40c58002425a05ac00120d50276000830e811f00041b2408b80020b5a043c001020d01f6000822c80f70004045407180022eb202cc00100b101b60008e8e80d70004319406980023d22033c0011a3d01960008ee280c30004905405580023aaa029c00122e101460008110809f00047cb404d80023f02025c00109b50126000889a808b000434e404380021bca01dc6b1210d00de92c851e8043140460a401f8532143a00bce6d045d004611f88b4800f10d4003400f85ee08ea006c1470e11002e3528184800f09c449940058e021e7a000c68b0d260014226800b0002)) (q (ReplayFast.packedGroup 6 0xf0c18881b3026a08340bb8f430e5a055209ac1750d7d046e0d48118805700ac0e2411985363502002c00516790426125928881f30fec07c40d789620802068c0d701a2375206bcdef01ae371a083c549089503f639d8316807347d401c40d9874a0eca04ec6eb013901062058040804b0fa4012408f83ba023a069c5b3027e3032062c093047d02962da807881371ac426f4099868e393c1a38e13069a3992043c2610b3a021c2a280d30385025e2aa813c80e305e412c85ba80b709fc0d8404d9b2e331c26a404184ba3a9413e82e30906030c1004037806e002a01cc0ab256e3c240404037800a00dc136862b000a2dcc01c80371b5e1ee439c804114c62ebc56c8b190d421d4418288b916c202bc5c280f701be2a7c1d48ba8806f36bc0028b73007200dc026862b0f722ebc350875100b628640b2804080b73d64531403d831a00f2026cbaf14c622e43f9862b009a016c50380ab00e20874040c2f7052e39ca038c165158202ac31583a700ce2a241ba8af880cf0bdc14b840b1ce63c2495b405b9166218c53188b90fe61ee42df8d01143205940558ad907a20bdc14b888f1ce608747848ff110ae4ada026ca6307b61a8431587b91172213c33988b31d9a218c3f988bb0fca14bc5ab920314c625c40bd8229002a04d401e8451089e2b6405c8305052241a40be83a702fe0cb4159834b02ba013201bc9b31b5e2dcc01c85bf25360014680877b117a00da01cc5e1029d00de53180370082059401c8203164500e67ac80388083041c052403987ae27ea01bc42f175d0026038836d05423f2c1ff84b5032235cc018400596e6394c0208005006e298c29785df0e06114c00480391b7e157a01cc3e30536177c25488510d6633a2002c00515b100de00280410012298c55d8039006e18c43168ed1168600e414d87430e062bbc1eb875111721fcc7f88a810622361c0bd819f094a031201cc5e1012d00de0028abb0082298c3818037109e22e402d8ed100722d0a02dc6a107ca2d0a01bc7031da22d0c35080370c6e21dc45c80398ea20f5c57740378a5e1c0c2b0832507c618ac2368e78800b01040048a630e0616fc002862f006e22cc01c8b2b1da22d0c59983d10ea100e601b88b3109a20d400480050c62298c113862f00720c1402082a90e0618ac254809b16e614bc2ef86bd0722057c2af84cd01b20c94251805b0efe3eb488d80990102490a02dced1131100de5b98a63001201040028b3b0952218c31882210c5e00e418282a90e0618ac30d87390a5e177c423923b0f9a05f40bf803700b615f42ba861f00ce157c428884f107222e435e809b01b2446c4c4926c80b700dc53180090082001459d8863247605fc0be83050e06186c39c852f0f9a211c2ef84a90c6208843178039055218ac02d80670abe1284428884f107222e435e809b01b2446c4c4878f102e1dcc30f84ed0c8611f202dca6300120c14002862f0c622cec43188470e06186c39c852f0f9a00dc2ef84a90c561c6c02d84cd107222ec07e405b8012128c5318005044e00e4381862b00b6057c42788b901fb026c5d7405b8b5a216440d85f70a2a016a01bced10081001653183050082002432a87030c56186c39c85bf000a19e4343803710c603f4595852f0f9a3b445a18b3307a23ab43a889ad0bd622e43f9832906e61c745a08aef1fe22a04815840b167e1c4c597920d0176125207ec037000a1a1c33c8a63060a010415480090e062dcc30d87390a5e114c2ef837d1f160e143c287cd04ee22042ba871b1076214c266815f01b203f4240400582e2298c18287030c361ce401b80050f9900de0208a6310f600dc7c58b728137178c1e88108806f2cac01b80979da22d0a01bc30507a22ab2002ca63060a010400487030b7e3b340028b2b1da22d0c1e886a116660ebc3a8809711720d2c3f983a6800b002430d873909521a8c3be8b7308a6177c7c583850f0a001444084a30aea20ec26680d909e200da04bca811da22d0c35089ad0caa40ac59f915d050a2c92026c275060a1dfc3bb87710fb209443c340418012298c381861b0e7201045b9852f009a250449e8a0315761a941148305079e0a440a2818118aa0acc15b82730232025c04d811b0f1e0cb41b187dd0fea1fc40be83451d9a1f3431b9069089e1dcc3c3835104a106061e78305045214bc32a87030fc61fcc05c832906e61c743958b4082330a441e7830504521a9429787030f061ddc3c787d90302046413782b70fc61f8443b87f301723b3419483b520d205fc1a582510c6e0844227876e84a31914128426f812e026a0c0c291079e0c1411486a50e060d8c26b817f01350516297865b0946127432c8b4104ee2cfc2f0866d1685025e1e7807f095a0a62026c04116e6298c50c8ad9079e0a7458c4041967604f458c8a190bbe114c35184a914c61c0c3158145045201041ea837d070a2204441817b012e20ec3fb84cd1fe201347e58aaa809b0f9c8288245055e2a7c222804c80b725c48db403587c64842004cb7300122cea00acf391eb100262978a630e06186c39c84a908a6177c351838b04de2d7c02d801510f6220424f886310a648ec1c8815f00fe04644b8803510be1efc004857525d6060201ac0d9006a20bc3c8851f013213c4276877d087e0a3c3ba415f8a5e177c229839102be157a14ec291060a) (ReplayFast.packedGroup 6 0x57405482250f5a05d209dc15107f2063491086f11bea4aa43b4814b021e1c94790815504f204ea0a5c15101a2457c0ca41459eee04b209fc52d1ab50436148813e806b1d9c00591cb143100ae0cf814b028a0f641e38767005628640868034833f052c1eb817d8ece298a0b7c2ff0ac500d617b803482973cd40a2c76705120f3456c40ef8c3603ba09fc3fb17563c62024c3090092044209cc3d3027103960c780e48233193c2d887bb090e04bc18d40c38cd6030a089c30324c5043608984dc8047008c105800a804705bc2dd8023232903460be814e81632bac59d87670295008e052816f024e06cc0d391890046159405882311796053407a8119249e031c8a640b182de008c8c481d703d208c494e82de80f32cec086814e804706d401182f902de01e2011d18903b21d7c8c4819f0366072c0ea81d925ae04fc1118077025e02c42028022816340e433792888047159481c80b709d6051406881a505ea1ef42748229004609147218e051c3637b42e080b0834b377c7448e7b23c637ca09fc16f02323b3c09f9168833f072c0ec91772329046608c85ba820b05cc11d4047820a011c4f883d90141011e1e68046833b36bc40441059b5e041206ccdaf01b1066e6d783b8833336bc3f741979b5e20020cacdaf0f1506466d78918830b36bc5c741819b5e302a0bfcdaf173d05f66d78c1c82ef36bc4ad41759b5e2e8a0b8cdaf163505ae6d78bb482cb36bc4fc41619b5e2e5a0afcdaf153905766d78a6082ab36bc5d341519b5e2e0a0a5cdaf1671043e6d78b5481e336bc57140ed9b5e287a06dcdaf14dd035e6d78a38815336bc50b40979b5e2e72045cdaf171501966d78adc80c736bc563405f80e614a2028c61d00c500460cb82a500220f1425e84bf063200c2025c38f01da04bc025833902a1012e1c783e900bd00367e2812f071e0e347da800d0b71011e6d78a1707962c5a019c8b902c5002627780090065011611880f080671ac401991f501560c3417b80810d1a011405b803900ce3c2404592a4808b36bc02340339b5e22640fd8daf008a2264277894b091a036c3d5860d0066012c7da83f110063a1c15380971cf5012e01980450d62012c028872700ba1b3a028c6b1016e066c395824d0d9a05b426f80d7021d012e35880b7033613bc4a5848d0da20934028816d03e6102c0054033809600cc5e580a480970bec47040339b5e02dc02288990d623ed42b7872d0e520fc401981270466006c90d8185212501166d78899008a07ec96c813c808b36bc44c81fb0a9e226427786b1016602dc4a5819b0152149c0db814b008a019402584b1088e08049298613160e02ec8c481a48297153c0548527036e1ac405b819b01660a7c0e180b50066052c2d9826101ea08c4145414b8152149c0b040a98d621b3c27086d5050e02a41308160820f078c9964009807a002206dc6b103fa12cc06d810703bd05166d78802827f08c4960412d9b5e07ea094c3c906ea3ecc7b3411f84521c0c35a411b8c36046a07dc0fb12ba047a08dc71701fb1c0c96740f1836e1caa077c52d0e0203f2076c3e91f6d039602483150626090a070c18f2315030e0db815a813f051c1ae409584521a94381880d10161f943f98c55056605a4196815d150d013630e86c10e4101060a3804101260132047c61d0d821ea2044c4c91bba39aa03ac18b01860252031c735094e3cc40b140559efa122a029c0ab00c501460bc87270b7500ce1238d070da100ae0288033005604b478380ec805700ac0aa403380560554019802b210607ea019c30b0066027c36b80550056100c029405580ea01543cc405386160e847c1405180a604bc028405580f208e42a84053813e00ac18580330dae1d0c19e879902f201e48b5804280a300ac18580511b160cf2028c1730b7900ae019809f09f632fc1f9830b07861b5c47290830e86234490f86d50d6200ac393804300a20cec3f68f830a56023c7888199011200bc33e854d00a603943af8509097100ae076872d061600cc04f84fb0786065402a86d704ce1d0c0278cbf243e19bc46880ef005603840a240ef8682086c16c8f8881db0c2c6af801a813f027c09480f4813f0c2c6af830b067a420c0fd839701e900ce841927f006501b627e8068806707ec019839702523bca019c03305fa00cc1858743013e06fc0e6806d008615141298743032a1ca407782310a4a130204fc23b02361d7c019809f20c2006a04fc13f02361d7c129875500660c2c12d80ed24220d040e7819d0f56006c0978ed91232027c50a826508da3062076c13f066e03b4118929d1ced03b607880ed031a06ea09fc11b0ebe00cc09f80f10035051665d8241042a0b7209fc033026b08c4398411b80f20c2c3a18525010e074402140878c1a05ac7bb4033861600cc19e834102f201741408663010e3f14393929d01cf083c16e4087861600cc19e81790e8616f402785ba806705cc019812f0b7900ce3aa817302360c2c3a1812f0296078494582a1120a360c0d681950b72014c0728055010e039c292852705ba4a6c48c82131bce37e404f803282370efc200830b031a04d408d80ed041606ea09ac173025e07e42dc411b867a0d0414082590885046611886d68083010413e8ea5053e0a8c18a85d481d3002c4e292b323962c6201ac035023203a408d92130536))) (q (q (ReplayFast.packedGroup 6 0x4bc3cb402d85122e645c2814f005601b40cb8f6300de1b7407f83f3001100a60c1806c804f1c940aa401f8512020a00acaaf00271d9c05040078016001c30085b9232a05b406392bc800f16dc00991810b6e004c00a91950552026c0c8806d233e11b40ba84531cd6396c0038e34802b004c2db800b013601dc0638015003e02dc0e78465233615940b39195005a00bc32780d5037a079406582e0803f02a40c8806d08da007c0ba84531bca396c1568e48803f090465d829f2559005600985b70016026c07d81a100ee0a240568827004e0a8c9568ec70816097c327801502a6465404e82830ca5004e2db800b0136068403b828900260bdc00f80ad02ae054c25d82ce803f026c0d0828905ee02b441380290976007c168896b09160b3c059807a803f031c8ca81ee802716dc005809b032203ec0d0919f05ee007c00980b7039e48cc232919b0aca016c01492bf013a024406581e5041e02640af4013802616dc8cf80630d9a1caa031c5b7013611b40c8806d034201dc8cf80890356088c177841f2561007e06381a100ee05b40ab81530462007a009c5b700ee002c16683dd0202055c2db800b05a225ac03b82cd07e6026c23680c7032201b407d82890202465408286cd038a024405983c702f6079403e801308a6018c0b540139bee380470b8e351d3e3a6c74e80cf0025018e036845300c6022c435809682030b444b582cd018e026c2dc9195096e05cc08380908137148c21684af0a460404850809a820312bc2918289059d03f60238a7b16062abc4fb8af3021a2c62037c80f1eda1dec45f8d130db614d4037815081f700140054061800a0182078c3270dba0cba076c54317c208bc0ae40eb82ba481c0af40038006049c13140e78de208bc2ed40b18126223a042c18f0c020ea41b8402587d20092036c2890161018617b83e30e86018481491c10536021403680e681b7063c1cd40d98a7a1d0433381190e51009614b86b305ee0b0411b8ea1004a05bc13080d904be4adc16e841303da079c26940d98cce096439740d783d60812065c1e5022902ee610827080cb0bdc9524063956e01942298062813b16942674091837a09ec91f40878ece0542036c6b300da0c32042cf350259020e041815c80bb14940bc805d08b64a74956408382fa28da03fc28d019501be3538f1680330c0c00c406b860a04a201ec3fb00790016946800480d3186c07e403d8ff61ff475988c71e3219fc70a401987f6056200ac17308b100260058145001210942108f77003200c43b38ad907ea2a7c11280151f3e00d401e83b102f900f682d81470f2e04bc088403181420fdc0a740199f960012006c5a5038100260c680090ece0fdc0504009828a3ddc2128421001203c406c822502d6005407683b101b61e5c0d7800c802b0c340078039050a14a2004cf77084e1084212818f028a06240c58ad907ea2a7c1128009002a07240e38cd720b60062004c2251732065c2f08009007204f422e87af00620eec00840198f5e004200ace2d1c52388c1c782f70b4900460be815c800b10140c692211eee005400886f1054a49a41508743000a04b404380bb09fe01ac39481230432111c07582da800b10140c692211eee0054002801125a61d0c6fa86f124d200f41528069042e04b40378019032e06640c8813b02860542037c181029d00667258e97003201bc1fc815e80df035c0b2822902e101ae115864f06ee0b8a00cc16b01da08a406d40159bea063420282a5054200643a1860b00d500166fa818d080a0a9415080190e8600143ac801500d701ac79086c905f22fe4096401580fe0014008926925a637d401e818d24421014152806906020e9446d80831f1e024400a8767146d005637d83c70ece4a640378ae513ea042c2f1801507fa2bc432a837302b608f2037c75901621b1438884190df6186c39a85e300de3c7445d88b910fa1fcc04289f70df608a41fe832d06f203ea048c76714f501fe0c68405054a17ac03f800500221d9c34b407f854200643a1806b1e42064c3658f44800b4b4c9348df5007a06349108405054a01a439a80110602006400285eb1e762e6404e8091029601fc514810114cd01fe9698005031a48842f58f3b00222e6420282a51bea00f4180926900d2006439a809d0122052c03f88b90fe605241e38169174902762f585710bda14d40a680c71512281c57c8a4902362d72002c005116601fe96992691bea00f40c69221080a0a940348011078e3cd461d87d6800b218c96992691bea00f40c69221080a0a940348011000a472c39a8b990a6a345c5778a03147e2cf408d8a80800b004493492d31bea00f40c69221080a0a940348301078e0a841d280051e6a2e64048814900fe27ac514809d154901fe1808b990122020c03f814b806a27ea03fcb990a9e1fe44318301078e0404533897d12f22cf437f85e318e21d4468985a9117622e436f85390a6e453c3f287f306ae0ca4124821f05b64b0c172807f010a0ad2080c10114c505261b984ff06fd04065cc809d06e60dd41bf815b15de19542f18014813b0c040cb83fc81232cb45848a5914222a5c5c685e30201001609e91cb173205240024011831a10140084069880a0a8429f81310d5a224c0d18069013a0244171413b8ae2057c3ac818d24420c0493483c71bea4b4c09d88c10ed2) (ReplayFast.packedGroup 6 0xa240228257003200240068001002e040c00d805503b203cc043403b8e62011201cc04500320be417d80a5007204ac12781348073011401782f905f6029406e402f800a01140e7866b005e0be417d80f5045a029409584cf013a0ccc397402fa3020112006c0050a7a07dc0c78fbd01c203648bb869b097e12f40f681d9005e003416e80391daa073a006c091247e04bc0064039897a1a3c29e874108ce15b4472812f019a0032017c2f7254a3b540e780812052119c0dc856c80571d9c000400980320114004802f005616d407a80390d0202fc8518922807301c4118872a805f16c4015c12304ce0bec3404009808a00640a18289000200140cd800901060064022802b0a7a07dc7de80e101b240d424684a50d3617ac0178ba9153e2e145ab837508ea39c473085a500be0c32017c0010ece0544087815f02aa1adc20b88c880570a240008005033600240418019008a005c3b3801302a2003c0af870f007a0d4c124896b256e00760aa80f9015100661448005008a0004205894b01ca006400e8767044a054400780a1006205540b08175030a14d439288c710aa02e41ef815c803b16c4020401985120114072800515b2005c057809e801f0a240a885eb032a1f240684001851204b4144800116162c64958800b000a2abc015802f00da0664254800f1606024c3038a7b044a2c4437d813713ee30841c3801d0279003e14492b1005e01b40008019001e2c2c58c85350bde345c433877b10aa232c3928581162500be144800b0056031c0078b19095e148c7a7803b0caa233c589402b851200040058005155e00640078b0b25621cd458c888f15e61b1425592ab118a21940158b030a6a33f4845874f0e961d1c342839c80570a240008b0b15e612ac958888f001e006458c92ab118a2194756813d118e1ff4059800b245a013c2d8853b0caa199c1808b1306aa22240a38a7a801f0a2407d8aaf001e27dc14892b10d522274074894b162600640008b0b044a2c4437d802b15e612ac09c87630dc60eac434888f0ba100ae14480fb113a03a401586b11296002c063809316c214147ae402b851203ec557800f13ee0a4495886a9008e227458c80e912962c4c0008b0b00da066402688bb085e0894588400f851200ac07d80e9001622741f98001050a003c0178529061900be14492b704aa003c1428f410072030c306822d03e100ae14480fb01d2002c44e83f300022c2c958817b0316062401582f7050a3e8c44781db20b628dc0cd838100da02f401c402b851205ec58c80fb113a2abc074894b16261b0430e871907f60fcc0008b0b256227dc02386a9052200ac01f819d20ce2c440178a37060a0254769403f851203ec55789f70522011c0bd889d01d2002c0008b0b256200fc1da8f6d100e22fc0588076807f0a240008b0b01f62abc44e8b1901d2252c589861d0d8205ec02392b113ee1aa4148802b00161b8c182879d146e12ac0658b6115e500ae036819909523dc43ce40018002002a00cc28916321c4438688e714f500061448001146e16fc58c892512524ac40c7800501d207fc557806d005629ec44e8019027a3ef40c380e101fa0364347923d0619006638886a70dfe179401f8019081e14cc298829505264822015c001146e00145578305031e07fc036819b01d24ac4072894b027a09ac58981630b462c0a000c2890e822c649588905155e002c0c780e903fe048403686a70002227407280b50056252c042813d13ee011c66d8b1315e60a4419880508003002c0c780e90242000420580488003002c0c78905155e1d0453d8307000204f429e80e7008500061448b190016063c0908b030e1e07fc0368905155e4ac437e813f078e011c7338001014e0c32000c18f0c020002022c289025900b60e78174805701640254029984208c40844027832a009a00bc289002e001456c401785122e640a780170bc22e1458c802b008a00d46a488b310c633f45ab88b90dfa153c0bf80f7153e016c0308ba924e200b41d58063005100b614480170a9e053c58c8045006a00ac5cc85e11a922e1407b8a9f02fe1bf445c805b00c222cc4318cfd16ae031c20583bb20b60504031802d1aee17ac05a80c508920352031c3bb0816416c0a08193018e1ac42918f5d1456137a030c6670f49016e144853514c600dc1828ba5248204c45d4404585122e640a785e10a9e2e1458c806115b203dc54f804b006e08945d2401785122e645c28535029e2c64015817f027a01140308ad900b62a7c38b830707ea005c0cb88b10512053c37f86fb14c6081c5d2401785120c1c5c287170a6a053c833928701562e945ab80170c361bec32788a11752221c45282f70caa4b0202dc289008a04f40a78b1900562e145cc804b14c61bfc05d8b1f1ec601b483380ab00cd01161448b99170a14d40a78b19005600d402d85eb163e2d840368197095200140638ad900c62ea430e806f153e102c03b88b310c6173c0bd81f50412082c0224077851210bc11282f480df0a24148802b106e495c40686fb05ea1ab405b81cf0cd6113410e86d880c70a240028ad9052214d40a78b19005625ac4a5825704922a7c1168717106e0fd41ac880f02661dec92f865280b70a240a78b19006a04f45cc8b850a6a00ac0028ad9005a419c5d2861b0df6495c54f840b005e298c00487c0805f)) (q (ReplayFast.packedGroup 5 0x40a7803102a2004c0af80172552043c00381230029005e00280a1001a000c09e8001118e23140778eb302ea20dc83180a8802b0a24009815102be055430e80151daa053c00280a1001a000c09e8045018e001c0328047015203e42f584b703a61cb200ac003027a14b400280a1001a011400081cf02ea1c0492b80a90d660bdc14b83e90581004e0068003008a003e2058110801b0a24001813d000a0114000819b001a003c0a780a1006205740a88705076e1c3c2968367021e1fec46280131296021401340138512053c022800102be03ac124896b02aa18743929257023a065403f80a8801f0a2400280010192003c006801180021d9c1448003027a01140008017153e2e140c780f703fe01e2007c2890e6a0034002819b000604f4022894b001e00ac00b8a63170a2ea40c7830503fe037c019806c801f0a2400280c9000100361448005000604f40228001001e252c04980db0022007c0648289000604f40008005008a003c4a5809301b600440a3840b03360c143b380af001a2d5c5cc80d3039e1ae411a817b01c50046144814f014200c40ae8155021e058418287050c3a1c3484c92aa801f00140cd800f0022057c0ae81870512000c09e87050e220014000803101421cdc02281610a5e030446292ab044a043c0ba86070c3601a45b0811d015201b40c88687070d0046015800f808a028c006c28900062e9401b8009830e2e62001c289000a011400c801120ce01d400a80090b6214ec1788d97024a000c08b812b089a0a7c07a800d00562b640578b61040a0234663400d83360004050815f02ba05d408f80210e0602a43fa806b00a60d1433c8ce48013001400a819b008a00448338019001200341f98001002e004c3b3816102be05740bb817502a2003c388861b0e0614d475c9071023900560228011003200240068005000204bc8fa82f1008e005c00980150ece09a400e815e802b0a242f58b610f550046144806d008a0064004800d07e6001400080150036045c095812f033600443e58023029e2a7c0cb840c80470114015816102be1c4401087f111824aac014810e804300041ba8045022603c4381821d0059004614480108037005417b80450032460402282f70d66037418690af124616d44578230802b011400c8009001a0014000804700360bc400b80150ece0544007816102be02a4387853523f603e4405815510aa160200dc039003201140028001025604bc2d2801b0cde42b411687ec8037001409785a50072011400c8001003616c401187ed00e61b5c02e85288037001409785a5005e011c0048019008a00ec127801b1b2e008422080d68037) (q (ReplayFast.packedGroup 2 0xc0af80470152053c050803101da1c4414891fb02c220347b688cd2556043c303848516c20554047806c80070a240028001019200ac1448003027a1bf40038045001a001446b802500022a7c01a83f5060e015c2f08008800f00340018045001e0a240038001000a032400880078512000c09e8005008a) (ReplayFast.packedGroup 0 0xb051201140008005001a0c7400388d7004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32438 : (runProg 6 (evenMask 217) (s32438,get4 s32438 0) p32438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32438 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z5135,(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1591,Z6054,Z1591,Z1591⟩,⟨Z2442,(R Z7148 u110 110),Z2442,Z2442⟩⟩,⟨⟨(R u1 Z181 1),Z3782,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u68 Z1010 68),Z5453,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,Z6238,Z1803,Z1803⟩,⟨(R u53 Z2731 53),Z7751,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5616 u96 96),Z1235,Z1235⟩,⟨Z2010,Z6428,Z2010,Z2010⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4704,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1407,(R (R Z5796 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2210,Z6606,Z2210,Z2210⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z5316,Z873,Z873⟩,⟨(R u64 Z1613 64),Z6092,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7424,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3835,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5494,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1837 4),Z6298,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),(R Z7849 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4436 u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1300,(R Z5646 u96 96),Z1300,Z1300⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6478 u110 110),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u64 Z3070 64)⟩,⟨⟨Z640,(R (R (R (R Z4984 u15 15) u48 48) u96 96) u112 112),Z640,Z640⟩,⟨(R Z1445 u96 96),(R (R Z5840 u48 48) u112 112),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2244,Z6646,Z2244,Z2244⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3689,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z913,Z5367,Z913,Z913⟩,⟨(R u65 Z1689 65),Z6146,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),Z7523,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u87 Z317 87),Z3880,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1124,Z5541,Z1124,Z1124⟩,⟨Z1919,Z6330,Z1919,Z1919⟩,(R u53 Z2817 53)⟩,⟨⟨Z531,Z4511,Z531,Z531⟩,⟨(R Z1339 u122 122),Z5706,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2119 121),(R Z6517 u110 110),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5036 u15 15) u48 48) u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1497,Z5956,Z1497,Z1497⟩,⟨Z2299,(R Z6694 u110 110),Z2299,Z2299⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z970,(R (R Z5401 u48 48) u112 112),Z970,Z970⟩,⟨Z1746,Z6196,Z1746,Z1746⟩,⟨(R Z2691 u56 56),Z7698,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z361 68),Z4127,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u87 Z1180 87) u119 119),Z5579,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨(R Z1972 u110 110),Z6378,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1373,(R (R Z5754 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2161,(R Z6553 u110 110),Z2161,Z2161⟩,(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,⟨⟨Z745,Z5080,Z745,Z745⟩,⟨Z1533,Z6008,Z1533,Z1533⟩,⟨Z2354,(R Z6852 u110 110),Z2354,Z2354⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z785 78),(R (R Z5150 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1595,Z6062,Z1595,Z1595⟩,⟨Z2446,(R Z7244 u110 110),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),Z5463,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u100 100),Z6250,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2736 53),(R Z7763 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4328,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5624 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2024 u119 119),Z6438,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z626 78),Z4731,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1419,Z5804,Z1419,Z1419⟩,⟨Z2219,(R Z6614 u110 110),Z2219,Z2219⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5326,Z882,Z882⟩,⟨Z1617,Z6110,Z1617,Z1617⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7440 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3841,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1076,Z5507,Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6306,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1310,(R (R Z5665 u48 48) u112 112),Z1310,Z1310⟩,⟨(R (R Z2078 u100 100) u112 112),Z6486,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1452,(R (R Z5846 u48 48) u112 112),Z1452,Z1452⟩,⟨(R Z2265 u48 48),Z6662,(R Z2265 u48 48),(R Z2265 u48 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3694,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,Z5372,Z917,Z917⟩,⟨(R u65 Z1700 65),(R Z6154 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7542 u110 110),Z2634,Z2634⟩⟩,⟨⟨Z329,Z3884,Z329,Z329⟩,⟨Z1128,Z5551,Z1128,Z1128⟩,⟨Z1939,Z6338,Z1939,Z1939⟩,(R u120 Z2898 120)⟩,⟨⟨Z540,Z4536,Z540,Z540⟩,⟨Z1347,Z5719,Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z6524,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3171 64)⟩,⟨⟨Z733,(R (R (R Z5041 u15 15) u48 48) u112 112),Z733,Z733⟩,⟨Z1501,Z5970,Z1501,Z1501⟩,⟨Z2316,Z6725,Z2316,Z2316⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z980 4),Z5410,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u100 100),Z6208,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2701,Z7706,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z371 68),(R Z4140 u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u23 23),(R Z5590 u96 96),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z1976 u110 110),(R Z6388 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4656 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1389 u123 123),Z5766,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6564,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u64 Z3271 64)⟩,⟨⟨Z749,Z5087,Z749,Z749⟩,⟨(R u78 Z1543 78),Z6018,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6940,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z833,Z5164,Z833,Z833⟩,⟨(R u87 Z1599 87),Z6074,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2450 u112 112),Z7254,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R (R Z5474 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R Z7783 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4352,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2029 u119 119),Z6458,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z631 78),(R Z4951 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1429,Z5816,Z1429,Z1429⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,(R (R Z5333 u48 48) u112 112),Z895,Z895⟩,⟨(R u64 Z1621 64),Z6122,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2576,(R Z7457 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3868,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1093,(R Z5516 u96 96),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z6314,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z490,(R Z4464 u96 96),Z490,Z490⟩,⟨Z1315,(R (R Z5680 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u57 Z2091 57),Z6500,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u78 Z686 78),(R Z5007 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,Z5854,Z1470,Z1470⟩,⟨Z2271,(R Z6674 u110 110),Z2271,Z2271⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z942 u23 23),Z5380,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1726,Z6170,Z1726,Z1726⟩,⟨(R (R Z2661 u119 119) u123 123),Z7602,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3951,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1160 87),Z5564,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1948,Z6354,Z1948,Z1948⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z546,(R (R Z4564 u48 48) u112 112),Z546,Z546⟩,⟨Z1359,Z5730,Z1359,Z1359⟩,⟨Z2141,Z6538,Z2141,Z2141⟩,Z3183⟩,⟨⟨Z737,(R Z5046 u15 15),Z737,Z737⟩,⟨Z1507,Z5982,Z1507,Z1507⟩,⟨Z2321,Z6796,Z2321,Z2321⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3749,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),Z5422,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1770,Z6216,Z1770,Z1770⟩,⟨(R Z2716 u100 100),Z7734,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1208 u56 56),(R Z5599 u96 96),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1985,Z6406,Z1985,Z1985⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z4671 u48 48) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1393 u123 123),(R (R Z5772 u48 48) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,Z3319⟩,⟨⟨Z753,(R (R Z5108 u48 48) u112 112),Z753,Z753⟩,⟨(R Z1548 u96 96),Z6034,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2415,(R Z6997 u110 110),Z2415,Z2415⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3621,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5177 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1609,Z6084,Z1609,Z1609⟩,⟨Z2507,(R Z7303 u110 110),Z2507,Z2507⟩⟩,⟨⟨(R Z249 u14 14),Z3808,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1056 117),(R (R Z5488 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z6282,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7794,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z450,Z4416,Z450,Z450⟩,⟨(R u121 Z1280 121),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),Z6466,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3052⟩,⟨⟨(R u78 Z635 78),(R Z4978 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R (R Z5822 u48 48) u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2239 u123 123),(R Z6638 u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,(R Z5350 u96 96),Z903,Z903⟩,⟨(R u64 Z1625 64),Z6134,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2602,(R Z7475 u110 110),Z2602,Z2602⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3876,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1113,Z5530,Z1113,Z1113⟩,⟨(R u117 Z1911 117),Z6322,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2786 117)⟩,⟨⟨Z517,Z4476,Z517,Z517⟩,⟨Z1331,(R (R Z5691 u48 48) u112 112),Z1331,Z1331⟩,⟨(R u57 Z2102 57),Z6510,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1474,Z5872,Z1474,Z1474⟩,⟨(R (R Z2290 u100 100) u112 112),Z6682,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z954 87),Z5389,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨Z2669,Z7657,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1172 87),(R (R Z5571 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u4 Z555 4),Z4600,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,Z5738,Z1367,Z1367⟩,⟨Z2151,Z6548,Z2151,Z2151⟩,Z3211⟩,⟨⟨Z741,(R Z5075 u96 96),Z741,Z741⟩,⟨Z1515,Z5998,Z1515,Z1515⟩,⟨(R Z2345 u110 110),Z6831,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3763,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u68 Z1002 68),(R Z5434 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,Z6224,Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R Z7744 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4272,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R Z5607 u96 96),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z2004,Z6418,Z2004,Z2004⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z592 68),Z4689,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1397,Z5787,Z1397,Z1397⟩,⟨Z2198,Z6590,Z2198,Z2198⟩,Z3331⟩,⟨⟨Z757,(R Z5125 u96 96),Z757,Z757⟩,⟨Z1560,Z6044,Z1560,Z1560⟩,⟨Z2438,(R Z7031 u110 110),Z2438,Z2438⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z5137,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1592,Z6056,Z1592,Z1592⟩,⟨Z2443,(R Z7198 u110 110),Z2443,Z2443⟩⟩,⟨⟨(R u1 Z186 1),Z3783,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),Z5455,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z6242,Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z7756,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2012,Z6430,Z2012,Z2012⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4706,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1410,(R (R Z5800 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2212,Z6608,Z2212,Z2212⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z5317,Z875,Z875⟩,⟨Z1614,Z6094,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7430 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3837,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5496,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1838 4),Z6300,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z466 u14 14),(R Z4440 u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1302,(R Z5652 u96 96),Z1302,Z1302⟩,⟨(R u120 Z2059 120),(R Z6480 u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 Z3071 64)⟩,⟨⟨Z641,(R (R Z4989 u15 15) u96 96),Z641,Z641⟩,⟨(R Z1446 u96 96),(R (R Z5841 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2245,Z6654,Z2245,Z2245⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,Z5368,Z914,Z914⟩,⟨(R u65 Z1692 65),Z6148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2621,(R Z7527 u110 110),Z2621,Z2621⟩⟩,⟨⟨(R u87 Z321 87),Z3881,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1125,(R (R Z5544 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1924,Z6332,Z1924,Z1924⟩,(R u53 Z2818 53)⟩,⟨⟨Z532,Z4518,Z532,Z532⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R Z6518 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5037 u15 15) u48 48) u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1498,Z5958,Z1498,Z1498⟩,⟨Z2302,Z6702,Z2302,Z2302⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z973 4),(R (R Z5402 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1755,Z6198,Z1755,Z1755⟩,⟨(R Z2692 u56 56),Z7700,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z365 68),Z4128,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5586,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z564 4),Z4646,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1375,Z5755,Z1375,Z1375⟩,⟨Z2171,(R Z6554 u110 110),Z2171,Z2171⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z746,(R (R Z5081 u48 48) u112 112),Z746,Z746⟩,⟨(R u78 Z1534 78),Z6010,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2356,Z6853,Z2356,Z2356⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z786 78),(R (R Z5158 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u87 Z1596 87),Z6064,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2447,Z7250,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1018,Z5465,Z1018,Z1018⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2738 117),(R Z7772 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4344 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2026 u119 119),Z6442,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z627 78),Z4732,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1420,Z5805,Z1420,Z1420⟩,⟨Z2220,(R Z6616 u110 110),Z2220,Z2220⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R Z5327 u96 96),Z885,Z885⟩,⟨Z1618,Z6112,Z1618,Z1618⟩,⟨Z2560,Z7441,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z274 78),Z3854,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1087,Z5508,Z1087,Z1087⟩,⟨(R u53 Z1885 53),Z6308,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1311,Z5671,Z1311,Z1311⟩,⟨Z2083,Z6494,Z2083,Z2083⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z681 78),(R Z4996 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1459,(R (R Z5850 u48 48) u112 112),Z1459,Z1459⟩,⟨Z2266,Z6664,Z2266,Z2266⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z938 u23 23),Z5374,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1706,(R Z6156 u110 110),Z1706,Z1706⟩,⟨Z2635,(R Z7561 u110 110),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨(R u87 Z1156 87),(R (R Z5552 u48 48) u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1942,Z6340,Z1942,Z1942⟩,(R u120 Z2901 120)⟩,⟨⟨Z541,Z4548,Z541,Z541⟩,⟨Z1348,Z5722,Z1348,Z1348⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3172 64)⟩,⟨⟨Z734,(R Z5042 u15 15),Z734,Z734⟩,⟨Z1502,Z5972,Z1502,Z1502⟩,⟨Z2318,Z6785,Z2318,Z2318⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z982 4),Z5411,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1763,Z6210,Z1763,Z1763⟩,⟨(R u120 Z2703 120),(R Z7708 u110 110),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4164 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z1977,Z6390,Z1977,Z1977⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4666 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1390 u123 123),(R (R Z5768 u48 48) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2186 u122 122),Z6570,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u64 Z3277 64)⟩,⟨⟨Z750,(R (R Z5095 u48 48) u112 112),Z750,Z750⟩,⟨Z1544,Z6020,Z1544,Z1544⟩,⟨Z2401,(R Z6942 u110 110),Z2401,Z2401⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z5165 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1602 u96 96),Z6078,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2451 u112 112),(R Z7261 u110 110),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1041 53),Z5476,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7784,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6460,Z2030,Z2030⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R (R Z5817 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2233,Z6632,Z2233,Z2233⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z897,Z5339,Z897,Z897⟩,⟨(R u64 Z1622 64),Z6124,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2581,Z7462,Z2581,Z2581⟩⟩,⟨⟨(R Z303 u15 15),Z3873,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1098,(R Z5519 u96 96),Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z6316,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z493,(R Z4466 u96 96),Z493,Z493⟩,⟨Z1325,Z5686,Z1325,Z1325⟩,⟨(R u57 Z2093 57),Z6502,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3105⟩,⟨⟨(R u78 Z689 78),(R Z5011 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1471,Z5855,Z1471,Z1471⟩,⟨Z2278,(R Z6676 u110 110),Z2278,Z2278⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z944 87),(R (R Z5383 u48 48) u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1729,Z6174,Z1729,Z1729⟩,⟨(R (R Z2665 u119 119) u123 123),Z7633,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3954,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1161 87),(R (R Z5566 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1949,Z6358,Z1949,Z1949⟩,(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨(R u4 Z548 4),Z4568,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,(R (R Z5733 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2143,Z6542,Z2143,Z2143⟩,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z738,(R Z5055 u15 15),Z738,Z738⟩,⟨Z1509,Z5986,Z1509,Z1509⟩,⟨Z2334,Z6803,Z2334,Z2334⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3750,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R Z5424 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1773,(R Z6218 u110 110),Z1773,Z1773⟩,⟨(R u53 Z2722 53),Z7736,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4256,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u87 Z1209 87),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1986,Z6410,Z1986,Z1986⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u68 Z587 68),(R (R Z4672 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,(R (R Z5773 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2194,Z6581,Z2194,Z2194⟩,Z3321⟩,⟨⟨Z754,Z5114,Z754,Z754⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨Z2418,Z6998,Z2418,Z2418⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3629,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5185,Z859,Z859⟩,⟨(R u64 Z1610 64),(R Z6086 u110 110),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7310,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1058 117),(R (R Z5489 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7799 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z456,Z4418,Z456,Z456⟩,⟨Z1282,(R Z5641 u96 96),Z1282,Z1282⟩,⟨(R Z2053 u56 56),Z6470,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3060⟩,⟨⟨Z637,(R (R Z4979 u15 15) u96 96),Z637,Z637⟩,⟨(R Z1442 u96 96),Z5823,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2240 u123 123),(R Z6640 u110 110),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z905,(R Z5351 u96 96),Z905,Z905⟩,⟨(R u64 Z1626 64),Z6136,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2607 u122 122),(R Z7479 u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨Z1114,Z5531,Z1114,Z1114⟩,⟨(R u117 Z1913 117),Z6324,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2787 117)⟩,⟨⟨(R Z518 u15 15),(R (R Z4488 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1336 u122 122),(R (R Z5692 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2112 121),Z6512,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z699 78),(R Z5023 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1478,Z5923,Z1478,Z1478⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6689 u110 110),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z956 87),(R (R Z5390 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1738,Z6186,Z1738,Z1738⟩,⟨Z2680,(R Z7663 u110 110),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),(R Z4104 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5572,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z1966,Z6368,Z1966,Z1966⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z557 4),Z4616,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1369,Z5740,Z1369,Z1369⟩,⟨Z2153,Z6549,Z2153,Z2153⟩,(R u64 Z3221 64)⟩,⟨⟨Z742,Z5076,Z742,Z742⟩,⟨Z1518,Z6002,Z1518,Z1518⟩,⟨(R Z2346 u110 110),Z6833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3500⟩⟩,⟨⟨⟨Z175,Z3775,Z175,Z175⟩,⟨(R u68 Z1004 68),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z7745,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4276,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R Z5609 u96 96),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z2005,Z6422,Z2005,Z2005⟩,(R u57 Z2951 57)⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨Z1398,(R (R Z5789 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2199,Z6592,Z2199,Z2199⟩,Z3337⟩,⟨⟨Z758,(R Z5126 u96 96),Z758,Z758⟩,⟨Z1566,Z6046,Z1566,Z1566⟩,⟨Z2439,(R Z7078 u110 110),Z2439,Z2439⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3586,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z783 u15 15) u48 48),Z5146,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R u87 Z1593 87),Z6058,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2444,Z7205,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z192 1),Z3784,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1013 68),Z5461,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z6246,Z1808,Z1808⟩,⟨(R u53 Z2734 53),(R Z7759 u110 110),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4320 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5622 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2014,(R Z6434 u110 110),Z2014,Z2014⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4708,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1415,(R (R Z5801 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2216,Z6610,Z2216,Z2216⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R (R Z5320 u48 48) u112 112),Z877,Z877⟩,⟨(R u64 Z1615 64),Z6102,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7431,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z264,Z3839,Z264,Z264⟩,⟨(R u117 Z1067 117),Z5498,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,(R u53 Z2760 53)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4441 u48 48) u96 96) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1305,Z5662,Z1305,Z1305⟩,⟨(R u120 Z2066 120),Z6482,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3072⟩,⟨⟨Z651,(R (R Z4990 u15 15) u96 96),Z651,Z651⟩,⟨Z1447,(R (R Z5842 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2263 u48 48),Z6656,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z915,Z5370,Z915,Z915⟩,⟨(R u65 Z1694 65),Z6150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2622,Z7528,Z2622,Z2622⟩⟩,⟨⟨Z322,Z3882,Z322,Z322⟩,⟨Z1126,Z5545,Z1126,Z1126⟩,⟨Z1935,(R Z6334 u110 110),Z1935,Z1935⟩,(R u53 Z2820 53)⟩,⟨⟨Z535,Z4520,Z535,Z535⟩,⟨Z1344,(R (R Z5710 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u121 Z2123 121),(R Z6520 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3158⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5039 u15 15) u48 48) u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1499,Z5962,Z1499,Z1499⟩,⟨Z2304,Z6716,Z2304,Z2304⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z976 4),Z5403,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u100 100),Z6202,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2693 120),(R Z7701 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4134,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R Z5587 u96 96),Z1182,Z1182⟩,⟨(R Z1974 u110 110),Z6384,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4650 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1379,(R (R Z5761 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2177,Z6558,Z2177,Z2177⟩,(R u64 Z3265 64)⟩,⟨⟨Z747,Z5082,Z747,Z747⟩,⟨Z1535,(R Z6014 u110 110),Z1535,Z1535⟩,⟨Z2365,(R Z6859 u110 110),Z2365,Z2365⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z5162,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u87 Z1597 87),Z6068,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2448 u112 112),Z7252,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1023,(R (R Z5466 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z1816 u100 100),Z6254,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u117 Z2739 117),Z7773,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5630 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2027 u119 119),Z6450,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1423,Z5806,Z1423,Z1423⟩,⟨Z2222,Z6618,Z2222,Z2222⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z888,Z5329,Z888,Z888⟩,⟨(R u64 Z1619 64),Z6114,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2572,(R Z7449 u110 110),Z2572,Z2572⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1088,(R Z5510 u96 96),Z1088,Z1088⟩,⟨(R u53 Z1891 53),Z6310,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z482,(R Z4448 u96 96),Z482,Z482⟩,⟨Z1313,(R (R Z5673 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z6496,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u78 Z683 78),(R Z5001 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,(R (R Z5851 u48 48) u112 112),Z1464,Z1464⟩,⟨(R Z2267 u48 48),Z6666,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3707,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z940 u23 23),(R (R Z5375 u48 48) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1712,Z6158,Z1712,Z1712⟩,⟨Z2639,(R Z7584 u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1157 87),Z5557,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1945,Z6342,Z1945,Z1945⟩,(R u120 Z2904 120)⟩,⟨⟨Z543,Z4552,Z543,Z543⟩,⟨Z1349,Z5723,Z1349,Z1349⟩,⟨Z2131,Z6534,Z2131,Z2131⟩,(R u64 Z3173 64)⟩,⟨⟨Z735,(R Z5044 u15 15),Z735,Z735⟩,⟨Z1504,Z5974,Z1504,Z1504⟩,⟨Z2319,Z6787,Z2319,Z2319⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),Z5416,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u100 100),Z6212,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2707,(R Z7719 u110 110),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z373 68),Z4184,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5596 u96 96),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z1982,Z6394,Z1982,Z1982⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4668 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1391 u123 123),(R (R Z5769 u48 48) u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6572,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨Z751,(R Z5102 u96 96),Z751,Z751⟩,⟨(R u78 Z1545 78),Z6022,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2412,Z6949,Z2412,Z2412⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5172 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1607,Z6080,Z1607,Z1607⟩,⟨(R Z2452 u112 112),Z7262,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z225,Z3803,Z225,Z225⟩,⟨(R u53 Z1043 53),Z5478,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),Z6276,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7788,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,(R Z4372 u96 96),Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2034,Z6462,Z2034,Z2034⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z633 78),(R Z4960 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1435,(R (R Z5818 u48 48) u112 112),Z1435,Z1435⟩,⟨(R Z2236 u123 123),Z6634,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R Z5341 u96 96),Z899,Z899⟩,⟨Z1623,Z6126,Z1623,Z1623⟩,⟨Z2582,(R Z7464 u110 110),Z2582,Z2582⟩⟩,⟨⟨(R Z304 u23 23),Z3874,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1100,(R Z5520 u96 96),Z1100,Z1100⟩,⟨(R u117 Z1907 117),Z6318,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z514 u15 15),(R Z4468 u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1326,(R (R Z5687 u48 48) u112 112),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z690 78),(R Z5013 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1472,Z5862,Z1472,Z1472⟩,⟨Z2284,Z6678,Z2284,Z2284⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z948 87),Z5387,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1734,Z6176,Z1734,Z1734⟩,⟨Z2666,(R Z7648 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),(R Z4052 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1163 87),(R (R Z5567 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1954,Z6362,Z1954,Z1954⟩,(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨(R u4 Z551 4),Z4586,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,(R (R Z5736 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2147,Z6544,Z2147,Z2147⟩,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z739,Z5073,Z739,Z739⟩,⟨Z1511,Z5990,Z1511,Z1511⟩,⟨(R Z2342 u110 110),Z6819,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),Z5429,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1782,(R Z6220 u110 110),Z1782,Z1782⟩,⟨(R u53 Z2723 53),(R Z7737 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z384,Z4260,Z384,Z384⟩,⟨(R u87 Z1211 87),(R Z5605 u96 96),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1995,Z6412,Z1995,Z1995⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z589 68),Z4674,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1395,Z5776,Z1395,Z1395⟩,⟨Z2195,Z6584,Z2195,Z2195⟩,Z3323⟩,⟨⟨Z755,(R Z5116 u96 96),Z755,Z755⟩,⟨Z1554,Z6038,Z1554,Z1554⟩,⟨(R (R Z2423 u15 15) u48 48),Z7006,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5191,Z864,Z864⟩,⟨Z1611,(R Z6088 u110 110),Z1611,Z1611⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7367,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z253 u14 14),Z3830,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1059 117),(R (R Z5492 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7812 u110 110),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z461 u14 14),Z4420,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5642 u96 96),Z1288,Z1288⟩,⟨(R (R Z2054 u48 48) u56 56),Z6474,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3061⟩,⟨⟨Z638,(R (R Z4981 u15 15) u96 96),Z638,Z638⟩,⟨(R Z1443 u96 96),Z5826,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2241 u123 123),Z6642,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z908,(R (R Z5356 u48 48) u112 112),Z908,Z908⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R Z7483 u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u87 Z310 87),Z3878,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1116,(R (R Z5535 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z6326,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2788 117)⟩,⟨⟨Z525,Z4509,Z525,Z525⟩,⟨(R Z1337 u122 122),Z5697,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2115 121),Z6513,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5029 u15 15) u48 48) u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1495,(R Z5939 u110 110),Z1495,Z1495⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6690 u110 110),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z961 87),(R (R Z5397 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1743,Z6190,Z1743,Z1743⟩,⟨Z2681,(R Z7693 u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z352 4),(R Z4118 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u87 Z1178 87) u119 119),Z5575,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1969,Z6370,Z1969,Z1969⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1370,Z5742,Z1370,Z1370⟩,⟨Z2154,Z6550,Z2154,Z2154⟩,Z3237⟩,⟨⟨Z743,Z5077,Z743,Z743⟩,⟨Z1531,Z6004,Z1531,Z1531⟩,⟨Z2347,(R Z6835 u110 110),Z2347,Z2347⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3778,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R Z5441 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1790,Z6234,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z7749,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4288 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1221 120),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2007,Z6424,Z2007,Z2007⟩,(R u57 Z2952 57)⟩,⟨⟨Z618,Z4691,Z618,Z618⟩,⟨Z1400,Z5791,Z1400,Z1400⟩,⟨Z2206,Z6594,Z2206,Z2206⟩,Z3341⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z5128,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R (R Z1574 u15 15) u23 23),Z6050,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2440,(R Z7124 u110 110),Z2440,Z2440⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z5147,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u87 Z1594 87),Z6060,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2445,(R Z7223 u110 110),Z2445,Z2445⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),Z5462,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u100 100),Z6248,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u53 Z2735 53),Z7760,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4324,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5623 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2021,(R Z6436 u110 110),Z2021,Z2021⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4730,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1418,Z5802,Z1418,Z1418⟩,⟨Z2217,Z6612,Z2217,Z2217⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,Z5325,Z879,Z879⟩,⟨(R u64 Z1616 64),Z6106,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7434,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3840,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 Z1069 117),Z5500,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6304,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1309,Z5663,Z1309,Z1309⟩,⟨(R u120 Z2072 120),Z6484,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3098⟩,⟨⟨(R u78 Z679 78),(R Z4991 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1450,(R (R Z5845 u48 48) u112 112),Z1450,Z1450⟩,⟨(R Z2264 u48 48),(R Z6658 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,Z5371,Z916,Z916⟩,⟨(R u65 Z1698 65),Z6152,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7536,Z2623,Z2623⟩⟩,⟨⟨(R u87 Z327 87),Z3883,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1127,Z5549,Z1127,Z1127⟩,⟨Z1937,(R Z6336 u110 110),Z1937,Z1937⟩,(R u120 Z2897 120)⟩,⟨⟨Z538,(R (R Z4528 u48 48) u112 112),Z538,Z538⟩,⟨Z1346,(R (R Z5718 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z6522,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3170 64)⟩,⟨⟨Z732,(R (R (R Z5040 u15 15) u48 48) u112 112),Z732,Z732⟩,⟨Z1500,Z5966,Z1500,Z1500⟩,⟨Z2306,Z6721,Z2306,Z2306⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z978 4),Z5407,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1761 u100 100),Z6206,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2697 120),Z7702,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4136,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1196,(R Z5588 u96 96),Z1196,Z1196⟩,⟨(R Z1975 u110 110),(R Z6386 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z4652 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5762,Z1384,Z1384⟩,⟨(R (R Z2183 u110 110) u122 122),Z6562,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u64 Z3268 64)⟩,⟨⟨Z748,Z5083,Z748,Z748⟩,⟨(R u78 Z1536 78),(R Z6016 u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6878 u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5163,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1598,Z6070,Z1598,Z1598⟩,⟨(R Z2449 u112 112),(R Z7253 u110 110),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1030 53),Z5473,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z7779,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5631 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2028 u119 119),Z6454,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1424,Z5809,Z1424,Z1424⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z5330,Z892,Z892⟩,⟨Z1620,Z6118,Z1620,Z1620⟩,⟨Z2573,Z7450,Z2573,Z2573⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1090,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1900 117),Z6312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u78 Z485 78),(R Z4452 u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1314,Z5679,Z1314,Z1314⟩,⟨(R u57 Z2089 57),Z6498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,(R (R Z5852 u48 48) u112 112),Z1469,Z1469⟩,⟨(R Z2268 u48 48),(R Z6673 u110 110),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,Z5376,Z941,Z941⟩,⟨Z1720,Z6162,Z1720,Z1720⟩,⟨(R (R Z2660 u119 119) u123 123),(R Z7601 u110 110),(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3891,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1158 87),(R (R Z5559 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1947,Z6350,Z1947,Z1947⟩,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨Z544,(R (R Z4563 u48 48) u112 112),Z544,Z544⟩,⟨Z1358,(R (R Z5725 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,(R u64 Z3174 64)⟩,⟨⟨Z736,(R Z5045 u15 15),Z736,Z736⟩,⟨Z1505,Z5978,Z1505,Z1505⟩,⟨Z2320,(R Z6789 u110 110),Z2320,Z2320⟩,Z3481⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3747,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),Z5417,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨(R u120 Z2710 120),(R Z7723 u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5597 u96 96),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z4670 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1392 u123 123),(R (R Z5771 u48 48) u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6578,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3317⟩,⟨⟨Z752,Z5105,Z752,Z752⟩,⟨(R u78 Z1546 78),Z6030,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2413,Z6972,Z2413,Z2413⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5176 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1608,Z6082,Z1608,Z1608⟩,⟨Z2453,(R Z7268 u110 110),Z2453,Z2453⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5480,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1828 4),(R Z6278 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),(R Z7791 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z440,(R (R Z4396 u48 48) u112 112),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6464,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1436,(R (R Z5821 u48 48) u112 112),Z1436,Z1436⟩,⟨(R Z2238 u123 123),Z6636,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3674,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,(R (R (R Z5345 u48 48) u96 96) u112 112),Z901,Z901⟩,⟨(R u64 Z1624 64),Z6130,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2585,(R Z7470 u110 110),Z2585,Z2585⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3875,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1101,(R (R Z5525 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1909 117),Z6320,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z515 u15 15),Z4472,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1328,(R (R Z5688 u48 48) u112 112),Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6508,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z5868,Z1473,Z1473⟩,⟨(R (R Z2289 u100 100) u112 112),Z6680,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3721,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z950 87),Z5388,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨Z2668,Z7649,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1169 87),(R (R Z5570 u48 48) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1957,Z6364,Z1957,Z1957⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4596 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1365,(R (R Z5737 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2149,Z6546,Z2149,Z2149⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z740,Z5074,Z740,Z740⟩,⟨Z1513,Z5994,Z1513,Z1513⟩,⟨(R Z2344 u110 110),Z6826,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3757,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z5432 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1787,Z6222,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7738,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,(R Z4264 u96 96),Z387,Z387⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5606 u96 96),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2003,Z6414,Z2003,Z2003⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z590 68),Z4676,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1396,Z5777,Z1396,Z1396⟩,⟨Z2196,(R Z6588 u110 110),Z2196,Z2196⟩,Z3327⟩,⟨⟨Z756,(R (R (R Z5120 u48 48) u96 96) u112 112),Z756,Z756⟩,⟨Z1557,Z6042,Z1557,Z1557⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7012 u110 110),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z5192,Z869,Z869⟩,⟨Z1612,Z6090,Z1612,Z1612⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7423,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5493 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1836 4),Z6296,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,(R Z7813 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z462 u14 14),(R Z4428 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1299,(R Z5645 u96 96),Z1299,Z1299⟩,⟨(R (R Z2055 u48 48) u56 56),Z6476,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u64 Z3069 64)⟩,⟨⟨Z639,(R (R Z4983 u15 15) u96 96),Z639,Z639⟩,⟨Z1444,Z5837,Z1444,Z1444⟩,⟨Z2242,Z6644,Z2242,Z2242⟩,Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z911,Z5362,Z911,Z911⟩,⟨Z1680,Z6142,Z1680,Z1680⟩,⟨Z2609,Z7509,Z2609,Z2609⟩⟩,⟨⟨(R u87 Z315 87),Z3879,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1119,Z5540,Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6328,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2789 117)⟩,⟨⟨Z526,Z4510,Z526,Z526⟩,⟨(R Z1338 u122 122),Z5701,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),Z6514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5034 u15 15),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1496,Z5954,Z1496,Z1496⟩,⟨Z2295,(R Z6692 u110 110),Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z967,(R (R Z5398 u48 48) u112 112),Z967,Z967⟩,⟨Z1744,Z6194,Z1744,Z1744⟩,⟨Z2690,Z7694,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z353 4),Z4126,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u87 Z1179 87) u119 119),Z5576,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨(R Z1971 u110 110),Z6374,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4624 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1372,Z5752,Z1372,Z1372⟩,⟨Z2157,Z6552,Z2157,Z2157⟩,(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,⟨⟨Z744,Z5078,Z744,Z744⟩,⟨(R u78 Z1532 78),Z6006,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2353,Z6845,Z2353,Z2353⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3780,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R (R Z5447 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z6236,Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z7750 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4308,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),(R Z5615 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2008,Z6426,Z2008,Z2008⟩,(R u57 Z2953 57)⟩,⟨⟨Z619,Z4692,Z619,Z619⟩,⟨Z1401,Z5794,Z1401,Z1401⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,Z3351⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5131 u48 48) u112 112),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u87 Z1590 87),Z6052,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2441,Z7142,Z2441,Z2441⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32438 ok32438)
