import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s38715 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 7305757426680649449520) (lf 90117)) (node (lf 123156108132496) (lf 837768495663366196) (lf 123156108132496) (lf 123156108132496)) (node (lf 8523341871) (lf 8265069182209072152622) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218709) (lf 6493893502061884063756) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 1384581) (lf 3457327) (lf 1153042465382170712) (lf 1384581)) (node (lf 15637749925) (lf 1144040758250029158) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 9298194954321929224270) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 6936768483318561112078) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11879456911) (lf 3490145) (lf 11879456911) (lf 11879456911)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262753983447054) (lf 1022438071625023508) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7315497005) (lf 7969714098252183502870) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780631) (lf 13691297868) (lf 10805780631) (lf 10805780631)) (node (lf 30239992635415) (lf 7527109338470707314718) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 1022435873809694758) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852433461) (lf 7231970441589584003104) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1138823) (lf 3293453) (lf 8560262124484747264048) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 123154228576310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 8412670159695316156468) (lf 139650796044462) (lf 139650796044462)) (node (lf 2089119) (lf 6936804511016068513804) (lf 2089119) (lf 2089119))) (node (node (lf 13624254603) (lf 3391803) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 139648580960286) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 9371981940512506298464) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 8560145012202737745934) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 116562057658446) (lf 3288703017) (lf 3288703017)) (node (lf 1695945) (lf 140747555495958) (lf 1695945) (lf 1695945)) (node (lf 8523735087) (lf 8117423158830949711894) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579275) (lf 15436128358) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 8412670147600688250910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577650887) (lf 846777891659677752) (lf 16577650887) (lf 16577650887)) (node (lf 17249001657) (lf 1153030366995988512) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1155205) (lf 3277079) (lf 8117423179721670639676) (lf 1155205)) (node (lf 30239724216359) (lf 1144026464464650316) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441185969646010400) (lf 1035945568885194806) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 17248821465) (lf 6493929531958414721038) (lf 17248821465) (lf 17248821465))) (node (node (lf 112711552868493) (lf 3293509) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 102266258800686) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996995) (lf 1022424876948422668) (lf 5167996995) (lf 5167996995)) (node (lf 15638257833) (lf 8117288049742616723476) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 1022407286104293408) (lf 14295916691) (lf 14295916691)) (node (lf 1941737) (lf 8117360110635189665818) (lf 1941737) (lf 1941737))) (node (node (lf 10551816850933027127318) (lf 1035914784774340638) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 855787295844155546) (lf 6862999537914772619308) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311441764553) (lf 972880880249536572) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 1153024869706203172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 335877) (lf 3260709) (lf 1153029269497610302) (lf 335877)) (node (lf 2751782949) (lf 1144031962157006934) (lf 2751782949) (lf 2751782949)) (node (lf 55531042054213) (lf 8265105217603160948794) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 6789122473134578204686) (lf 811075) (lf 811075))) (node (node (lf 96217938911371) (lf 3375445) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 123157382692916) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285601153092) (lf 1022425976594284558) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941731) (lf 1153029266679037972) (lf 1941731) (lf 1941731))) (node (node (lf 7895918115861830975622) (lf 10604290078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 783713200205316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237843) (lf 846766896543399972) (lf 121510599237843) (lf 121510599237843)) (node (lf 811091) (lf 7969741125347505913888) (lf 811091) (lf 811091))) (node (node (lf 10671579279) (lf 1144008872412823596) (lf 10671579279) (lf 10671579279)) (node (lf 139100905971885) (lf 9298167914032467279916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728715) (lf 1022435875822960708) (lf 1728715) (lf 1728715)) (node (lf 1720444884832075838) (lf 7305757421183091310630) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1153024870511509552) (lf 548871)) (node (lf 2617548835) (lf 1008905281503756340) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 9371900848231422787630) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843407) (lf 1153003977374351372) (lf 1843407) (lf 1843407))) (node (node (lf 1646737) (lf 3309873) (lf 1646737) (lf 1646737)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9371954912317672259668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1153018271159943182) (lf 1892455) (lf 1892455))) (node (node (lf 1187981) (lf 3457381) (lf 1187981) (lf 1187981)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197967) (lf 1022405086409916438) (lf 13893197967) (lf 13893197967)) (node (lf 1941677) (lf 8117360108436166410262) (lf 1941677) (lf 1941677))) (node (node (lf 12416393365) (lf 13825531982) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 9371783745845017919518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384979) (lf 1022418282294476848) (lf 14564384979) (lf 14564384979)) (node (lf 8523800631) (lf 8560136014899087638560) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3260687) (lf 1153049059767681072) (lf 1204363)) (node (lf 99517413499043) (lf 139646903238710) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 9298185932829023305780) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144037465017401502) (lf 8117414146134136815628) (lf 1144037465017401502) (lf 1144037465017401502))) (node (node (lf 11476885643) (lf 3522875) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 102266124582956) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 1022395190134030348) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1153030365788028942) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3539307) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526737) (lf 126457662455886) (lf 97318524526737) (lf 97318524526737)) (node (lf 1843405) (lf 1022408385213284378) (lf 1843405) (lf 1843405)) (node (lf 1958095) (lf 1153040261929697302) (lf 1958095) (lf 1958095))) (node (node (lf 837756402512576650) (lf 16912539772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559987) (lf 9298122870339612098590) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076770979996205891734) (lf 1022425979412856888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248887001) (lf 1153042461624074272) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 122887) (lf 3195163) (lf 8117450201319434911804) (lf 122887)) (node (lf 56628540203047) (lf 1135020364721520718) (lf 56628540203047) (lf 56628540203047)) (node (lf 97322144410151951708749891) (lf 1144037459110920246) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17248821409) (lf 7231799294908138962958) (lf 17248821409) (lf 17248821409))) (node (node (lf 918828891447050372) (lf 3227975) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812916909) (lf 117659421818926) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 1044959917515800588) (lf 13758980291) (lf 13758980291)) (node (lf 15638241449) (lf 7231862348601457147924) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824099) (lf 138553498501216) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 846764697520144416) (lf 1728707) (lf 1728707)) (node (lf 2105577) (lf 7010609509406131847194) (lf 2105577) (lf 2105577))) (node (node (lf 88521357615247) (lf 783720902088310828) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124085) (lf 8264979109117012951084) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1044938474623098940) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050138345532) (lf 6789194543922755797030) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 598033) (lf 3211559) (lf 1153042463637340222) (lf 598033)) (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115941660810297348) (lf 9371972912422530613306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 7305631307199385174030) (lf 1859779) (lf 1859779))) (node (node (lf 7600842263877932630150) (lf 3490135) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 140752723230734) (lf 13758980237) (lf 13758980237)) (node (lf 1958091) (lf 6789095455934860443670) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 11543830572) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 8412499010814847860766) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 1022425978070679588) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 7010555469509138186272) (lf 2023651) (lf 2023651))) (node (node (lf 12819095703) (lf 837765197128482862) (lf 12819095703) (lf 12819095703)) (node (lf 138551150198956) (lf 9372080991117006307372) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 1022435875957178438) (lf 1810525) (lf 1810525)) (node (lf 17114783935) (lf 8117423167627042734118) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 7305793455477668479024) (lf 286739)) (node (lf 11476983971) (lf 1144013270325116980) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 9371954891426951331886) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101255839) (lf 7010483400919983849484) (lf 15101255839) (lf 15101255839))) (node (node (lf 7379454317793767374980) (lf 3522869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 112160789856286) (lf 3959775243) (lf 3959775243)) (node (lf 7896134315035445444742) (lf 9372081013107238862932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 7305757407988951777294) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 113263388508236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695887) (lf 1022418280549646358) (lf 1695887) (lf 1695887)) (node (lf 16980484301) (lf 1153022669743390742) (lf 16980484301) (lf 16980484301))) (node (node (lf 14564139161) (lf 14362001413) (lf 14564139161) (lf 14564139161)) (node (lf 3825655849) (lf 8486421095098641645598) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 1022424879364341808) (lf 16577667287) (lf 16577667287)) (node (lf 2089207) (lf 7969849211738563002400) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3195157) (lf 8117414170323392626744) (lf 1597587)) (node (lf 125906229469349) (lf 1026922978548154426) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 1135009369000722486) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401323098144) (lf 1153030365653811212) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 42334217674763) (lf 3473729) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646789) (lf 1022405085738827788) (lf 1646789) (lf 1646789)) (node (lf 13282128667113555558440) (lf 5903633724897170210836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836929063844724740) (lf 3391859) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 123159530176596) (lf 11879686313) (lf 11879686313)) (node (lf 1843345) (lf 1022420479841370138) (lf 1843345) (lf 1843345)) (node (lf 16040911023) (lf 6936696432321592819738) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636831121435) (lf 783713205641134110) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648923) (lf 9371954882630858309662) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332425) (lf 140749837197368) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999036632) (lf 6936768495413189017636) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 1171591) (lf 3490079) (lf 8117540273311982485564) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 1026937272199315540) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624729795) (lf 1144040757645852726) (lf 13624729795) (lf 13624729795)) (node (lf 15101304993) (lf 5903651735997144842254) (lf 15101304993) (lf 15101304993))) (node (node (lf 43433863667727) (lf 3375437) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 138550143057966) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695947) (lf 1022405085873045518) (lf 1695947) (lf 1695947)) (node (lf 893027) (lf 7010609506107596963860) (lf 893027) (lf 893027))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286629) (lf 139653278580836) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 1022425977802244128) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153052362330144944) (lf 1153040262198132762) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 105014166282391) (lf 918828890909671468) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 9371864818334892130348) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 140750105829436) (lf 14564368537) (lf 14564368537)) (node (lf 140754468831452) (lf 8560081975002093977638) (lf 140754468831452) (lf 140754468831452)))) (node (node (node (lf 79791760605869320014184452) (lf 3326247) (lf 8117540277710028996676) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 125908377182403) (lf 9371954907919625748556) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 6936714440123032567822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140973581) (lf 3277145) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 14227767350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758931085) (lf 1022408384810631188) (lf 13758931085) (lf 13758931085)) (node (lf 1663147) (lf 1153006177068728342) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 12080685108) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163571364) (lf 9297969747952281223198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573217428) (lf 140752723410980) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859763) (lf 1153018272367902752) (lf 1859763) (lf 1859763))) (node (node (lf 2214846481) (lf 963865986695086126) (lf 2214846481) (lf 2214846481)) (node (lf 4228341815) (lf 1008901980485500974) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556749) (lf 1044959922616074328) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105599) (lf 1153049059096592422) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 7969885249331675054128) (lf 1138821)) (node (lf 55528894308389) (lf 112159112134710) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 9371783757939645825076) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089175) (lf 6789194529629104635916) (lf 2089175) (lf 2089175))) (node (node (lf 1812062219) (lf 3522871) (lf 1812062219) (lf 1812062219)) (node (lf 11611234443) (lf 123155906297886) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489704943750) (lf 9372081014206750490710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 1153024868229808142) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812127763) (lf 3211625) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 125358016593996) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 1022425977131155478) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 8117414151631694954518) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270031589404983306) (lf 15033491552) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 8486430102297896402974) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 1044959919931719728) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 8117450185926272122912) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 106501) (lf 3326229) (lf 1153030368606601272) (lf 106501)) (node (lf 8412526037914533249156) (lf 954875280114745420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094107681) (lf 1135020364117164086) (lf 4094107681) (lf 4094107681)) (node (lf 1843421) (lf 7010429358823966933006) (lf 1843421) (lf 1843421))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 138550008840236) (lf 103915728511147) (lf 103915728511147)) (node (lf 1908937) (lf 1022418279878557708) (lf 1908937) (lf 1908937)) (node (lf 15638257893) (lf 6789122476433113088020) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981059645284720644) (lf 3539315) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 1022435873004388378) (lf 5839151171) (lf 5839151171)) (node (lf 16040927409) (lf 1153009475872096282) (lf 16040927409) (lf 16040927409))) (node (node (lf 17044242358287) (lf 927828393717252126) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911211163) (lf 9298194927933650157598) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 882808887701962812) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753059381432) (lf 7231952429390097743908) (lf 140753059381432) (lf 140753059381432)))) (node (node (node (lf 204807) (lf 3277089) (lf 1153049060572987452) (lf 204807)) (node (lf 1035920284480454790) (lf 1144030862645379156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 8117261024846317568014) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81605370723245044522893318) (lf 3408207) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1022418280012775438) (lf 1679437) (lf 1679437)) (node (lf 811051) (lf 1153024868632461332) (lf 811051) (lf 811051))) (node (node (lf 84023517546408279848181766) (lf 3473791) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337380) (lf 6420241643651337650206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 140752723378208) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 1153011675298037792) (lf 958515) (lf 958515))) (node (node (lf 12819112095) (lf 1026915281966759980) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 9298113870836938735660) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810635) (lf 1022438074443595838) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 7231952430489609371686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3522861) (lf 8117540278809540624454) (lf 1384583)) (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 9298122896727891165262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 7305658328797149446158) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473613) (lf 3375457) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 15435874358) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1022420479438716948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 6936696430122569564182) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825475609) (lf 1105974) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163456660) (lf 954849988058726430) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 1022420480646676518) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 7969822190140798730272) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756950164884619280) (lf 1135002772535476270) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4228309039) (lf 8264979110216524578862) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 140752723869788) (lf 14832804045) (lf 14832804045)) (node (lf 2105569) (lf 8560118009296671146032) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 7969840213335401267248) (lf 155653)) (node (lf 1008894837821472912) (lf 918833288956182580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8523341855) (lf 9298086850338686091310) (lf 8523341855) (lf 8523341855)) (node (lf 139103053717709) (lf 6936615359831718608908) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1646725) (lf 3506479) (lf 1153049062720471132) (lf 1646725)) (node (lf 12416589993) (lf 1144052852743716988) (lf 12416589993) (lf 12416589993)) (node (lf 47834058006599) (lf 9372081009808703979598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062977070778040484) (lf 7010555459613533536270) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1187983) (lf 3514795) (lf 1187983) (lf 1187983)) (node (lf 105015105904783) (lf 116560715481146) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920480632667160590) (lf 1044959918052671508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941733) (lf 8117288050842128351254) (lf 1941733) (lf 1941733))) (node (node (lf 12416393367) (lf 13691314252) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 7822257243650597011486) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 1022438072832983078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 7305757417884556427296) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3162383) (lf 1153040263674527792) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 125353251864630) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650796044446) (lf 9298113875234985246772) (lf 139650796044446) (lf 139650796044446)) (node (lf 14430101663) (lf 7010609501709550452748) (lf 14430101663) (lf 14430101663))) (node (node (lf 10403045515) (lf 3440955) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 95669054717996) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 9372081019704308629600) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 1153025967741452302) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 3288702993) (lf 117661569302606) (lf 3288702993) (lf 3288702993)) (node (lf 1843407) (lf 140752723296278) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 1153025968278323222) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550660251) (lf 15436144742) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 9298113863140357341214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430036119) (lf 1022420481854636088) (lf 14430036119) (lf 14430036119)) (node (lf 16577798361) (lf 8117540257918819696672) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1220741) (lf 3293463) (lf 8560145037491505184828) (lf 1220741)) (node (lf 56628003282983) (lf 1008919575154917454) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441185969645944864) (lf 1135024762163740726) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101272225) (lf 6789077437138304417806) (lf 15101272225) (lf 15101272225))) (node (node (lf 774698310208405636) (lf 3342661) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 112161863598126) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 1022425976460066828) (lf 5167996939) (lf 5167996939)) (node (lf 1908965) (lf 1153009475469443092) (lf 1908965) (lf 1908965))) (node (node (lf 810731505810817156) (lf 3375485) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 1022408385615937568) (lf 1761491) (lf 1761491)) (node (lf 2105581) (lf 8560081968405024210970) (lf 2105581) (lf 2105581))) (node (node (lf 10551816850933027127310) (lf 1134993976576671774) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 846779546229620890) (lf 9371756731943835041836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564384981) (lf 1022435875286089788) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347548) (lf 7969849213937586257956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598021) (lf 3309861) (lf 8117459209618201296958) (lf 598021)) (node (lf 3288670247) (lf 1026943869269082208) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 8412724206189379584058) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 6936696425724523053070) (lf 811043) (lf 811043))) (node (node (lf 113811198828687) (lf 3424597) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 125356405981236) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1022435872199081998) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941707) (lf 1153040261795479572) (lf 1941707) (lf 1941707))) (node (node (lf 963853893275631750) (lf 10604306462) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995749) (lf 7527055295275178770462) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 1022420480512458788) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 8560036935707285307424) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 810743599364210734) (lf 12819095707) (lf 12819095707)) (node (lf 103916332548268) (lf 9371954890327439704108) (lf 103916332548268) (lf 103916332548268)) (node (lf 1728667) (lf 1022438074846249028) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 7969840207837843128358) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 7969849220534656024624) (lf 155659)) (node (lf 11208532131) (lf 1026919680013271092) (lf 11208532131) (lf 11208532131)) (node (lf 34638576082975) (lf 9298122879135705120814) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089185) (lf 6493974566855176880140) (lf 2089185) (lf 2089185))) (node (node (lf 1384601) (lf 3375413) (lf 1384601) (lf 1384601)) (node (lf 3154485291) (lf 98966650126366) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9371972926716181774420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 6936804512115580141582) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695943) (lf 1022408384944848918) (lf 1695943) (lf 1695943)) (node (lf 16980484325) (lf 1153018271696814102) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877013) (lf 14227767301) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 7600977379558972555294) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 846773493613166640) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 1153024869437767712) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7010609525898806263864) (lf 1335435)) (node (lf 125906229436579) (lf 139647037456438) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358201) (lf 9371972909123995729972) (lf 4228358201) (lf 4228358201)) (node (lf 1843297) (lf 1153024868095590412) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3350935) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 1022398488668962828) (lf 1646791) (lf 1646791)) (node (lf 57731273498697) (lf 1153040261392826382) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 138552290541646) (lf 11879702701) (lf 11879702701)) (node (lf 15101173905) (lf 1022413882771505178) (lf 15101173905) (lf 15101173905)) (node (lf 1958063) (lf 8560280124589605617686) (lf 1958063) (lf 1958063))) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 8412724190796216795166) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 1022435875017654328) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 6789149506826970382372) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 188423) (lf 3244315) (lf 1153029269363392572) (lf 188423)) (node (lf 88858040197222780681601030) (lf 1144027563976278094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 1035953265466703926) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 7305586271203111387150) (lf 15101305049) (lf 15101305049))) (node (node (lf 918828891648401540) (lf 3260743) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 123156980039726) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 140752723214348) (lf 1679563) (lf 1679563)) (node (lf 1908937) (lf 6936768486617095995412) (lf 1908937) (lf 1908937))) (node (node (lf 954862087250813060) (lf 3473789) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1022420480244023328) (lf 1728659) (lf 1728659)) (node (lf 17248886961) (lf 8117414153830718210074) (lf 17248886961) (lf 17248886961))) (node (node (lf 105014166282395) (lf 810742499852582956) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124077) (lf 7600977387255553949740) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 1044959920737026108) (lf 15101272277) (lf 15101272277)) (node (lf 114852565098911132447113276) (lf 6936768496512700645414) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 335897) (lf 3227943) (lf 1153049060707205182) (lf 335897)) (node (lf 3825541157) (lf 1144037459580928096) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904068) (lf 9372080998813587701818) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 7969714093854136991758) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581174406) (lf 3178841) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 12482723894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 1022401787740766228) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 6936669408524805292054) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 11678031918) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 9297942726354516951070) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1022435873675477028) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 7969786161343779700768) (lf 2023635) (lf 2023635))) (node (node (lf 12819095695) (lf 918829990421299246) (lf 12819095695) (lf 12819095695)) (node (lf 1135011022429913260) (lf 9371756733043346669614) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555767885) (lf 1044959921408114758) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153061708850118846) (lf 1153025969352065062) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 8117450194722365145136) (lf 548883)) (node (lf 12013854883) (lf 1144013269854748679) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672799) (lf 9371972905825460846638) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603727) (lf 8117288045344570212364) (lf 17114603727) (lf 17114603727))) (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 113260301500446) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 9298167937122211463254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 7969840194643703595022) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 116561923440716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 846759199962005526) (lf 16040714383) (lf 16040714383)) (node (lf 16980484269) (lf 7010609507207108591638) (lf 16980484269) (lf 16980484269))) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655833) (lf 9298077834343338311710) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 1022425978875985968) (lf 14564384919) (lf 14564384919)) (node (lf 2023655) (lf 8117423164328507850784) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3227925) (lf 8560136028093227171896) (lf 1597603)) (node (lf 125906229502117) (lf 1035930177802911802) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228325409) (lf 1144016568389681206) (lf 4228325409) (lf 4228325409)) (node (lf 193520556802080) (lf 1153040261258608652) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 42334217707533) (lf 3522881) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 1022407284762116108) (lf 14564270277) (lf 14564270277)) (node (lf 1621353597059530792) (lf 6789077440436839301140) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10182981044251920580612) (lf 3424627) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 125358553464916) (lf 11879686289) (lf 11879686289)) (node (lf 1008919579920498832) (lf 1022421579353014298) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718383) (lf 7010483408616565243930) (lf 17114718383) (lf 17114718383))) (node (node (lf 18144022421519) (lf 86870344515614) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399583387) (lf 8486529181489698734110) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438565960) (lf 140752723574840) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140753999036600) (lf 8117360116132747804708) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1237127) (lf 3178785) (lf 1153040264479834172) (lf 1237127)) (node (lf 127005338443943) (lf 1035944471454072916) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161600707) (lf 1144052852273938486) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474209) (lf 6493947546356924235790) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 139649654702126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 1022407284896333838) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 7231970434992514236436) (lf 892971) (lf 892971))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 138553901154406) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995624981) (lf 1022435873407041568) (lf 51132995624981) (lf 51132995624981)) (node (lf 974965) (lf 1153042461221421082) (lf 974965) (lf 974965))) (node (node (lf 10805829783) (lf 927836090164428844) (lf 10805829783) (lf 10805829783)) (node (lf 4094074925) (lf 7896134299634698403884) (lf 4094074925) (lf 4094074925)) (node (lf 15101272217) (lf 1022424880303865918) (lf 15101272217) (lf 15101272217)) (node (lf 140754468831420) (lf 1153018272770555942) (lf 140754468831420) (lf 140754468831420)))) (node (node (node (lf 1106053) (lf 3375405) (lf 1153040265016705092) (lf 1106053)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 64328208785445) (lf 1153011674090078222) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2214731791) (lf 3293529) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510375) (lf 14362001462) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738445) (lf 1022413882368851988) (lf 14832738445) (lf 14832738445)) (node (lf 1071986468854513834) (lf 6125039690877872898070) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 2214797333) (lf 12080701492) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571348) (lf 9371756724247253647390) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 972894631594852500) (lf 1022413883576811558) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 6936804522011184791584) (lf 1728691) (lf 1728691))) (node (node (lf 6509830175) (lf 1008901983103090734) (lf 6509830175) (lf 6509830175)) (node (lf 4228341807) (lf 1135002771930923054) (lf 4228341807) (lf 4228341807)) (node (lf 15101305045) (lf 140751984681048) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 6936804530807277813808) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 8117459201921619902512) (lf 1204357)) (node (lf 55528894341157) (lf 113258623778870) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 9298077846437966217268) (lf 140200551866527) (lf 140200551866527)) (node (lf 1761439) (lf 6936768482219049484300) (lf 1761439) (lf 1761439))) (node (node (lf 9597722763) (lf 3178809) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 125354929586206) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 9298185957018279116896) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7231979438893234110478) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 126457528238156) (lf 3288719405) (lf 3288719405)) (node (lf 15101190349) (lf 1022435872735952918) (lf 15101190349) (lf 15101190349)) (node (lf 7449927759) (lf 1153024868766679062) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776339) (lf 15301910628) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 9298086841542593069086) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134471) (lf 140749300326448) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 1153029267484344352) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 172037) (lf 3162391) (lf 7231979464182001549372) (lf 172037)) (node (lf 8412526040113556504708) (lf 1008918475777507404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094042145) (lf 1144027563506122806) (lf 4094042145) (lf 4094042145)) (node (lf 17248821469) (lf 1153002877996924942) (lf 17248821469) (lf 17248821469))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 846753702403866636) (lf 15638143177) (lf 15638143177)) (node (lf 1908967) (lf 6936696429023057936404) (lf 1908967) (lf 1908967))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1022438072027676698) (lf 14430150867) (lf 14430150867)) (node (lf 2105583) (lf 6789149501329412243482) (lf 2105583) (lf 2105583))) (node (node (lf 34636696870935) (lf 1008893186875850782) (lf 34636696870935) (lf 34636696870935)) (node (lf 102816351084699) (lf 9372080983420424912926) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438467608) (lf 1022424880169648188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 7305739405685070168100) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598023) (lf 3178789) (lf 7305793463174249873470) (lf 598023)) (node (lf 1035923583082487942) (lf 1008923973201428566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336097181763) (lf 8265096210403906191418) (lf 42336097181763) (lf 42336097181763)) (node (lf 17248821409) (lf 1153006176531857422) (lf 17248821409) (lf 17248821409))) (node (node (lf 96216999387275) (lf 3440975) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 113261777895476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 846754801915494414) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 7969849205141493235732) (lf 614443) (lf 614443))) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 6494001599448057430048) (lf 974947) (lf 974947))) (node (node (lf 105014032031895) (lf 1035922481221517356) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665325) (lf 9371900847131911159852) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 1044959920871243838) (lf 1810587) (lf 1810587)) (node (lf 1720444884832141422) (lf 8560118003799113007142) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646727) (lf 3359023) (lf 1153040265150922822) (lf 1646727)) (node (lf 15637749927) (lf 1135033558861054054) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 8486511193479468286030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132933) (lf 7969741115451901263886) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221927) (lf 16912449590) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1022421578950361108) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 7010483406417541988374) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959257) (lf 12482723845) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 1008893184392478750) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 1022421580158320678) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 8560118000500578123808) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521290481808) (lf 1144009971790233646) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 140753059471464) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 1153022671488221232) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 8117414165925346115632) (lf 90119)) (node (lf 123156108083344) (lf 927840488210939956) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148527) (lf 9371873826633658515502) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232471756) (lf 1152999579327774732) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1253521) (lf 3522863) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 1144052852877934716) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 9298122900026426048596) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044961022799544484) (lf 7969786151448175050766) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893198023) (lf 140752723279892) (lf 13893198023) (lf 13893198023)) (node (lf 2072813) (lf 1153009475603660822) (lf 2072813) (lf 2072813))) (node (node (lf 14563877015) (lf 13825064965) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 8264979101420431556638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1044959919260631078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 7969840204539308245024) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3211535) (lf 8560280138883256778800) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 126452763508790) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1144019321196232862) (lf 9371900851529957670964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114521759) (lf 7305757406889440149516) (lf 17114521759) (lf 17114521759))) (node (node (lf 11476787339) (lf 3473723) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 98967589650476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 9372081021903331885156) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 1153029266276384782) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 123159127523406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695889) (lf 1022405086678351898) (lf 1695889) (lf 1695889)) (node (lf 1958119) (lf 1153029266813255702) (lf 1958119) (lf 1958119))) (node (node (lf 12550627475) (lf 16912449541) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9371900839435329765406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577650839) (lf 1022421581366280248) (lf 16577650839) (lf 16577650839)) (node (lf 16577798329) (lf 1153040262600785952) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1351813) (lf 3326231) (lf 1153025970828460092) (lf 1351813)) (node (lf 56628540153895) (lf 1026933971449659397) (lf 56628540153895) (lf 56628540153895)) (node (lf 1597507) (lf 1144031961552699446) (lf 1597507) (lf 1597507)) (node (lf 2105569) (lf 6936651389728249266190) (lf 2105569) (lf 2105569))) (node (node (lf 918813498284261508) (lf 3162439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577765) (lf 113261375242286) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214723) (lf 1022435872064864268) (lf 5302214723) (lf 5302214723)) (node (lf 15638241449) (lf 6789140490831622602772) (lf 15638241449) (lf 15638241449))) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170915) (lf 125359358771296) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 17248919729) (lf 1153018271965249562) (lf 17248919729) (lf 17248919729))) (node (node (lf 10551816850933027094542) (lf 1144001175697211422) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 855786745484361882) (lf 918828887084285996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272279) (lf 990895278759051324) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 1153025969217847332) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204817) (lf 3326245) (lf 8117540274411494113342) (lf 204817)) (node (lf 3825541159) (lf 1026943869403299936) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 9298167921729048674362) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 7010483402019495477262) (lf 1876195) (lf 1876195))) (node (node (lf 6420178585566483398790) (lf 3473749) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 126455917625396) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980293) (lf 1022438071222370318) (lf 13758980293) (lf 13758980293)) (node (lf 1941675) (lf 1153042460818767892) (lf 1941675) (lf 1941675))) (node (node (lf 963857191877664902) (lf 11543085061) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995733) (lf 7822203200455068467230) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 1022421580024102948) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 6789194540624220913696) (lf 679987) (lf 679987))) (node (node (lf 105014031999119) (lf 95666437537838) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 9371972904725949218860) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663131) (lf 1044959921273897028) (lf 1663131) (lf 1663131)) (node (lf 17249067247) (lf 1153024869840420902) (lf 17249067247) (lf 17249067247))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 8117423173124600873008) (lf 286731)) (node (lf 11476967587) (lf 1035926879268028468) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 9371909855430677545006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843359) (lf 6789122472035066576908) (lf 1843359) (lf 1843359))) (node (node (lf 1646745) (lf 3424565) (lf 1646745) (lf 1646745)) (node (lf 3959791659) (lf 10603642910) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 9298194957620464107604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1153022669206519822) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 792716004433461270) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 6936804516513626652694) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416458905) (lf 14228168788) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 8265060166213724373022) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1022420481317765168) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7231979448788838760480) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3326223) (lf 7305757431078695960632) (lf 1597579)) (node (lf 99517413531813) (lf 918836587491065914) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358193) (lf 9372080995515052818484) (lf 4228358193) (lf 4228358193)) (node (lf 53332555800609) (lf 7969849200743446724620) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 113261241024556) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 1022399588180606988) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 1153042460416114702) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 139651802185806) (lf 11879702697) (lf 11879702697)) (node (lf 1679505) (lf 1022418280818081818) (lf 1679505) (lf 1679505)) (node (lf 17114718439) (lf 1153042460952985622) (lf 17114718439) (lf 17114718439))) (node (node (lf 18144022454295) (lf 17046741118) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 8486511167091189219358) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348821) (lf 1022438074040942648) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 7010510435711887654948) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 319495) (lf 3277083) (lf 8117459208518689669180) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1144027564110495822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 1135032458745249846) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 8117243010447808053262) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 125356003328046) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1022399588314824718) (lf 13758980235) (lf 13758980235)) (node (lf 1908905) (lf 1153018271562596372) (lf 1908905) (lf 1908905))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 837768498751226002) (lf 126459138850916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 1022421579755667488) (lf 1744981) (lf 1744981)) (node (lf 1908913) (lf 1153024869035114522) (lf 1908913) (lf 1908913))) (node (node (lf 10805829787) (lf 94566925910060) (lf 10805829787) (lf 10805829787)) (node (lf 8389107771) (lf 8412634126500250615852) (lf 8389107771) (lf 8389107771)) (node (lf 123709622493337) (lf 140750105632828) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224522429) (lf 7969786164642314584102) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 598041) (lf 3260711) (lf 8117459212916736180292) (lf 598041)) (node (lf 7046766629) (lf 1144037459715145824) (lf 7046766629) (lf 7046766629)) (node (lf 117111747289283) (lf 9371900864724097204300) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 8117288046444081840142) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3211609) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 13690830902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738501) (lf 1022405086275698708) (lf 14832738501) (lf 14832738501)) (node (lf 1859787) (lf 7010456384819777716246) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 11678048302) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1022438072698765348) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 8117360113933724549152) (lf 2023603) (lf 2023603))) (node (node (lf 7010483411371519295630) (lf 927837189676056622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551150149804) (lf 837765192095285294) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057749) (lf 140752723689542) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249067261) (lf 1153029267886997542) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548899) (lf 3293449) (lf 8560172052492199690288) (lf 548899)) (node (lf 12013887651) (lf 1144013270459334708) (lf 12013887651) (lf 12013887651)) (node (lf 69823216607263) (lf 9372080992216517935150) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114603679) (lf 1153009474932572172) (lf 17114603679) (lf 17114603679))) (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 11611234467) (lf 116558836432926) (lf 11611234467) (lf 11611234467)) (node (lf 8486466154191170060422) (lf 9371954913417183887446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 8117414147233648443406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 117661435084876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893198023) (lf 1022420479572934678) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 7305757412386998288406) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 9371864810638310735902) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415303) (lf 1022435874480783408) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023639) (lf 8560145022098342395936) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153024871048380472) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1135009369605242938) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228259873) (lf 1144026463994478646) (lf 4228259873) (lf 4228259873)) (node (lf 193520556769312) (lf 1153042460281896972) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238057828838834188) (lf 125355869110316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1022408384273760268) (lf 15638012101) (lf 15638012101)) (node (lf 1621353596925313064) (lf 7010438369321756573716) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 797232803100295312) (lf 126458065109076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 7231844337501482516506) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121431) (lf 837756401035460638) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276715) (lf 9298185920734395400222) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 855787289937690684) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753998905528) (lf 1153018272636338212) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 1368199) (lf 3211553) (lf 8560280145480326545468) (lf 1368199)) (node (lf 783718705347707014) (lf 1135023663256404052) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161633475) (lf 7822338323837052616762) (lf 14161633475) (lf 14161633475)) (node (lf 17248821465) (lf 6789095451536813932558) (lf 17248821465) (lf 17248821465))) (node (node (lf 81605370651179753903570950) (lf 3490125) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 12080037940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663171) (lf 1022408384407977998) (lf 1663171) (lf 1663171)) (node (lf 909411) (lf 7969840197942238478356) (lf 909411) (lf 909411))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 139653412798566) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1022438072430329888) (lf 46734814781461) (lf 46734814781461)) (node (lf 958563) (lf 6493992592248802672672) (lf 958563) (lf 958563))) (node (node (lf 105014166282383) (lf 954857687928700972) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107765) (lf 8265069181109560524844) (lf 8389107765) (lf 8389107765)) (node (lf 8265118743802991411352) (lf 972881979761164350) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140754468700348) (lf 6936804525309719674918) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 1187975) (lf 3440941) (lf 8560280149878373056580) (lf 1187975)) (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 9298113889528636407886) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 6789149494732342476814) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473615) (lf 3342681) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 15033172022) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 1022418280415428628) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 6493974572352735019030) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 442373) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 837756396002263070) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990909030104334484) (lf 1022418281623388198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135255098540210) (lf 7010591498306157215776) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6509830169) (lf 1026916381478387758) (lf 6509830169) (lf 6509830169)) (node (lf 4228341791) (lf 1144009971319881774) (lf 4228341791) (lf 4228341791)) (node (lf 15101305037) (lf 140752723837016) (lf 15101305037) (lf 15101305037)) (node (lf 2105597) (lf 7010591507102250238000) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8560181059691454447664) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 116557158711350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551768223) (lf 9371864822732938641460) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089167) (lf 8117360102938608271372) (lf 2089167) (lf 2089167))) (node (node (lf 10403029131) (lf 3309881) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 126454441230366) (lf 12550791339) (lf 12550791339)) (node (lf 4899528773) (lf 9371972933313251541088) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 7969849201842958352398) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3260777) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 138552156323916) (lf 3288719401) (lf 3288719401)) (node (lf 1695949) (lf 1022438071759241238) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 7231979443291280621590) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671579283) (lf 15301927012) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 140752723509296) (lf 14430134423) (lf 14430134423)) (node (lf 17249001705) (lf 8117459193125526880288) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 303109) (lf 3211543) (lf 7305766440476973973564) (lf 303109)) (node (lf 8412526040113757855876) (lf 1026932874152804428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 3825606689) (lf 1135023662652096566) (lf 3825606689) (lf 3825606689)) (node (lf 15101304993) (lf 5682272792713718054926) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887797121270329483268) (lf 3227973) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119232770189) (lf 98967723868206) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1022420478901846028) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 7010483405318030360596) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 1044959918455324698) (lf 1745107) (lf 1745107)) (node (lf 17248936113) (lf 6936768489915630878746) (lf 17248936113) (lf 17248936113))) (node (node (lf 34636696870927) (lf 1026907585385365534) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295844221098) (lf 7527055302971760164908) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691792317210304249880) (lf 891816086956720188) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 7010609514903689986084) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139269) (lf 3195173) (lf 7969876249829001691198) (lf 139269)) (node (lf 1035923583015338118) (lf 1035945570965700694) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55530236715075) (lf 8412670162993851039802) (lf 55530236715075) (lf 55530236715075)) (node (lf 827491) (lf 6125039686479826386958) (lf 827491) (lf 827491))) (node (node (lf 96217938927759) (lf 3457359) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 116560312827956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458639373) (lf 1022420479036063758) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 8117423157731438084116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447603) (lf 9371720695450234617886) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995510293) (lf 1022413883442593828) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 6789149504627947126816) (lf 974931) (lf 974931))) (node (node (lf 10671579287) (lf 1135001673023848492) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021045) (lf 8265105209906579554348) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832787659) (lf 140752723623998) (lf 14832787659) (lf 14832787659)) (node (lf 14093884496544902529086) (lf 1153022670817132582) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3408175) (lf 8560280150977884684358) (lf 1187973)) (node (lf 11879653541) (lf 1135033558995271782) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 9298167932724164952142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 8117315068041846112270) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3440993) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155279) (lf 17046683702) (lf 105015240155279) (lf 105015240155279)) (node (lf 1504262753983479878) (lf 1022424877485293588) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8389501005) (lf 7231844335302459260950) (lf 8389501005) (lf 8389501005))) (node (node (lf 5973155865) (lf 12483338298) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 1134993975837900830) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1153022670414479392) (lf 7852564565) (lf 7852564565))) (node (node (lf 1008894837821472912) (lf 1144009971924451374) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 5903597691702104670220) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 7010609521500759752752) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 8560136023695180660784) (lf 286727)) (node (lf 1335331) (lf 954862085975212084) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 9298113871936450363438) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843415) (lf 6936651388628737638412) (lf 1843415) (lf 1843415))) (node (node (lf 1384593) (lf 3211569) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 94568603549726) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9298167936022699835476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 8117360104038119899150) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (node (lf 131403384938639) (lf 123157785346106) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695947) (lf 1022401787874983958) (lf 1695947) (lf 1695947)) (node (lf 1941709) (lf 6936768487716607623190) (lf 1941709) (lf 1941709))) (node (node (lf 10805780629) (lf 13825515598) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 9297996769550045495326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 140752723427366) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 8117414157129253093408) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3244303) (lf 1153042462697816112) (lf 1597575)) (node (lf 99517145063587) (lf 138547391594550) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650795946142) (lf 9371954894725486215220) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114456223) (lf 7969840193544191967244) (lf 17114456223) (lf 17114456223))) (node (node (lf 13624270987) (lf 3506491) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 11543167020) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 9372081023002843512934) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 8117459183229922230286) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 125358150811726) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679561) (lf 1022407285701640218) (lf 1679561) (lf 1679561)) (node (lf 2089199) (lf 8117459187627968741398) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 8265105202209998159902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804116066455) (lf 1022424879901212728) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577667257) (lf 8560280130087163756576) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1613957) (lf 3162395) (lf 7969876248729490063420) (lf 1613957)) (node (lf 30239724199971) (lf 1026933973664432206) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 1135030259721961526) (lf 4765294659) (lf 4765294659)) (node (lf 1843361) (lf 7010438366023221690382) (lf 1843361) (lf 1843361))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 116559910174766) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 1022438071088152588) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 7010501419716539875348) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 126458870415456) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 1941681) (lf 6936804518712649908250) (lf 1941681) (lf 1941681))) (node (node (lf 88521357615255) (lf 1144001175831429150) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 1144008871808253996) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1022438074309378108) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 1153030367264423972) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 335889) (lf 3162407) (lf 1153040264614051902) (lf 335889)) (node (lf 7046766631) (lf 1035951068523839584) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 9371954898024021098554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 7231844330904412749838) (lf 1892579) (lf 1892579))) (node (node (lf 7600770206283894702214) (lf 3424599) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770743823) (lf 138550545711156) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738507) (lf 1044959917650018318) (lf 14832738507) (lf 14832738507)) (node (lf 1958115) (lf 5903651740395191353366) (lf 1958115) (lf 1958115))) (node (node (lf 963857191810515078) (lf 11543814188) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 8264925058224903012382) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1022424878559035428) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395718072385586) (lf 6936768493214165762080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546511) (lf 95666571755566) (lf 10671546511) (lf 10671546511)) (node (lf 138551150198964) (lf 9371981911925203976236) (lf 138551150198964) (lf 138551150198964)) (node (lf 120960373571738) (lf 140752723673156) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249067199) (lf 7231979452087373643814) (lf 17249067199) (lf 17249067199))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 1153025970023153712) (lf 548875)) (node (lf 12013838499) (lf 1135006071070359604) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705567) (lf 9298167915131978907694) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101255887) (lf 6936696424625011425292) (lf 15101255887) (lf 15101255887))) (node (node (lf 1646761) (lf 3473717) (lf 1646761) (lf 1646761)) (node (lf 3959808043) (lf 102265185058846) (lf 3959808043) (lf 3959808043)) (node (lf 127008023109831) (lf 9371981933915436531796) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 7010609502809062080526) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (node (lf 8781442908838841073806) (lf 139650460008506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165199) (lf 1022413882503069718) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 7969822184643240591382) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563942553) (lf 14228185172) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813353) (lf 8412634118803669221406) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384967) (lf 1022421580829409328) (lf 14564384967) (lf 14564384967)) (node (lf 7986667575) (lf 7305766425083811184672) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3178773) (lf 7969840217733447778360) (lf 1335443)) (node (lf 125905692598437) (lf 954865384510095418) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228358177) (lf 954865381221548086) (lf 4228358177) (lf 4228358177)) (node (lf 193520556802136) (lf 1153025967607234572) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 116559775957036) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 1022401787203895308) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 1153049057485979662) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 117661971955796) (lf 11879702673) (lf 11879702673)) (node (lf 1843401) (lf 846761398985261082) (lf 1843401) (lf 1843401)) (node (lf 16040911055) (lf 6789122479731647971354) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022454287) (lf 17046757502) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648939) (lf 9298167906335885885470) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348809) (lf 1044959920468590648) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 1153012775078117412) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 581639) (lf 3359007) (lf 1153030368875036732) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1008922873824018516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 1144039658134208566) (lf 14161584323) (lf 14161584323)) (node (lf 17248821469) (lf 1153003977508569102) (lf 17248821469) (lf 17248821469))) (node (node (lf 25840603766799) (lf 3342663) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 126455514972206) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 1022401787338113038) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 7010591491709087449108) (lf 909421) (lf 909421))) (node (node (lf 30238650327059) (lf 3539325) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1022424878290599968) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105521) (lf 1153025968546758682) (lf 2105521) (lf 2105521))) (node (node (lf 88521357582479) (lf 837764097616855084) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 8486421102795223040044) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 140752723607612) (lf 14564368585) (lf 14564368585)) (node (lf 139104127525053) (lf 8117360117232259432486) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598057) (lf 3309863) (lf 1153030369411907652) (lf 598057)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 9298167931624653324364) (lf 125907840311491) (lf 125907840311491)) (node (lf 64328477483045) (lf 1153009475066789902) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1187857) (lf 3227993) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 13825065014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 1022407285298987028) (lf 15906480325) (lf 15906480325)) (node (lf 1859755) (lf 8117261029244364079126) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 12080021509) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 7527082316872943042590) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573217476) (lf 1044959919126413348) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 8560081971703559094304) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 954858787440328750) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 918829986595913774) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 1022438076188426328) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249067261) (lf 1153042462026727462) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1153029268558086192) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 102263507337270) (lf 1351717) (lf 1351717)) (node (lf 105015911243935) (lf 1035926877187260468) (lf 105015911243935) (lf 105015911243935)) (node (lf 1761487) (lf 1153011673955860492) (lf 1761487) (lf 1761487))) (node (node (lf 1812045835) (lf 3473719) (lf 1812045835) (lf 1812045835)) (node (lf 12550774955) (lf 117658348077086) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489772093574) (lf 9371981935014948159574) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 8560136005003482988558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5570207763) (lf 3178857) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 1022424877619511318) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 7969840199041750106134) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845061103626) (lf 15033475168) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622761) (lf 8265069173412979130398) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1022438073504071728) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1153025968949411872) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3293461) (lf 1153025970560024632) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1144016568860000314) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107697) (lf 1008919572671742006) (lf 4094107697) (lf 4094107697)) (node (lf 15101305049) (lf 5534689832924518449166) (lf 15101305049) (lf 15101305049))) (node (node (lf 9887797105876965343236) (lf 3424579) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777865) (lf 1022413881831981068) (lf 1777865) (lf 1777865)) (node (lf 15638257893) (lf 7969669061156398088212) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981059645083369476) (lf 3506547) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1022425977399590938) (lf 5839167571) (lf 5839167571)) (node (lf 1958121) (lf 8117288053041151606810) (lf 1958121) (lf 1958121))) (node (node (lf 34636831121423) (lf 918821194462494750) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276699) (lf 9371972897029367824414) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210438565912) (lf 1022421581634715708) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 135255501242552) (lf 7010591500505180471332) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1630343) (lf 3244321) (lf 1153042463503122492) (lf 1630343)) (node (lf 8486285992611741450374) (lf 1144030862511161428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 8265069188806141919290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 7010456380421731205134) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370723237347941498886) (lf 3359055) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 102266661453876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 1022413881966198798) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 8117414150532183326740) (lf 909355) (lf 909355))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 1044959918857977888) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 7010501426313609642016) (lf 958547) (lf 958547))) (node (node (lf 10805829775) (lf 963864887183458348) (lf 10805829775) (lf 10805829775)) (node (lf 8389107757) (lf 7896161321232462676012) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 1022435875420307518) (lf 1810643) (lf 1810643)) (node (lf 139104060407996) (lf 7010591501604692099110) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1253511) (lf 3457325) (lf 1153042464039993412) (lf 1253511)) (node (lf 11879653543) (lf 1144039658134208519) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 9371900865823608832078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 6936723447322287325198) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3318163) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155303) (lf 15301640246) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 846758100450377748) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 6789122477532624715798) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893717) (lf 1089590) (lf 5972893717) (lf 5972893717)) (node (lf 846776247694688404) (lf 918821190502891550) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573102740) (lf 846767996055027750) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8389566565) (lf 7305739403486046912544) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830161) (lf 1035923580733145134) (lf 6509830161) (lf 6509830161)) (node (lf 8523341883) (lf 7527109347266800336942) (lf 8523341883) (lf 8523341883)) (node (lf 16980386013) (lf 1044959922884509788) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 7969822198936891752496) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1153030368069730352) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 117656670355510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015844126878) (lf 8265069185507607035956) (lf 105015844126878) (lf 105015844126878)) (node (lf 1695903) (lf 1153018271025725452) (lf 1695903) (lf 1695903))) (node (node (lf 11476770955) (lf 3359035) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 138549069316126) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 9298194964217533874272) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 8117423154432903200782) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 3288719377) (lf 139651667968076) (lf 3288719377) (lf 3288719377)) (node (lf 13893214353) (lf 1044959918186889238) (lf 13893214353) (lf 13893214353)) (node (lf 8523735119) (lf 7969849206241004863510) (lf 8523735119) (lf 8523735119))) (node (node (lf 102815008776331) (lf 15435874309) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 8265096195010743402526) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 140749300523056) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001689) (lf 8560181050895361425440) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 565253) (lf 3227927) (lf 7969849227131725791292) (lf 565253)) (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 1144030862041055286) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1843417) (lf 5903633721598635327502) (lf 1843417) (lf 1843417))) (node (node (lf 112711552835723) (lf 3260741) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059277) (lf 11677384750) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 1022421578413490188) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 7969714097152671875092) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 140752723329050) (lf 14295916739) (lf 14295916739)) (node (lf 1958065) (lf 7969786158045244817434) (lf 1958065) (lf 1958065))) (node (node (lf 34636696838159) (lf 1026907585519583262) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295844221082) (lf 9371729710346070769708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622509781) (lf 1022425979681292348) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007675) (lf 8117414159328276348964) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204805) (lf 3227941) (lf 8117450202418946539582) (lf 204805)) (node (lf 1384489) (lf 1135024762768031830) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875))) (node (node (lf 113811198713999) (lf 3490127) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 1022424877082640398) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958125) (lf 8117450179329202356244) (lf 1958125) (lf 1958125))) (node (node (lf 711652314142883974) (lf 98964972404743) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740197) (lf 6641611579735509680158) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1022418281489170468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7010510433512864399392) (lf 974899) (lf 974899))) (node (node (lf 105014032031887) (lf 1144008872278605868) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 9298122878036193493036) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832787611) (lf 1022425980218163268) (lf 14832787611) (lf 14832787611)) (node (lf 1720444884832141374) (lf 7010609516003201613862) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1253509) (lf 3440943) (lf 1153042464174211142) (lf 1253509)) (node (lf 12416524453) (lf 1144040758115811430) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167501956) (lf 9371954909019137376334) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 1153012773601722382) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715087) (lf 3473761) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221903) (lf 112162668904506) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262753983479822) (lf 1022435872601735188) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8389500973) (lf 7305631311597431685142) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893333) (lf 12483354682) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 1144001175226859550) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1022425978204897318) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 7010609512704666730528) (lf 7852564533) (lf 7852564533))) (node (node (lf 123156108132504) (lf 98964972421172) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228243487) (lf 9371864819434403758126) (lf 4228243487) (lf 4228243487)) (node (lf 123709890928845) (lf 6051171644292049518604) (lf 123709890928845) (lf 123709890928845)) (node (lf 3227907) (lf 7231970450385677025328) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p38715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47c4038521585ea0bf41e2521380e247c405e47eb8e4e1faa908c041008a1d4437582d69fb301140238fab1fb619c47ec520f8e4a1a8a906d0bd11593fb62f590b09f5f197402280471f5e1a3c3388feca4170a2c17552098cca4822488c911127a236a904c6c30d01481e4968908a40b172c2b952038e321a32408c93b102201c2900c33d1891472e03891cb043947fe483893d129147f60c18090a3f70bdc12b51f991d620ee49f883aa3ab06348ea4931928e24c43b351dd83f2477441f51f7a3e604cc8fac8ed1063250441851f3894616f28f8d1d9101d47be0898154a3db12146505115830a057a40dd115103547ae2e991e98a6202428f3c38723cb255c44ac93d1129478e49e89330ecd23be49d88eea3c3214c411c93f1045477e47791dd9276215a618c3f707fa30c28edd19b114947664a0881aa3af063c8eac10b0121474e3668750a3a312dc3d851cf821a02428e6ca6314ca02428e5c85d101d47263288204a38f16f4409c071102623c28e2c34f0735470e028831490bf24ec42f4a7994ea29e404851c1820602428dfd08d087d46f60c88090a3770cac8dcc72b062146de2a18453092146d6134821ca36745fc2f386f30a96152414c8295006946c6229844b0add46be37f83d70f9145163999144a35b1e5c39687eaa3571efc2048900a2fb1e3c8be51a98bf61f428d3c10b040546960f9863291cf24f447348df9206237a8d1c191050646860878090a33f22d4454519d912e466e4968912a2531efc2049128a3330c6c17651978f7e0cf420383a0a32b123c350519392a2227c8c8c7bd0fba1d7c1d0518fa17a250a8c6c7bf07e244a28c5c1cd03fd462689d86f2a30f251c47d51859286235e4a988d6a243197c8905183880645aa8c0c7850e321f6a8bfc6ed0ede179a8bec151071145ee242868ca2f30d242b7846d006945de39087e0a2eb0f5c8b9c31b088545c625a8090a113132c29e85f90bcd133610083c321120d242664847927e211a491c81300e1080637882a10546080246cc923128e236244ec8f71139249649286dca2df1c248b6c4d1229d45ae3dd87870fbd20164028944a2d31ddc405c80b12861f128b3c29d0de5134e26988e68fc31ef43f051658e3e1f828b1c7bb0dfe0f5c18d87c9088645864a28947115d457e39490fc92031e243ef4807900e24028aec12302cd456e3c487daa2b3068c1e151578b5a160a8a3c6ff228e1f6a8aac53f0a8200d28a9c70907d9454639087bd0f1210443ee514f8e521bca269c93d12ad133e26984cf006945363de87c3229722148a4c7bd0f0a1c643ee46918cbe1a428a3c8850f91451620c87eaa28709ec13a8682a283199c33582569243202c49086dca27f1b744a18953124113361a584d7099944f605581a5099b135401a44c9899a132401a512da25a255a89dc6690cd600d289cc7870fb5234e49688d2a26f066c0cf8034a26b1c5487e51338f7a1f72892c29d224944c6109825c910b448c4a84809901222123f1c7bd05161f8a897c437070944b649e8910a2570a3c1755121890a1a423f1c40106361f8c89082eaa2530cf41d051278a6e1602892c1a307891f6e3de87da8c0318043e8512392a6250a440c92d11014486440892d12b1447e12a873104b1204e49588128d2b112c24942fb80aa1a5417d8256a23b011413a820b0471446e0858204a233015413b82f704a9445e418911592822152889c121023e1dd2888c3430779443e2c485910ee944368868f6504e63dba886c26f04e23dea885c04303120242884c69b095e168234ec6670d3a1bca883c20b046d4416332866908f1440e7c784a11f29440613b827505a9145628a8451092143fe255850b092d43f614b86f2a1cf0a4c87350fb80820b3c27a80c68b4301542d04f5584e209b47aa50f980aa09e404850f7823a050a87ac1a9077243ce2f286f2a1e304740c48142a1df030c06290ed85261c54875c4cb0de5168612c80330929166e2d0859b0ee943a60c681faa1cf1cc418750e580ae12bc04850e38d7208e2870c04121b1437e3f38f70a1bb0b3406150db86ee0e6a86cc11d06da050a86bc0c3018a435638a82d4a1a70eb40d440c38082030a42ec94110b9433e13a90cea1a3063410150cf80aa082c12c48c5927e2312866c70b0fa5432e3de878908261f8a864c4b90121431e86387cb1286202c44f892f07421b643b350c78da21b4c3b383a1218b24cc49e88a28293046c0a450c3810a1752860c19d034200d285fc4d5092542f64a9889ea1771ef419e8789074e42743ee50b9a14e18ba271c4bf09c542de3de840d0e420a3c3f0909d0749425632e877f0df6425285ac38d088142ce1a18376a16316b431750af8cca1a02856c4cb0bcd42ae4ae84431167202445950a989661ec2853d08b11f142960a881c0a1471f2436983a0a14308cc33284750d0d427e3bd86ff07b21f1284cc53d0bcd424e3de909e91431ef484c880b1286424c450880512aa427e3ef87e10ea61b3c3e2509387461d64849509d92aa426e4a388a0a1331ef444f895107461d7c3ef509786760e8284ac21b0cf1424e1d286d30f8942463de872105161f7436e8955128e248a847c31b0e42100421f87dd211b22b4845c95312a142262f387730785421e2f5855e8403179c2a4854b006907fe0ff80850401421625f848509f9) (ReplayFast.packedGroup 6 0x254632f871d0f1a25424ddc6f7136b1ddc4d9c28f122710344894945a30e25124a8c2490d1d244e390889f8f76448a405c7770dee1f163dd87c48fbb199c91e42f78f221faa039c80b243e1cac4d387bb008e482448989bb00e60bdc51889d9051a0fdc5118789225222a445a895d22921f74537871f0cce1aec3c986a3246e291c35082f30a0a1a7217bc9a700e6202c90f8913008e482437b877705ee227c4a3c3fd07ee285a44fc9bb0f761bdc3bb87c51286254c44f8045008e452c7e289470d7641aa17bd21f13761eec3e2894312a6227c023920907de452c4a386670f260bda4a3c9bb1f5a276c9108a3280e7269c405921f122626ec023920900fe01f402080450102020c4a887910fd60fbc20e80731462288c4ec89bd2442227c4a988ad0c16473410189ca80e7202c4d3921f122625443c887eb083a0fbc4dd87bb00fe01f402080450dee1ddc039862b04061f144a1894512a6251c44f88af1366259c91089cb136926ce0208045139a26cc4e5c1f31eb2110c1558e1493770f5c1e689ce80e7269c405921f1226011c9049169139625443c887eb083a28844dd801b00fe01cc0af801f010629d43b882f70c16187430c8a670922290c52d848502a20fa478a4a758086011482e49bb8c1626ea510c60b144125463dd8047241228dc53a89df14520f3437b877712a1272e3dd8a0b1402272c37b8777079a27fc4a8d22f2441244e8b4880b134e011c9048043008a0a744899193135a25441a18375071640e44cd921f1c5e0ff48928403136538be3dd87770dee1f144a28947115e010402280471f8a38bc8a5843f20d60aac73a5039808a0d0c02183750716011c90483ef13361eec37b87770f8a452c4a28947115e10fc18b9237134125464d3880b22d2464c4d6829d1226011c9048a0b0dee1ddc4a88793141a40e44ff4951934e202c8b49193135a0a7448987bb008e482450587770dee1f144a1895312a201fc04089ff07360ff43d991490d7628328c9c7912289223e4478877925a21da8b4c80b00fe0d3c040839b134e0f5490f83ed22d10bde39586bb0d460bdc91b5169808601147eccfc11db20d5481a4f5983e63d6273ac6bb13b5202e4058e7512d5244e0208045078e0f5c7f389129ceb01cc04091410cce25dc8c98d8692270b6c4e5480b934e011c9048e751016244c3ec8073003a02049198255084248f47f58fd913ea27a44fb86f70eee0f348a54fd99fb20f345198249142d3f6639087bb1f5a1e2412487dd14de254437b91689227202c023920900e600740408255247a244c7d7c3fd08022792489c0730102007412a891313ea27dc4f186f70eee3f9c1e3914a92271eec02180451226283451283431fce1e241ba83c707b60e2c84789da92271c843c2914912b224b44898faf1fce0f1c7ec4faf941627fc1248fae9fcf010c02290b29fb345244ac892d12261e143908fad04923ebc4cd4fad94461ddc7ec480b901601cc040801d04aa48f402392091f5a1e443f58fdd8c42107a7d6c0730102007412a8045008e28a44fd8a7514fe108451b83f90cba1c743c682491fce3eb41e6828f0ce246348ed868e901726b44b580730e4e020400e8255247a011c904807d008601144bb897106860ddc1e383db066a1d4435489a113361ddc37b865d0f761c743c682490d1e202c4864e75934e011c9048073003a020412a923d1fba39d2915d08d08813f7603f834f01020e6c0398081003a09543bd83d51fba27d44f289f70dee40e61fe914a9fbb0f543bd84011fb20e348c98fdc9fb3288c51286f7229539d60398081003a095491e8047241201fc03e8e751fb21e443f581d90c16080a7ecc07f069e02041cd8073003a095451489fb14ea3f5e53f83f906720e3432e871d0f1a09247ec83850d52226434788b5122939d60398081003a095491e807f069e0e6c4d38e75207228a421089fb14fe0fe47eb50398f221fac20f86250c4e01cc041801f092a01fc1a780810736007412a922b13ca27dc4f889ed071a121481c522b87aa01fc1a7808107360f9c4bb838d1faa464e12489a0a12f0a3c8c647c78f761f1a79dc28f212d39d60398081003a095491e807f069e0e6c023920900fa006c00c8f3b066a464c3c887270fd61d4420d86a901ca43d473a89f513ca488c4e45193a32629d279dc0730102007412a807d00820064022829705b626b43c887eb08360eb4072896b1ceb25dc4d0838d04923d7479d922b1ce948f635d8793241d48ee15c86f2a47348dc11f831705d548de35d92358e4a1d428c9c07d01020cd402289fb13be0c6c10d8fb4a2471f148919192a46348c4821506ba0d619c483048dd925a2372919c40107ee27a2918c671207548be405889ea45b253c459843ea45706bc4b0514b8f76452c3e251f78ab647da499c58b0ee9153e3be86fb0cba1efc910833d113e228c4a9893d120a24cc33a87670aaa153c67f52238436488a90ec21b243948a61a687749faf09241c68fd6a44f25748a45225a33a486a911c6fb0cba1dfc1e98339071a19dc1ac8909921224b4447505d87d20dda82dd05d20b615f478e5221851a0f2c8c6521f80820114195829305ad48763bf865d0df60c6c14583d30cee0acc483893d10e9482e18d920aa4370ce41c68384a433220445250c5a18a1d9a43dc95310f5485e1308d84a3e3)) (q (ReplayFast.packedGroup 6 0x4a2e2258490a51317bc92791efa3de2532472c6f90b5a1df429b85eb08c6157c27088d311c91afe3cb86bf25121ec2493c8e9124d4a263968797095a12ec35052878a7615ba942c1ad1e45036e14f80db06214a0e13d8254a50306241cd527fa22649f61b08142a4f7119445580708d031b1c34052799262255293bc0a301c949d63d984bb0f6949ce09192718306057a937c283073549b6188831305360962935c267102149a60c48142a4cf028c0765265878e0f02931d113028546d637c91b4a4c308cc1b8525f8a7a17e423a856ea10f118c2d685370efa421a92ec7fd1049496e41d8800a4b317dc3e852578e221f4292ac0a301cd494e2e587b8a4a316ac3dc524f8bde493637e87c2a48b1c3423a90aea44f1c442fe87d0a427040c07552038e22180c3e851fb821a07f28f7c8070c5d42c62f690b0a3d739bc0da8e4ea3ab048c0af51cd8dfa17bc8a651b588c619d28d7c6f70f95236e46d917b91ce16028bcc10101d5451e1458906a1ff112c24a50f58ff62002877c34b22f1438e0f190f4a1b300e490950d78f76451a863c27f21c542ee3dd90c6a1471eec851508f80a24912194c329239940e63329038a10b14bc8f54f3b808243ba4a9c04121ad25063de908e8d031994340493f8f1645ea3f1c7210fc524f602b90fe9277102485d49398e36421249bc4e7244d24d63df8f3a925f012c8f7492d8cbe480a495c05523f524a614191d4924b00f48da491f8f7646ba48ec183073524063de89009237062486c43a58f7e0e9233ac65d0ce904c601d81308d1b197c3464223807a088a10fc03d043d088601e8220843b00f410e4467807e119a232c03f08c911a601f8468817300e405c40bb807202ea05ac039016902de01c80b6817b00e405e41578096055a0aac04b02a90566025815882a7012c0a94135807604d2069c04901a5035e02480d681ab012406a40d980920362126c04d0499093e026824e849701341254139807604e2235c03f08d5089601e822484a301341284137807604da099c03b0265122602784888917013c2454487809e121a246c04f09191f7e3de87de8d1f197c347481792a6205a486c9531219213e4a9884e802f24ac00b48bf925622fa436c92b10d921864958860903f24ac40f490392562472414c92b1051232e49588ca8fff24ec3ff48c99276246a45ec93b117921ae49d886a907f24ec41f4833927620ca45ac93b1191226645a8898912322d44484879916a21e2474c90311d1235648188d490a3240c4284907925a2492224c93d0891223649e888c91c724f447148c3927a241a455c8ab118523d645588f4919f22ac46748f791ee247a444c8f7111121be47b886e90c723dc43147fd92821ff245dc941117521264a088488ff724fc3fd4867927e219a3b3c9390ecd249e49b8766916f24d43b34817925e1d9a36ec9290db9205649386dc889322dc2244071902e01c2407c81500e1203640780709003203403840179002005a401c803002d1ffe3ff80168ffb1ff400b48a9915222d44ae9132a2cb1ef48b243a18f7e0e821d3c7bf074d0e8e3df83a28f871eec3e147cb8f761f2a3e4c7bb0f9119de32e86768cf3197433c50bf80ae42fa8c3c051230d44560299114a41f199c90751b780ae46da8ddc293237544c602a913085f709dc17d511f80aa447a8a1c66522851a5602b8694a2bb014c8ae524b8e3e44e228ac0570a29441e13a9106a1e3010c878510984f6442287bc04321ed43ee08490faa1c306248705249813a437212ac05504a9095e02a825684b3015412c425d80aa097224ac0570929126602b84988927015c249449180ae124224bc057092d096e02a825a846f011411b40c980820322062c0410189115e3348456828b010c0a241438086050a074c05101d103b602880ec8d4f199c3534149808605220b0c05302c1058e029816282cf014c0b3416580a60592075c05101d5039602880e481cf014407340c78082031a065c0410195051e021814682bf014c0af414b8086052a341c6650d051a1633286848d4b199c35246a38cce1a8a350c6670d4108d60228234847b011411e4239808a08e211dc045047511e6023847888ef011c23b447d808e11f223dc04708f511fe023847ea13f1eec84f46878cca1a1a8edc05123b529d60228a74a4131c0c904521f8e12487a8a0c05522814416023910491b3236436e4e17855a0aa470b524783e63e5a3fdc7fb002d491607280a5014f029c379524386fe3c2a920c4950cd2114c3ba523f8eea04b4056523d8dde0a8c1508775245f15142a38034815b1bbc05651f782ee00fc8fb40ad8dda02b489d52239f963fcc1bf8f069f773e2c81a843d2011141e283860b0a653eae1c6922304363eec3458faaa44f141c31c8532a3b7040c2849186a39b0a4c0818109061e433c16b50bf8a0a42fa8cac7690f61461e05380e6a2d3014402a830ea24b199434187b304fe39d2891c6c30f6141ae37d821b056541763ca87290cce1aec8ca50398cd61bbc11c82d69f5b12fc27f4f599d460b8c7f54681a1521a0279bc7950b861ed279ac18f04093c560c281830f693bf63b68e758f621ecc733c191073538be29e877494eb01e4012823894cf399c77e81b91e69296e79b8f03037239b2521ca9f03e62d22510c28d081244a44e5c8a9116a489a4ded08b1209) (q (ReplayFast.packedGroup 6 0x3af49e8827b1ebe08249cd8f9100d201bc9ea85691f26137405e881d1032217c492821f069e1174237806300b6050c87b811127a54f564108ebd055611bc03493d5016a025c0a2811d1e654f569e18f8d27920aac9de88211d7a4f4413d8f5f041211bc031805b00de207440c885f124a087c1a7845d028e044408e93d38ff6025c79953c3a7920aac9de88211d7a4f4413d8f5f04124e6c7c8856b08de01a4037849b028a052c018811d069e11dc799821d09b2025c42f93c2a7a3010c9cd8f9108de126c87280911f1e008c24e8f8d279f15ac0a253c3903a02e2410d3c905564e6c7c8806d00d220840068011016a207441993c3026120869e482ab27363e449e1806d00d201bc10e8863106e20849e6c131001602d29ddc06d00d2003400893baa7930aac9cd8f9100da01a4037849b1f2a440c2528f8d08964f242a6856b1d7a4f3440e80b5017a002c00684d9026611e441a866d10c2087a9e6d39b1f2212947c6856b1d7a1534237806d106604cc08881131df64f2e2cb8162a793440c7ca84a51f1a112c10b849b27814ef6155821709364efc7ca9103094a3e3422593bd278311ec23b870d0d054ef60818e65012a112c9cd8f91093615ac9de93c11d7a044c3368efb08f2165c28f928aa78f14942e18496a78b04740a253c386aa1ebc7ba53c180d201bc9de8011016a087c4318820a77f4e6c9ca8f90a77b4e6c7c8806d00d215342b58ebd277702d49928132a773045409953b780d201bc1718095049a02e49dad1d910d111be2378f912737129c9cd8f94a767027406253b188f21adc24953af80da01bc11093a302714eb6433885aa747218c41b446f88de4e549d153ab86fe082412753a9889643fc35c847aa74f025406a80b7274b476441253a38a16440a9d0c70f0de60af434153939d7a01b403484d909e2384404a8133264a02da237c5c9093611bc7c684a5093a3e547c785cd8d76125a237c085093611bc9c9853288df173401981851df6062c75e811303223dd4045806d08de4e8440e883302620d3c1aa82391ead4e862788e110b9a1364016808500d202dc04a80971cca3ccc9cfc1e101cd4e76098933302a9173624d85c92516440c0c28efb03163af408981911eea01b4034806f0b9a13642788e110ba211ec336867d1eae0d540988835103e218405b800d0441173604285330b9a11da9cdc7491f2d4e6604a80d6a72f15a40a253958f523e5a9c9c6551f2d4e4608c819902aa20fc425538f8b1e12429c6c097016a4e2e0cc884710314e2604d80fd01cd464684590bd23214e1e45788ad2136422c8c853858f7e4e049c1c907114a25648c853818eb61d8c9bfd13326fb42741d0537b813e0424062537984fa08e29bbc27f046d4dd619c9373871a0d629b8c7790bda1f1a9b7c10b21a145c60239170a6db19f423f536b923e463c910536997920f5c6325367a2aa15ca9b2d0c512694d8e8ff8674a6c31d7c1d0535f8232054a9aec09901a93b2601d803f007a3b229adc721051e227a9accde91b021a2c6f853578ab204ca9aac863101d4d4e40788f70d694d4637f87790f894d3e0968034a1ff12a487f534d841208729a5c2c3046d4d261e483d3155145363bb914c97830f5c1e683d517814d1e0f993458fc24d0e4ad88070c654d061a192ad87864ab41df533f8dfe1f2299ec18b02954cee14b83c0a673041406553378302059299ac131266720c441e533181fa032a997c72122654cb60dc8e64a65722341ad532987ba0d0c3e986e507854c861fd9320a64f09b449152f78df24bda992c81f10690e8e19d83c907454c8e14e83c4a63f248c98f532182a21e3c989531f91e216e298ec71307be1f4a98dc40326214c6637e87c8a62f048c0b0531587fe458a989c38d06720e1a176c3ff05160bb2988c95b129a1f843ef86cf0ea61f0a987c1f321494c3638987d2891f1cbc3cd848f0d414c2e2098900a61310548bb5307879e24d2982c7790f8d4c0e3548676a6030a4c16c52ff85260c4297ec2930de54bee10d8358a5f31e442e587b0a5ef118c33c52f584660dda979c343247a444285ac3d521694bc61d88774899f133c37952ef91321d9a36ec0d1097e0bc440486dca5db1f0c44287dea5d748f41e152e9817e0b6296dc77b0dfe4b6a973c71f21954b960a884850b0d4b8e0bf815ea5c308cc34152df84920baa96ed12d12a146768ce8384a5b70f643e551478e46451a96cc77b0f8d4b5e14683d1232d0bb6068872305d9205e40b8942a5ab204441352d381a21c8c7d64927924e160a968c1510f1e455e29b9156a59f1bc416c52cd830a0592448c8910ecd46260d381a507724622965c31b087d4b26236856ea58f0d0c1b952c58302057a95bc71f22ca4adc7d652c390622032960c2330e1e1a1a95fc7350de54af63c385ad25771f7c8538630a5730eb421150ef8a7a42242fc81a721dd4ade0db8632a56b0d0c3ba52b38ef216b4958c7c7255f251431852ad853a109a955c6f70eee1f0a954c0a501d94a9e14b9110a51b1e4c94652a58ef21e1c2d692990c614a8e35c9244a543100c8b2529f8eea4a762278476a5371bfc1eb87c489a7134c2c1529991f623e4402908b252f1f0c36787daa51b1ae435086a50dbe1cc48a1d143251a095294ac53d0add4a4e44287c4a5231cc4350528f841e08d2946c20b0d05) (ReplayFast.packedGroup 6 0x3e2c1f483a9157e1dd429d85411592059ca1448fd8e0a180c56988fd0c422a2247ec60315a61fb43e88abf0c3217a43a98ac902a217ec56385ad22ae239c47e862e8c07507c566877f157a180c56887f50e0a1f4c95183e122862a8aa0fc60315a21c2ca0f8abd0f022b1c8d48603286b1fd4568541f8c062b4438592a322862a8c1f087f521994a8e3018ad10ea61fd43e983dd15820fdc3ef514392aa426c3018ad10fea1d643e983c707ba2b041fb828d0741180e30187770ef617bc5668abd2286255440287030d861a0c119891f1545450e3bb8acd23022b3c35c870322861f72301cac30c062554a0f8ad10ef21ddc5638acd25464604567541f8fea489c56146039586426ca1d8ac7286a2b449018603157a1dfc566941f0f524912301c7110c0650daa1dd09b15861de43c08ad1157a1c442fe94378fae50dc1ee83e1158250e61468aa2a86f1d643eb83c707ba2b041fb83a0a86b1ddc566943388ea4822a18c3dd0bf61f5aa17c5fb158d428638a90a0a85b135423c542b88264292a14c1511e09509e3b68370a84b19f42b95423831e47eaa10d08b22651b1e38684f9215e042436486c70121507e92f8acca83b2a8c14b911128370f0c0d18426937b26f433b4bf797ee10245f754198ef60f3c3e2541783464222a0ac68b2105504e23a8574a8230f343e4540f8a861dd2970c70f25c150362f687790f85502e4a88249122a22641c454098d9a01cc04854078cae07f22c5c58b08ed50163d18774a807444c9f7540185d2092a9ffc35504394ff60c187a727f7058c9fcc127024a1dd29fbc09b01fa030c062938901ca131c39a93be905b121c467882ca7eb156c9f9c11302694fc61a482a107854fbe0c38144a7db1a2c1264005800a02da438c68b049a123446788708cf720ec4338153049606ac16f80e489df19ec2778478a7d703dc01c804b02264fa640693e7906204ca9f2c7410e6e1bca9f1c36d028d086610c8468a7c3233c42253df810a03129eec80f11120c929edc40107e60fe46195393a726216a8e8c4b923a14f660a9801104954f5e0c68204a7ab12bc24b53d18ed615c29e3c08904094efe38a92fca76f048c88a53b5894220429d7c6e30de20b529cdc4e909ea1bca9cac26b007a012c0b78922a20705dc089857d02ad20863c9877488df158c3ba405b80b63da4087805b1ed211bc7c684a50e9a3e52237c05b1ed21d34023805b1ed211bc24d910300ae112c048827d272a13bc410868308f52086881939509b2016c7b4849b008e11bc02b809104fa3d5c13b8f5f04120a0c7ba88211c223e549cd8f9100da01a4037854d0ad63af41aa93af02721aac417883510ce207c12680b705be024c04a8e652743143c074539580b63da424d804708de015c048827d1eae09dc7af820905063dd4225939b1f2211dc23c854d0ad619b475e8355275d22de8cd88b6a727219c126405ba7363e4402d8e11272a20869cd8f91093635347ca9103094a3e3408484f1089611e4410850d0a0a4e840654821889611dc94585bf0a65016e9cd8f9108de126c02d93bf1f2a440c2528f8d089611dc2c7858b8baa146c248451f8cfa11ea02dc82100b63d5c022846f0936147c011858b050202449c981031cc94e4e24d8111006215349da8f8f093a3e3433e939308f14ed62a0849b1a9a4ed49db53bb82521dd29dbc281005e00c424a86970d721dd41a382388b17126c7ca9103094a3e349da850b2515147e2a6882100b63d5c18b939b1f22126c2c58f95220612947c6851f04ea4edc732850f25161a542ca920ea76f3d7c7ca84a51f1a440c4108ebd08de01b4034849b012a4ed4171928b09f6035c413816310663bec33fc1130265147e8818f95094a3e342258057008a11bc24d8d4d0122147c23c867f276a43fc945872f0a0a1bcc1068793006a1a8c06d8254a76b4e6c2c78f908a3f040c7328ebd27363e4424d851f27264a2c08985971df5162e02d8f5705024e6c7c88d4d0b163e3c24e8f8d0ac619f43d18775041e4f5c11c458ba7363e443d1805b1eae20849cd8f91093635349e8834f27aa3e349da858b27b21dd22c5c0570ee6162c35c9240a76b016c7ab828108de011487281031cca4ed42a688211d7a4e6c7c8849b1a9a4f1c11b86890d360a9c7af93d90eea15847c984dd27764eda9ecc05b1eae4f5e1b1835f1efe10dc7ba53d580ae0a042a68ebd008a4e6c7c8806d00d235342b1867d08961dd409c820f106a08dc01a881f054e024c05a53d180b63d5c140939b1f2235349e88f8d0ac619f43ba93d3841e08e29e8c05b1eae0a04237804521ca15344108ebd020639949da8239046a0a9c04a939b1f2211bc0368069093602d440e88191066208c09981131df6165c0b081ab01aa13ec35c8496a76b025402d8f5727363e44034806f0936353401982070416083c7af877505c615842c58f93092a137434480b7276a0932410c05b1eae01149cd8f9108de126c6a688210ad615947c684a5093a3e547c7828100ae02449e3869722261dd49e4c367028520869cd8f9108de35344108f8d094a3e543d193c3a22605129dec64b0ba9208602d8f5727363e44237849b1a9a20847bf836f028e00c423d84770cfa440c88985950baa146c945482180b63d5c23784371eea0db40a5445d84ea095202dd3c31f1a4f2415593bd1042)))) (q (q (ReplayFast.packedGroup 6 0x47404e913aa8eb021c0858105207151ce0438204a67b15a499e520d87e2488490684428b43012c2d08e4e9027204c2da53fd8dbe1b94188469f8b72232c47845a199d2013c0268ea91cfe168434d869f0f621ecc2cb93fca8d71c3c85745a1809a39fc0278ea919d251ac12c802f0426167c2d08162a79706149e5546b809e3aa4047808b28d63aac2cb84950062058aa35c04d1cfe09e413d9250a8c3046c0a145a7917e23c22cfc59f0b4e1dd22d0c08d01161682a2ec27904b1514608d817f02c5513634d869f0f6151261058234a88b0ba47e5543586920a841de541b8d0e0a0485750efa11217e400f83430ee643bc2368575031643da979c7a10ee94bae3a3873f0de547be0858f348ebf0f549b84601a86a2b4c3008ac90ebe0d0c2cd8acf0f0a1c644b6896b0f2a48f455f83fd2266255440291ef28364bca8f7c75f07ba5134568459b8f2a166a4dec02f04711d7e55e92eb286a2b4c3008ac90a82514456689bd1546086c3af8ad10e0a1f4c1e39185159e4604a228956a30b1f7491b827728911d7e37d821b0f2a150484f83d9129625244a19207111a422c33b91810d522b3c392905d0d422b142c7871f0f7251dc1c5875f06b126f63008ac90f2a4baca1a8ad30a821c2498e8ad10dee47bc56786670e4a417435d86a121fa2b144de8481097a1c7c1e384fd230a1f128f7d2eb263a2b44a1a8ad323022554402941c937b1c2414b860115921e54975943515a6150498e8ad10dee47bc3d886a90d761d3456782d52302085c4de51ef8b56170c2e28ac7159617b48f7940ca8a31e5438194318d864492981c217260550761ea880aa5d750d456986011592507456392eb157a1fd43fc8ad115960f549b8894321164604567905d158a45942019454a5d75074563943515a6180456483430fea2b443ca87f9159617b49758aa3123e250c8459181159e166e33387250d76166c35052eb8c022b243ca8343286a25ac4b683db25e65174975541da8a25074568870528615076a1a8ad30c022b24a2883430f362b3c8c08955100a1504a26929b283951760f184268f37199c3cd8db0a8a32af43008ac90fea1fe45688acb28a2515630d8a88a8a350d456981f308062afc985908d2169510e414884ca86b1804a35542f8e0a37ce1ee87d29b6314ec3ba4601a8a22a24300862115a51806a399451151215043c3943528c22b2c3ed8955100a51741e3860115a2493c9b88ac3282e2b1a300d4350e0a1f443008537285d1806a1a870528c22b2c3e885fb158e16b43c39461159651cc3ed9451151250d44aa880528ba0f7455e94550f0e51cca308acb0fb6255c2a09451151250d44aa880528ba0f7455e83df15461c141e3888d0f7a18048f183591b6237cc3d794428c0350d43c39461159651cc3ed945115122554402945d07ba180455e545da8ba2b4438287d2a8bb068ca2e9474a8c351443068a88a8bb517414b9460a8bb0f0c1a1945ca8ef4a4c3ed54358f0e51cca288a890fb6255c4aa88050c1a50d456587870f7a15040d187f515a2493c3e187c715861b4437f83c721122a8c56382970a6e0f0c19b91e2a86b2b2c4b5896d0bd2068c26683c7286a51d62a0924f26e22b0c8448ac6a8e75144544862115a61c7c30f8ac4a8a351cca28860b0c122b4c38f8ac4a8a351cca208ad10c162b4c3c387db28a21bf42948ac2a8a32554402854128a124fe32f893ea8e751d40d5857928e618a4569947b15a251e44a1908b28ed51eea3a81ab0af251cc31484d10e522b4c565896b12da1c148d48ac70356100c0f981ff1f2e356495e91890de617a4100547989a21ca456581ab0a82493c561870703fe07cc94d8d5921fa2a8aa3bd30b157d51d60d5857928e618a4268872915a61e1c565896b12da100c0f981ff0fbe2554402947528ee2b0c383918921122b1c95e85e9040245fc37954778a8251daa3ac54128ea2b0ca3bd24f286951d66a684d10e52150489a8aa3253650d2a39c7f10c3a2b143938acb035615e455f947302ce0594018802f011a022c0c0849104aa07cc1fd94750fd21a9c56784851f4151d68d68f8f090a2b3aa39cabf02a22b2c0d59456a8e307fc782546f8ee6175c2f18201078951b60178254a8d7186456454698fda489aa33c4ab092d51963058ad2a8c7060c0b2546187ae2a8aa2fc8050f8951761ea8abca8b7178c2665459897e13f2a28c7c30f8a25541ea94511579515e0ff81f31e0951561c68abea8a709f419a545186862014a26896d12d617a426681a30fb2150494d8aa3289f0a5c21383bca89b15041ed929b1545512ea208ad0a893043c19a5447a2661b5c1d05445911a4dd455f5443842e086c3418acca88317dca204891a6ea0ce4448490b8cea138446ac8d5121542a623f84b5215151063fb87050fa150fe140823ca86f49a43da460186722afa2a0c541159650dc56687770efa2b4456387f70e0a1802a1ec76b0a7e1ec4a1dc4b508f150dea1b8ad10e16150456592590a821fdc56554378a822b2c3bc877b158e2af42e585f3283f14f43018570a5471e4c35c87b691fb1214925895911ba13f2301c7f90e061b0c341836d0f7115063018ad30fe223f4568877b157a1ddc5668779158e180c56986210cca1e443158a8903fe07cc8ab8aa30a820bda8abc70f0466450e36186828a832a2456882a707ae) (q (ReplayFast.packedGroup 6 0x227442154e782d65444a73556789660242ab2c09501e20352ab1c3051ff95586361955f8e061d42aaed3f902c1556e0c890f8a81703dc0798e1b28163a0217bc7f105ed4fde0f093f6aab3044c88b5557813603f4062555585024392aa8d1d911765542aa9c9c7138a0242aa8c4dd08ca003c05b554f84ca09847f9836d1f61254e04e8952a76b013c9da554d8036008c048554b80320084048554986be1dd29dbc1dd276d4f368ec93ccaa8f137405b538f896e142c9c755458f2a1e4c24a5543809e111c93d554186be08e2a9fc14706c21dd2a9ec72f0d4554ee2ca879321fd54e61b59268a77305cc9dc553786d643c2050c09f01421bcaa9ac4b72a6706142c985d4aa6319f423c451f896a147aa97c2e901a5512613a9448aa5b06e417180d2aa57021c04780c7005a11daa94c1b926b94fa601d93e8aa4f073c9fb527783be49da9e7c11d279d549607e80c28a27010408280908a13142428986f2aa4722ec463493587920fcc49a55218f120ff41c691bf22650bfe227847c85eb0bd417f86f2a62f077498b551f8afa0552a8ec11506aa04c205cc2ab0171477e0fc91df0b69546e01e81710096129c993551982da04640d691dd02a547d609991f50b69145e28b9186a72f062c9cb55178a321242861c08921855456130820904411a0e143827f0d05544e29d85c30ae554469998132aa1f14cc38384f8aa1b029417a80e8a22f07e488b8132aa1712a428c928aa193043c864550985f2095c01580e8aa0f00fc2518922aa0b12c4276856d08ed540e04c80d2aa032a84547840d151153fe16a82db020e0312a7ec6ef0cca19aca7880c5010e041c11c82d4a9f715f468f54f9886a10bc6c654f781ee02f2a7ac0a3227553c637794f0864f1c4c19394f38fea1f4aa78c2db26f20b62a77c56929b153b667681771aa553ae1a98175026153a60b594e78226054aa69c6711ac5485ea6992171add33fe0bd817319fd539607e809b01c9538e022804105b5536e37787710cca19ac16c82d528f2536aa70c0f729bf025c05a54dda9ba368c21d8d88a9bb10e421e8d8ca6f319943359378a78f02349e354db86e608e2a6cc17f02360512a6bcd471a9610dc6a254d589e60312a69c26d04ce356a9aad3550449534601f803d1acd472e10491caa79b20c49e654cf807600fc67e54cd804201d406254cb86da521aa64c04d00923352a63c09b01d15316a628d9904c63612a62c27104ce35ca562c4ad1589530e08a91f6a98305b40b98d1b28c233fa193c3270fee1c4c92c8326a8eb01f4a3a414b830e052aa5fc15523f216d2a5ec7690f6551860bf94609037206c0fc54878cca19aca4354bb80520312675cd2d1a4e0d5467554b98a1e124aa5bc6711a9d52d60b68154a96710840f654b1809e012c68c54af8ed21dbc33386690b5252b62858492a95719943358281047152a66f3855b1be952766a7855b1aa5502e0f592258a224e22882c6650cd211ec901910494cf1994334856708f50c9e38983e107be0c9ca4e87cd14cd2b3e47b880e958b199c334858f0929299e1e3866729561aa436586cd2816299c18b82c706660cac9128ac515ca2b5455e833d07e22544147890f21360e82562d2250ed21dbc3b886670cd252a44b58acf157e25b4a52838d07e23c546ee841f084218942ed84951592189c0f58ac5247e12140c48da8a9530cec3b4828f07e60e8445290bd233622b4a54947f0f6952a66ee841f084218942ed862703d207aca5491d30e3a2bcc49f8aeea9531da43b787710cce26844d194a9031648faa3fc38b087d48963338ac115ae2c2c57591d38f1a0fe44a882492449299e332866b0d9a08e436587690dce1dbc37786670cd20b5c02084f302120314a45847923a60084014809d0136520404892690f5e3c542b98259061e187c30b841f0c3a142ca3f8aff16062a3c23181f314cd51fea3f8afd16862c7c59c83f108c6416aa05c6cd0d961aa437386ef0cca199c335899b16122d34571833b295a40e42798109018a522c04d825915ee0c3c3c683f10c3e185c566940b1536054459e54ad8cca199c5a6832b159a0a3c1f983a1114a466c4a88af6a9571da437387b3293e39d2a54c9a113460242a53c97112e60242a52c96b12da0242a51c4ed294312c423c549f86620a1c3a8549d8e26526e3fa87d0a9330dfc68454978dda1dbca4ac5e728f3010ca3c54939ade340c1aa8daea92306240a5446b80e222ac235548f823a179a854c4f10add0c9e85487f5064d52366d7843d1b3151ee6af86711b4d36b66aa8dad087a365a193d47b064e51faa44c19101220a0ca495483849235eaa3fc3f71bb9474e3b4947f1e6a1ed2193c3e10dde1994335871323a65234193948ea3a71f641ef8421058e520c38986e70dde199c335948901c60c3c8e98258a9131f641ef8422a907523438987d107c217f4a449491064f1bbc3899483064e524e13f82d6a9231994377866b291f08e419582d6a9135224a45548d8fb20f7c210548b821214caa44c3e10ed20234047839b24e952160d09484a90f09fc11c5485833a44eaa41c7690f6a1ecc04382851e6a52066ac8db3087a3672a3fd47527ad51f61958750a8f70f7c58350a98e262d2c3f687d10ed21fb43328b450cce2d1c33494690c3218742fd8b1721522cec24c8b251662118c2428ddea8f3) (ReplayFast.packedGroup 6 0x3bcadb8e8101e63d9c32381d303f956de0f39224ab6b03bc07b80f11ece3a040e795b38a22039aad8c4ab2a2d567e2d1959285bb558c803825120065664765811100623c1c16e8fff0ab6567c2bc857d2b57564c800559f894e13aa16ecf0704a2400cacc8ecb022256ac16e8f672b3e04cc417883b2b4e24baacfc4b10ab24014018959eab5f248cad6c8f10b7556ae01885790afa4004254959085bb0b74ab1900704a2400cacc8ecb200212a42538111006213acabb855909da401216ecf0704a2400cacc8ecb022200c416e9103107a20c40998559200a12c4acfc4ed2aed0b767659563200e566412890031e0e012cacf82dd1c3656a601490faaaff1e4c35042dd805e558c803957b1e0e094480195991d960b7412a957f01e23a04ac28305031a3ff41be8ff2aaff012cacf84a700760304088802910024fa4462883b0ab21234497900509f606acad4957e85bb0b74ac2557b8d121a2cabd55a98372176c79e559f894e00ec060811100620224077810501fe4ed49f48e1b1d022074abb8095284b136405b50fb89e2031232ac92310b207e2128c2510caa4002733c47709b213c49d38e1a8cab00c49c74251ab32558c8038ecb00760304088804f094212dc1288f07030a5534077892327d220d42a6959f2a6909460148ecb2afa3d9c25b95992ac6401c06081110046006c0178d8d2b4e399c07780f7284a03cc0488e1b02a63a040c88843107a3fcc437883102620d3c1aa8fb121f608d415e8509298e0b7c32a830704a1195625b939b0a6619543a84e67aafa3d9cad38ecb2ac6401c250804f2b3200ec0608e66ab4f06acad354d582125352ad3c0292af23a04ad2c5112b47040c07342519f961a2c12855a18f3e4fe2733c801107604440a9804f0182558c80384a12b323b2c01d8923106a0444098834f071a399c7f9559faafa5664765811102620d3c48e86411f7556760dc8198ab374ed4413935cab333b2c0b5817702ea3c1c80195991fe555f625b957cab333634ac042dd830206349114219907223d410c42d385a61b9416e559790421252ac6d38f200555f60c7810d2a99558e3a49008a6cf00a4011801b005e4d9aaa7c7a50ee950960a68023003600bc07780910322063c7f992231ece0df412a80f32ac523b69f0848a818303047f98273200e09947e5825f005e36344769599222523b60608ff304ca3f2c12f802f04b203047f9826b1f6209cc803802f04be23b435c8238a7bf063c28948ed81820d1c1b940c191da401c1368fb1005e097ca12823504721c3c1338fcb04aa0a4c16c80c1248a00a49ef839aa84b097c01788ed200e099c7e582590046006c01480c122aa36341a3882091db008c00d802f005203048aa825f1b1a563476588ed200256247e582611f6250943d29548a84b1ebca12823891db55f478387af200615f43d7900301821534037806b022213ae2dc93e711d908662be85b8818355f478380310182400410c834f068e13acaa78ecb06ee147c7ff95970f5e400aaa7c4eb04320d1c12f802f1b1a0484aa787751f96566634c8258ab2f15f4037806b27ea156c41c959591ea16e2275c0c104be00bc80384eb04ce3f2c3c982588433030412f802f0432401c13682671f623f2c11c928d04b1086606090012afa3c1c037825f005e00c46c687af200615f410c866d251a09647e582611f62147c7ff84472b1a3b2c2ad84691172231441d848b048a440aac6c7a522251a5e2d385b4843355f4783825f005e00c46c682391f6209847e582590d121a648898ecb2b1a111c037857d0916231c41888bb0431151e245952308d113ae12f900704ce3f2c12c911f0d41030612f802f0d2e401c1338fcb04b21e4c12a826d1f6213ac6c691130a8e08d411c95870e1e0a4c254957505b20304aa645479d96097c0178697200e099c7e582590f2609541368fb109d636341a795490a8e04acaca8f3cab07560c8015595895655f4783806b00ce097c08880312a9a124427d80df1d0254a4413883302611a5eabe8f0700de01ac12f801b005e00c46c687a5095e1ebcac4911320063f2c76582611f62147c7ff855b2b2a1ae48639541069e4fd44178839104623d434b85b8ab2b400cabe8f0700de01ac03380290046006c01780311b1a124c24a84fb0af248bc2dc87750a3223ac0948e8110465652275c4eb0f564022ac4c69b04b113ae1cc825f005e401c13682671f623f2c11a82392b0e096412a870f052613acaba4697aafa3c1c03380311b1a15e4ac484910d2e13eca8b87751d0204acacad5291e7913ae16c84eb0d39564e25595918a16124210cc06f00d64fd42ad8218ab1f55bc70d558d9ffe562e25a847aab1312bc24a5587846a51ac11c55838f5a4022abec25f2b063fcc0c1957d07355616011801b0962473aac1c273200e363412f802f04ca3f2cac28258ab031e9c9fc557daafa049c6c695831f960984ac08fb0ab07560c803957d1b1a561634c93f8aac7558c7405583aafa049c6c6826d04e63ec47f995818f265522abec25f005e55f480382672af555f66c6957d27f155fe0738e80aafb046c09287a506e555ee12c8fcaaaf306cc0d78f0702463cf2abbc54d0ab611dc7ff5575889612a423b557389e214caab8c4b30ba955be04b80b6aadb05b40d691dd02a955ae1438090aad3063c07f8202aa23))) (q (ReplayFast.packedGroup 6 0x124a87dc10921f556061a28034aafb112c9c7557b806608da22ec20b08b955e62259504aac71444aa2c1030a6554f639484c72a231c1c37954e7834a00d28e7c181239d1a5e34b8464a857040484744e1897e1382a05c76b0f69488e25584928627061c0fd430b86261bac185500192ba1f827f9c4f5013a45fc0504fcb9296481c33c4fb18cd2199423d4ecba14e18d2733d30b285621444ad489d805a00c42a481a90bcd226e04e80c290e32cc42f88b16906f0a3c49d46a58e4a1a8233fc1cd0bcd09460cc8847105d04f608994e6824f05ac33f4121a3b255ba060c0c1200204f47838121011e00c46c6954527f1030609e8f07024a049c6c680c1093e128412840c1827a3c1c08d8ecb0076030402786a5024221c47e582751f6209e47f981231e7a547441a89232b723d9c0e988368c1f039c0b2860f040521c60908087005221c474095b3027a079c7834871827a3c1c438889b01e6074c7b3489b835604f478381231e7a026402786a502363b2c01d80c11022209ca9781e91ff921c609e8f0702463cf404c804f0d4a046c765803b0182044441b8f672af203ccab148379cce0482352c13d1e0e046c7658d8d02ee05d480195811fe519ee07380e509f60b7c438413d9b1a04f40b5816f02e23b2c7f982dd20050e561ca951102a504f6abd9003027a1e7c804413daa7a3fcc090814d010e030408880291b1a04f413d82811f96488c7d89113025608247658f3d06aa0e5444d883b0cf6054c0dc8e80827b00c409e957b2b1904f6803953d1fe604f42bc8121011e022cabd9003010e03040888d8d2002128435282751f62444c3d98ecb0c820d542ea854d026a20d441b9395113a0e541be8ffd040a502c7b346a5a0021a948038fcb0d1654f40a6922315f154f6abd9582a7771244a9e8494825704ac9dd557b827a15e4090808f006215f4ac89000a84b0254a1255678cb6081209ec13d1ece559c32d9008aacf0484a39c08b28e5509607880b6a73f0af43794fff802a087a733c08b010e07ea09ec13d1e7a04747658129025605b40258121010e023c08880290062569ca5a883d1082476441881330a9a399ca128fff08ee13642788e1b01ee02dc04a939f1d01509601d8121010e023c060855b0aba400c802864b0a6613cc3668e1b200e03dc25289229ccf05b4088883d106204cc2a688412b4e00ec0258121011e03040188d8d09f6144474080f31cce248c7ff84a3094a09468019405200d04f60b68111035a52d4421884110de232ca128e81027a01a412884fb0a1e4004243800f272109460908087018200a407482df28163ff42198ff304f209fc7e58fb107060576104824a82b74e6c062413d809605b408881ad296a2104a128e81107a4764090808f018200c4ab6813d1ffe00fc491849d094a4004803850f0d7a124a09ec62b0242021c04785110a661364278958e824303040ad811d0236047c0908f3d1e0e05747b381ad02da094474080f3013204f480195672af640049c881091c3600e46c68579280a18fc80390c3276a15ac2b4881d1ffe551c802557b82ba3d9c0ad811d1e7a55ec1288e8102363c1c090811f00623634a1285792b2d509604c816d035a4e4209ed57b02ba3d9c1288e8101e6056c08d8f0702da047479e81ad009603040888031027a4004abe90052a0a3ffc01f84a32a0e20044208823284955f6079816d035a0444018862d03f255b442985791046124427d935c827b05747b382511d0203cc0ad811b1e0e05b408e8f3d035a012c06081112a3e127c42089232a0e00e47ff8e1b021204f2abdc15d1ece094474080f302b6046c783816d023a3cf40d6804b0182044425584b7096240048018fff2a3e541c420425182b63634081813d1ffe559c801957b1c3655f441e88bb2b0a4004223955709461364279825108c956160818029006212ac28795570926531c2748731277e030aabec15b0206559c801811b1e0e05747b3816d023a3cf40d6811100620554a8f85792b624002abdc15b2ace400c09e8fff02363c1c0ae8f6702da047479e81ad00960304088803101ee541c42081552a3e15e4ad555678046006c0c584b7012104f60ad811b1e0e05747b3816d023a3cf40d68029006254142589567200a5534801813d0c5a11dc87d84d91c36206e07b8097103602daab3c0230036062cab35577895a0242ab1c801108e0662a12d35d02aa13ec2bc849085bb1e9c88942518aae40120aec15b030e046c78381110046006c017957d021a561480180911ffe05c424d84b90956401c800857d088e094445c815d0aae401432881fd0356547c42088cb2af5094601788c52af505760ad8121023e00bc6c684690cda19c47d88239027e1dd43ca8b2e82b73b2c16e81231e7a56d4ab1900704a2400c253959900760304088803102b6386c04b95a90962057440693e923b25094abb415d8046006c018804f00924004740850f020612440ae8090ab5356d416e9563200e094480184a72b323b2c060811100623ffc2ad93e9009e567c800415b9d960b74ada9563200e094480184a72b32030408880290046006c08495a91ffe156c9f4804f0092400474084ab0a1e02440ad80e6ab530424ad455b581de0b74011801b2b6a02440c08f672b7303cc07b8e812b6e386aadac08d2b6955eeabd848aab6b00a416e95b51c36) (q (ReplayFast.packedGroup 6 0x5a76b398b06ad3710848225677a2c259daafdc17f2bf55a661fe8af4ad2f0ff42008bf090b710049974341ad2e2aca176c31b05d90cfe1a0833f0ff6216c10e56879dca42042ad9076a6d35a1c9b45681ad022d22b4bc3d716915a560d19602ad271c7c89946d58f7a1b52b3fd5d92bcd59063df909b2cfd3d468bf96410bcd3ca67d28f29035a3d42600c72118015a465a492ab16895a3e39590ec8ecf0f4c4a046d991461b6236ac6d50ece478c8cf86d992ae511a36ac6d90da92fe62008bf898031c7c60051678e56459ab46d0532096156c76c568b8dfe0f5c94955e58e565792b44c3f318215a1e1e683cb17c15a160d381a522751cce39990ecad070f24570568187aa2b82b3fd65d126159f61fa83a0874b0fd41d256418a92152cb2086f2acf7020c023804100fa543ab3cc453092159de1eb92caaceb12c423f5335822605ac99a525ba4b60552b39c3cb156559c60c78202a5fb1c4c19392fcacdf12cc23f566d808e0114343566b83e60fec220566980ea00d2b33c5f1163d483e11f920ea5970fe49654f478e56109a79ecf311e7a10f47a3566587aa2ba2b31c057245e167c09640c981420322b25c33d0ef2592ab30d5810ee9597e3bc87bb0a6e58c2b2ec6d90ec60e82b25c5372c950f061e283c106860fb2b2dc67108cd59667c983ad1f0d595e23184e0acab109c9535653853a105c1e056518686580a177c04d00920bbab27d18f253559361b483e6ac971e3c85d46a780aa015c35356498de20b5a125c24b10db21b4420564781f64f728f0d1e103f1591608a8130a66b4cd40a956318cbe58c2b21c86f100548a601880332451590614f829b006943163df833d24421e3c862563f87e60a3c1d2563d8ab63e8ab1dc65f0e36241ab1cc73509a21bcab1bc1cb03f558d621b843d1f1158ce306889cac631e2c8f1562f90c6200ab16c6e30de20b6ab15c04500820b4ab14c3cb1571589e21d842d1f2543ae38390eaac4b5854114913d2311588e08380c6ac431c04483561f83124f12b0ec29706860f6c1e152a787b64a9ab0dc29d07813b6e2ae8edaa647106499156198cbe1e3412495d0ac2f4dd457e4ff5a0563fd421d8f74ac2b53fc04e82daac27041c065447b896611ea351c7930d4511362268476ac23105caff560f95d20f4c55d560d835a3db2b05c18b028d5826084889aac0f1dcc1d885e6ac0b2db41fc8b7e97e72fcc1fc83fb16d52fce5be83ff17e5506e343941b0469580e14e84170789580604e80c8912f0e141758881112d30be61783f707e230fa617cc5f07fa30baaffc29d222157f693380ed014a0f0aafdc11b02c157e6a31816502fe0dcaafbc6a9042e57c2afac789211642f489986d7231957ce2658707231157c637b87770ced57be2689188abdb132c89a51978f8a463c8cb506b87a60c6c145906aabd70f4c55755e9879a0a3c405918f2319579e1e687c5128642f41fb8789231a1b5c94955df92861b5caef5239a4721f72af2c2930e121bcaaf1c7c52b532214985515f8e1213448af555990f2253a949d293226547a629791e8a60f50648c793068dbb1c8c36e54098d96502234bc4a30d2d550e0b6955889d705dc275553f893a550a1cac16f0729536e0c4953e9043199c410543d8dc2536a88bc173222d158e2b1943c8b1712ac2c552b38bda4aca920c0572481431e02290c691531e2445445a7893e169aab6c4a72b51554608c956caa5b03dcaa854fd813254b2a2dc6e129f94fae0b693eaa5c7046c97148fd8e3e23f29c0c5d728b51b5636a9380a0731b8481c55e1867a5782acbc1752b2d473e02991ceaa3b05d4a8e4ff389e63fca05cc0f90171547e0b8951e913b135444e54c182f65302a84c1012a11527e384949ea7ff05cc09953a781e24e9a9fac17127e94fb613393eca75309ac9ff52f9896a4ea23f9c7f325f111263308448ab931444ae455ab850256aa277c4b909dd1436257850ca6cf04fc9b3554184fe5502a9ac63f2a694f3e0c593ceaa6312d4a98558984f656229a6c261269951d63709474a9e31b84a7853e383124f8a49fc71b127d4e660789398a69709f49a5492f82d624ba496c785125924ae13b892a9237010c48d4ac18c022b02a92c09b2a4954360c393c4a98f0404a8645a180921682945c0fd298d299e2598a66a25312a494550bf895642fa34ac4a90d29441e0229106915310244549128abc30a3420483a0ab030d1cac05001a33e40028fac17723e94c061959300abbf42f41d055dd87c21f4a350c6c324121c94aba86a0abb71fd498e55d98d9e1b4c9bf51bd850646f2aebc479005a031aaeac27d0469169e0b884470afa11a42d385b8aba74fc41e1829d04a957464988893070916de0c493c28b6716cc03685b6ab9f042406555cd91762462ae5c11902ad57260f39212ab8f023c0468255005e058aae2c04b02e22042ae1d0af046d570613386710412087aadfc10101d2543405355bd82061444addc1e124a956e6001805f00c656d62dc91f902a94db625a936cab5719f411c5357822a05dc9ab55a984e6569e0be8810801300fc45e881100121192accc1071135565e1aa8138ab230434102558f821213cc9d945cd8a16163c2e64f0d887a3c32ac6c1af2a0556160c7810d22e1560e0868f34a193040c0744693850a4322055c0ab01521bca286c6930a1a) (ReplayFast.packedGroup 6 0x202444c9097225744bc89557ad8bd65ca298bc183262d5eae8248ed70ab6414297ac1f325e95ea647785bcaba30ce43c0838d2ba1486638e9218af4f1034bd2c721113d5e8e1948532af4312ac24a579f8eb21f12890c78b2241598637684d72cc15e764ac924a8dab14dc3c386d4af371bfc8cb56db8f1a5b6a89fc43705d542ee1f9900e8ec7197437b913f10151d863b087550eb61d8c85d5799929e257484955e78eee579a9bec3f7113f227cbcc875926f95e668998753113d57861e895e0a88f256c453833d0f12511abcbc33b288d5e561fb9360a433101484b824924320baabc5c281046d50861a482a1078945d639091752f1622b43a99420af273c6c0d98e98a2431c6c890579189aa115ab79c78728ed4bd61fd90b4a4c30f6cb0e834325ea4984850961ea5ef027401a514d8dee4532823c3db208d1d9610b92f68ebb1d943ae8757079a577e1fb95d92de6577c3e2578fae2a2c3abc6c04500860dd2b12c3710b6e0dda823c3432d42589276aced50aba411a86ac29707b64352ba8c6f70bde5d42b12d6252c395e2e94d916122e95e2608693d6af0f12bc24946fb8cba1beab2bc6f9236a17acb2b53018e124c02b66c7bf2d995e1610682a4ac4b589495357838ea2043c299577faefe18cabc0d0170ce23ed2bbfc94525552fbe2098beeaefb0f341fb9292abe309acaf8431f863e248abbdc94321165dc2bbcc5eb16391bee37d9146aeef1f7cbbac40307fa2a32bb9c4010fc15dc61fe8900aedf22143f0576d8dee5032b2bc8d52cad5dae31e85e6a2ef10048bb53618fc21f7c36b93609c93118c724576992b24c22918d2311f794e0e3de871f097e4e0abb3c1952159249e29b85ad124d465e14683d1232d5d964a290b0924f1efc19e81510f1e249a98ac1f326295d8e3c4967eacef59dc94d57618e5643aabafc1a32c394ac60f983cd256158961dc9624aebb1c1c8b345f58bea42b25e6c7070e122f32badd2af26e15d662e587b491cb12fc47257578e4e1e443404acf959e1aca95dc1f308064aeabaac4ad09295d4e05181a8a3471e543db46818e061b0cab091230d02468c3d957518eee1f0c4a28632ae9f1ddc94d556b897255aaba6c215069924c619c878112615d2e442885a85e709dc10882f304a95d262018b0ea39709848e553d9907e21ac9ec5747812a034aba2c2c72b31177e2ef8774a8570404a15872901d55d0e0b2815f0f2a4fe27d2c4b3008e014408091bc9f37408c766855b202d3b0e7cd8fa50ab63b0aba0c18721ed40de21a9036ae7f5994616573d84922d52b9dc017109a065a08bc1170aa6445ab9cd2db07b2086c1acc35912914afe14e92beada71cac149832b2da55cde0f58422adef1cac149832b2dee0b62001d4bf0006204ab9ac3cb15755b4eb69830eae67044c9f45731981257a4645564fac9e4882b97c2a727b94e4e1309392acb71294b2d5629879a58a2a7ec0f529f943be01390eead271e1cb49567b8a5259ea97bc77d25ed1a463c28690ad771de4b5d51b58efa46d28f7c65923dd550610795408cf7099c33d572d8e0e1d42b95c17327d15ca637c9656adb70cf4b6d9096ae4f12dc2995439851e50e2b73c6ff2dcd5c9656c85f115cd5c8e5a085f116295c8630e8532874f101c1d3571f8e1659b2b8ec94b11a61382770c5571dc15c6e0428532ae3317ac63948d98cba0a3c39186f925a612fc46c488391be220a74ecf9103663a72b85c0992e15200e47b880292a31c24af28293243e0cac8b4875112a24eba9cec11327395c5e14783a0ae2b0f345ab571386560c3ab88c29504a95c3e1e48ae6ae1b112c23c547d8e121caca3e570b83724e42267c729099d52fe0b894beae0b15bc2b884732e095ace16a82d9045200d4b59809d0bcd56ae10595aaae13217448c570788f215d2b17d62f043d5c160a08090abbb11642ba47358e265772071c73501c55c0e2538810ae030a4c395832b06194e4e10493930441038e071830eadff07ac18756fdabc2467c4ae91aa98071c84601567f867a1024b3f56fb85260c3ab7cc6e30dd21d42b7bd557061d0b1615b82c50de5300e38f8c0292a30a048f448b78cbe22dc4a848378e4220dab7ac29706695bceaec9292ade317948c456ef8e6a4bf2b76c12502cd5bae3848750add312e4a4556e787a24b5c8c787caad8b1c94b624359911a0d62b3dc51d2cf55b96141910aadc70d2c0d283beadc3014c02881eca6574cac4a456df98021f6ab6ec28d11515b6e12488a3112a0e12b6cc4bf21215b5e9fc8166adab4934442924aada7555c16b526d861609ec93656d18306058ab62c7032d895b3e25c8532ad9b0a3c49056cb89a257926f9c3dd22221b946f956218f7e0a3425f9620ad9309ec12d537f881a1c84147937ead8f02ac0d456c58d6e1d42490c723097e2482857c703215d5b0e38482d6ad83422c85e9446ad7f1c7c3ed46918e321a42489c3d1051a1bfc48956bd881a4cba40bc33b102e5062a84c2772a113cee14b91670e560cac26b82d902123ceab5dc5f124995ae6b5a8b06ad6f0fdc45056b5879a2d22b59c6f109aa135ca7180348f331e643ba56b1962e118c5a256af8e0a1fbc3e856ad86c61dd296fc28b06364b7ab55c87116915aa6390968aad4f21c452156a58c36108ab51d003087a40bab50c04500860ddab4fc6ff2bcd))))) (q (q (q (ReplayFast.packedGroup 6 0x9646c2804d145649641539367290652741e394b707365eec1a783691a0635bc0bb855b2396295c0778090a96f0134251803f063a0e2c332866702d206340c481831aae340c68f855b1916323c61f8c91063e09141c1964724595276333866b04b20c746c29483293a062489bd1371a055276a17839aa9071b9c377866700a25c4c4fe542f8dc21bbca71809106665ffc16a536794560c743b786ef0ee21b842b981892f760e6c6e5836d2f1e26bc16d947907854966515831d0dce1bb437787710dc2496402181892f76372cbc783bd078626bc8c45259863a19ac33282371ade199c12c8d851be237943b78d030ae6156c6458a5914ae2f6c18f821b181230941cc8091065e5f9a515c31d0fea37ea4feca2b150209244fe52558ed239d289bc55b167135c6a4e8cec99e30daca484c059bf6379c3388d70978352dc6ab419f8336067c89d4a7f878e2f04bf0454f9b8636ec2ad8cf8863b1d3418e431f991e092461f431d8d96301431587ab0f5e199c335828704b21dbc33286690a52148c29884792f0e153c53f910b240a0c7418f8cf104926092678c6650cd21b2c3d58c050a5211e43b782870a62199c33582590f5e148cbc3854f14fe442c90294a9191d0c7e33286690d961eac602852908f21dbc14385310cce19ac12c87af0a465e1c2a78a7f22164814c14431da99e36046b98d7d1afe33c4251804f02ee156c60485bd063a0c7c4784a7f8cce014c5158a8113fa52bc1248a611b02342c2be8d7e8a9f199433486cb0f563014373852908f21dbc14386e10a621bbc8b4910b240a1ebc3548667226e47a41cd940914f228a453f921f13be295ca17878d0a9e28da89bc6690d961eac60286e70a521dbc14385310dde45a488586670cd60964186830f0a461da43b8807f07323c54a55913724b2495421181df01c24d3a92ac6ef0ee2105c92a83c2a4b31b8492c83eca26f1b84b6950a98dce1bbc1978103061d301660286670cd60a1c12c86e70dde42a43a6830ca1533014333866b050e096437386ef0e9a0c3c0f58c050dde1b9c333866b050e09643a6830f02061b2c3d78c3b295e14443144c3b830655349384c2783aa4342602c7ab0cce19ac1438259187630146068d8705c21d346ce4c0d97ea0fec5b64c05987630146138c45181a4f6a622c6ef0ee219ac33489fb17ea27f41f88bfd226e0f1261dc7ab1bba309e6028421084e303637782870f5e1eac606839b0dc21dbc3b8874d184e15cc9b397bb06da0b541e190a9033e59a4c0f4c278cca1ebc25c82870ede19a423c84ed0a5a60542b84c0d8ede1994334808d031215c42b984ed08f1301662294831812304460287ab0f5e109c6138c3b1819311660287ab0f5e312461f8427184e30ec6225483980a1eac3d786670cd60a1c12c84271696361c1248c8f184e325c61dc5ad1be9309e3d784b903d252ba602c6670cd60a1c12c8c051942304462483f92905301661383990f560a1c3548665180a12e4c118c4f145628a461f80910a4a14b461d96571869608e1fc8ddc980b309c1cc8c0913fa27ec3328c13050e1aa425c80910a4a14b4602965717fd309e33486652b161eac3d786670cd60a1c12c86a90ed20e6c0468f150312309ca578d87304e608cc14d4a91811609e3d787ab0cd21994ac59825a95230fac11c6670492323c64b83f90b5a375a613cc27194230448e98c48b043552c061581fafba277c4f097b6afa7199433597d2afcf3664332866b010e042411b97e6b03b2014405581b8112149c06258198dde1dc4c0bd47907865e3ac0ac9af221531de2718c76a95352a46825813996235141558d40acd319ac334807d2cd1604611b836905b134ae6958d2d087a3492c07cd07199e06cc692580d84f6095ac05cd271a560aac657580984ee4502c03c08100fa0cd2bf0c66517d230b463583cb2fc2358a854c76f2b9e13cc854580588b215ca67dcd651b4a0d5467d4cdd99a2336421c8cdcb0071b9c370865b0ea160063b487b70e921ed2bffc0450dde1b8416c822d02120242bfecd5d0ce23642bfdc4f108f15fe633386690b2e1252bfbcd5b0ce235f2bfac5ed0bde31b2bf9c6fd2fe317bc3e457ef8ad65f5abf6c7770dde1b8494d880b078e0f5416a8bc2afd71dbc2f4856f2cce2ce2bf4c66516a148b6916880aaab34a6caac906aa96f52dc6a057e79ade0aac66457e595765f8e10d8b50afc3329410d8be8afbf3324a92830eafbb35c46ce82ab19955f6e0e88202afb309ec8a057878cce19a4bc357d789663ec2a46d48d1aad537608d80aca9af5374a6b57d58cca19ac16097d384fa08dabe8c0ff03f55f3e6b686711bc55f3600593feaf9713ec07554f5824653d26a6cda51b1e10f46a657c983e62a82be3c5f92112132c38384f90a5a226abe2c6e50dd61d428e0c4b723811a468c0912d0d215f0e08282d6af830f64a5357bf9f261f347bf57bd8b861ec2bddc36b07355ee649c8911127d5ede36586cd01215ed649f8b0aaf67460458557b1897e23f2bd7c6190ba91e5e38291a88e5b1cb43cb86a6aaef1aecabf5555808a555292ec4ad2796165c0188490a3330a2c8cc521b8f120ff490d512fa4ba03527e6c2e51f99032e06280cb0e12028248ac1712721243e21d84352089093e1bf824e9133015cabb48098e460cf41f8878f0492448448789152136) (ReplayFast.packedGroup 6 0x1b84333866b06fe35e412c90cf04f644041b88d631b962f0c6158c2d183219bcb274be5863a0e346d1431f80a6015418f454f8a9e2f94193960e97cb59945ab4a619a16347c3458d1890fb34a4683837f1a59153e4d7877103961bbc2a783c310fa1f04bc7487d8ee21bbc0e5854f0786199c18e8371219e1b9c5308bfd18d60c9cbe994d7061e0c340ea84228a9f153c43e8a61ae6a0c9cb8a487d863a1dc4bc686ef10fa2ff41de819f084d21f618e87712f1a0dcc08e913b0146199c1b890cf0dce1bbc18797d3064e2d5a2fad4991a85153e18e877106e651e41eb8ad326022aea295d2e3063d072e333866b05be09740e584212e7a35ea0e5c6672e7a199c33582df04ba0c746ba838d0ee21bbc0e583c3078e19945aa8b5115d21c741ed83dd15762d5c905981d10f9072e333866b05be097418e852b1aea35ec21383ad039635e421c8d428a57199cb9e431f9a2a0dfc6bc431d863a0c7c2a7852b17ca172c8ca452b863e29842a7831f0ede1994334852b0f5a309c23c85ff0ae206242fa46118c224b8a2fac76f21ee17d2613c08d011e0e6a295c397073214ac18f86650cd25282295c54f063e011c239852b135e02425f2d7d72329153e18f84b10a9e0c7c3fa9104950306341cd808727ad27f65408d508a9f2d5c3328669063e153c259847913fa011c18e86e70dc214b48de87ad0ea1153e18e9195063e199433386690a9e12a434a851d08f1153e2a79136949b128424f8df08a9f153c18f8d85063a19943349359149a127c3a784b108f21364278852d27ae2a040bd804f242e309c3458cc91ade366407c8be4984f356c6b98cb501f62f9615590d8950b199433494a29503350c3458d56949b0c7c5268a6189623ec2526c54f1ad20c7c1c5876f0dde19943708669149a023c141839708f2364c27684f10ae20b5c661812f05562f945e18bc70eee0f5419c932b2fd929364fe831f09621dbc332866908f217e42b8852d221527f618f8d85063a1da4373876f0dde1994333866900f6014c028805715023ec423c86730f5a16a428e8a61149a12146bf89fd0c5242240f183148ce719cc6fd454f8ed21dc418f8a850966199cbeb85c32482153c6c2831d1bf6361c6f6868b16a92a16613854f8c8a09fc3d6866b0cca08dc193948706d2532c10b831f08b20e64bf4854f18a22a14258942e98a31bdc3bb8fcb2555153e193876f0bd215c4634431f8a9e0c7c1b49486863f0c7cbf44c4f894a129c6f0431f989e199c18f8d852fee153c86d8ca718ee28ac34584a10ed21dbc3d68573191e19146778ca11bc216b43fa8c9718a216a41a7891c994f0624bdd4c518cce329c3bb8c511b0a5fdc18e92170716323c3d686b319de245c48c8d6710ce2174104824d2cee4d3286dc31f1b0a5fdc86d8a2b0d1644de3338b54a1b71b9c370831d05061d44047854f0cce19a43d68c77092a0daca3094ae9b0b199c335945c98ef313c3fc8c4f0fea31da681c6670cd252b263bc76f189e1eb42b9831f0cce19a463497cf0c0a12ac28e849298d32ce45ab85ed1695313e2a7831f063a1da437386650dc2199c335875123a20a0c08797d504b2309c0c88a792fee2d543458a2b135a226253fc57d2b5d28ae6ef86711ad1153e18e876914561ec418f86ef0ee2199437087f50a9e0624a658d030736097c141827921e20b541e18a7f2fc236ec6b18c770ef619c46278be52c9e31a2681c54f29961fd418f831d0cce19ac1a7839704b2485c63b97e92fee2d5c37786e107ae2aec16d9483303131de6dd8d631af21294338951518db5c2435a454f8fea28ac18f876f0ee219942b98c6d06ee31dc2a78d0319de359c67e83572e7d33be3388cee9a0732941ea8c2a99df35ac2ad8cee98ef19946488c8b184a0f54a698dba98db1d3c51587f50cd6199413f82372fd2521c1cc80450ede15cc37787710dc20b64057810918da153c4d7978f01220f0c04e981a98db296404885271922296463697eb0dee4aac048894b0a42234c63b4c27863a4652515c4b703220c7c18e86e70dc2199c33586690f5a1d443e98283021e0964aa6954b00e600d444c8a810ce7361c3458dec863f0c746fd87ad063a37ec6f2803f07161dbc3b886650cce19ac6f884a3184e096451592591b0a01ec0418089011a0e6c3fc90db078e5eec1b48d030ae635bc0bb855b191630fc18f8c89192219cc604880b129e22ccb358ba5226e2f6cb278c5f2397067cb01513786d235bc1a7804d054e0cac8e593d71b3203ec6ab50db984e4964046839b00f628ac18e8df11bca52749b390db06da44da86dc31d1b961bbc3b886e121b6606416d549d863a372c6139259011a01ec51586ef0ee2199433582371ade436c55d82af302e3322613c31d0dce1bbc3708667010e09fc14182791ade36646c2949d1b960b541548bc717ce10ec21682491aae376c5df9803184e0c3aa4ec31d04f236141418d9904fe35bc6f28df11bf61b9c3778667293a52dc6788d030ab62f6c18f82ab2fbe3022a5bc76f0ae615bc1b587cd07d95276370831d050609fc6f88dfb1bca1dbc37782d7293a15cc2b7953900525352a4ec31d293a33c4681549d854e0c7413c8d85009a0a0c6cc825f010e128c01f86e70dde199c0bb855b063e30249ee87f92e020c3c07d8c271aad496618e8de51be2128c01f86670cd6)) (q (ReplayFast.packedGroup 6 0xc4457e831d0ee20fec1f289c516e60f141c694f51a220e0c6ba43bd8dce1bbc028805506290dee06f8afd077a0c441bd831d07e2306463583d5071a0f9c6d143bd8646037c1f78c4506220dec3778771077a067c90f83ec86472bf41fc80de86232bf406f83f90622037c1f78c4518190c4606f83ef0dce1bbc3338311219e0c3419597d286232bf406f83ef06224a9c1f88b0e86230c743b8837506e20dec06f83ef0dce1bbc191805503960c4464b83c507d10c8e18e877106ea0dc41bd80df07de1b9c377830d062a014419143e587f60fc45c4437b8fea2bf406f83e506f610c46c381cb1b390f963fa831d1b650e4e1f88afc8647325c90a83e881bf037c57e40e18dc20434a0440df81be038418e87690e9a1eca070c7f901c1072e333866b04ee09620cfcbc100aa0c8a070c1cb033e037c0708ad3063a1da43b886670cd61d2c19687b704b20e4c1f2854f071a28545088bc119f5153e1f281cb01c22b4c18e8a131b490f960cf80df01c219940e5854f15a61da418e874b0f6e199c335832d04b20e4c18b83c7088622bc40283e5071a36946a3818f082e469a1f2cc2d101630aa1c9d7d5063a1dc4bc6837523de0c8c67d92e30bea351a191c6e70dde105c8e18bc081c3067c06f97d50a9e072c18e87690ee219943a587b701c20dd4bf78323033e037cbea81cb0cca304c2108ddb1aca19c46e9432386560fa2070c317078e0f941958c13182a2fac1c6922c81bf1b9c3778bc301c231dc06f84232dfe0c743b486670cd609642958087011619bca4682050cb21eda06fc19f1786038463b83ad01be0c74376876f22fe5dac31d948081bf037c5e186ef0dce45a43b8831d14222f0407081ff29021d24a4640e18ee20c7406f8a110dde1b9c5e19169033e072c354866f01c21fe453b8bc117ca0f143b486a9063a1edc33787f9096e1dc433381ff1a8e35148868d2507260c8c2e185d102ca49046848d5129620dfc2508d43219e0c146a08ceb19a200f407a92d52a050c8e18e8d470726199cbeb8d4f007e0c8ca9a90cf0be92f961d681ff1a992f063b891ca94ef1aa433787f901c22f0c6858a13882e33ea070c1cb033e153c5e180df0ee20c7450883e701c234cc53b8a1302d21aa433786ef0ed21b841c987b71b4a108c6948d4707d21964be1820494ef1aa418e876917ca5342509c771063a28441f38d3301c21aa433786ef0dce45a43b486651782284c6c482730f6e5fbcbfe8d91094a29dc3fc935303ee32725f2d7ef0f6d2f063548771063a28443b486ef0dc21edcbf7832307d22f9416b43238d5219947aa8bc11a8a35046a78a77094a31b4112832326a52846bc68a10942710f407d8271063a34ac67a8d2d1b4e12946998a132e5e0f92699c31d0ee203841ba4d2d8ed21aa43db87710cce12ccbeb854d0b8649046d48139009e12849614d2b8ed21aa418e87b72fde0c746d384a50cca0f9c1f480e1054e357ca3d8a7726a934a618e816d03d23442685c1ef063a3532675c6e70dde199c335830f04b2021c04581fb1a56328668481b919a121f62b485d481c31bbc37391690ede1dc4333866b0cd2433c1b7830f061a108c07081e503be4d3a06fc6670cd61bbc3738bc319d60c3c12c808b010e067c2a7834f194221f406f8339226e07ec3c6838d0dde1b9c5e1830f047e153c0cf83c7063a199466c8d47070a06bc4498bbb303a2eda675c19f0a9e2f0c1a78ca110fa0fb46758d29071a07fc18e8d0a9a530d3c18e8d290ff25202694c6a9063a1da4a3a81fb0ba61eda675c34f0a9e067c5e18ca107da21f418e8ceb03fe0e34685cd4719f75f245a54ceb869e0c741c686ef0dc236bca5582d719bb555c28d93889943037c0ca834f0a9e067c3778771078a0f9a06fc34f0dde1b9c5e191690a9e067c18e866701be21f418683111a66433c64b8cfa90fb105c1f340df869e1bbc3738bc322d20c74333866b01be518443e830f04b2022c87b838d1a5921f664b8d33060a21f264bc0430cd619a4051811d0069037e1a78bc30a9e067c332866b192e037c04582391941325e1a7831d0dce1bbc3338311061e433c64b40df8dde1b9c5e191690a9e067c18e8ceb01be3372675c66702be33ac02290cf2276028c43e4ceb99f633ac1d6975299bb4e241a786e70dde1994333866b003600a4073808704b208e481c830d19d60eb41f540df869e2f0c2a7819f0dce1bbc33380df1942433c186831d07ce07ec1d68d2a99430d3c2a7819f063a33ec64bcceb191f0eb41f34c778dce1bbc186852b1bb531463bd87c497cb061c08282052f6e600a5e1c1cb15a5153e3fa819f0a9e0f74193831d0ed21dc433286e10cd61f443d992750f6a1b34bc5852b06ea062c9cb954d215210846ee466f863a52f22a7c665064e0c74335823b0a9e357c57483270cca5f92326c18f0c9a446a2a7c38d15d114ae333866b063f09ec12c419f8dc2072c2a78db729e60c746d1866f071a0c740cf87710dde0f0c6d1831f0dce1bb43708a112311067e3b886ef0786368c18f86672f1a0dc41b9819f219e14aa337cbe50cde345418e8da3063e1994333866b084606ac0ed81d103ca34c4a6b8d4b19ba026449580f31af2034c413885f178630ac6168c1926f21ddc6b1964f26992f0e3b886650cd65e341b8837326965372337cbe5063a368c37787710cca) (q (ReplayFast.packedGroup 6 0x19ac139839506fe1aaa616c00719fa183ca778d170ad2062c2ed8d3501324e442bc8c19896e1752307cde31832353c616862d1bc2379c3d68da7087a183a616cc191a9e001c67e876f0dda179c4e28cdf023a010c33586691332430454c81b31a2e536488a856e98570b5c1f64c198dda1dbc8c585e6982713cc3024beb800e33f40d681b31a6a271466f4bc3823644ea5e0c1d703fd29de27995ce9427061cac849c580a2325a3a5c6670cd25e82355c2591af9196631d8de6844b19ac334804125ed004613b82f92281001e0088da702ea04bc01d8771026e2f0469a8115000e0d3c1ba8131142220d46c8822519be012407a8923087a353c6f3810d0cb608140c781810a9d0896008812f0ee2001c1ba8a111b22369c21e84310e96353a003c0111b4e001c32c8d4e800f29dc5e18d67178234d408a80111b4e05d45098131106a207c6c8800719820aac53a4007821a1b9c00395cf1fe6030a003cd911786359c5e08d35022a00446d38175142604c441a8861106204dc33382a7044a4d349d48d7d000e2b94355852b1bc91aae0088da702ea00ec35589c510192f0e5e08d35022a00446d38175142604c441a881f025e19943358a11047636441538a7519820b3421b8dba94eb025c07c80b494272f0469a80111b4e04dc0ba812f00761da43b787710cca199c335866906aa0d4c6b38dbb008a284411c94ab14ea08ec88e82cd1b22023c6f282a71afa330407c804d29be207440893b51426377ca5c923e97832f046a7864723152f060088da70cb310f4609460f8e9e364209bc27304de2f0200ac24912d9004600a91d914ee36445f58d4f01f62f0c0b9813710ba20c421a843b1ba636ec1d6860f1136492415383271ace0f9c1a78925002204c2307c13714ee36445f58d4f087636ec21a8dd3075a03ec0b980151062476437786e11982183c05a93cd00160d3c32c82d707c5242e37c890a978704240818bc297d704340c68beb0409221e17e9276826f221c00a8d35022a20c4098813702ee05ac2a68de12a6a345a443c01523b234d44438cc1185630646c84c2b81f2183ca6f4c199832353c1a7818d24dd306669a8887198200548ec94e10c1e304e53b8d90910f34d408a8c19002a20c46158d4f02e604c41a794871ace221c609826904da2f065e08d90910f30b43d78de51426221a616c10900823784627854f093e37940c18ddf050e439260cc04d183130ae084801510624f5c32b86511bc24d5c6f14c139a6a045400a88311a9e05cc098834f18263644141874d0e9e4952609cd4f02e634d401d80fb1022209c6098cdf2b1a0b8c60ccd851af9304e020812f0ede1dc4335866900a2026c01a95b702592fb63d68de69787330466f860f142b025405a46b3820a0634b1b460f8cca19ac15382ab26ee359a2fad5c5104d033e08a85f4802b361400a8d7d0c1e345c0b58c1900760134443880d01de044c06786b292331d3c03940cf85be03bc41e88c7096e12ac25c8de11bbe3794a8f857d0d1606ac067848d2f96337a00acd7d0c1e345c0b58c1900760134443880d01de183c4438d171afa21a446386b3096e12ac25c8de11bbe37942be93ed0d16005424546b39afa183c68b816b183200ec026883d110e203408987690ee2199c3598de1295e49046ef91032a3e0e0c0d58dd317da364407d8c128d6735f43078d1702d6306401d804d107a221c40689190ed21dc433387af1bca28542bc92411bbe1a2c3594a158322044c0b5892f02ae06ac1c18dd317da364407d94071a9d221e33386690936153c3d78de5094252b46ef454f89361da43b886671bc2127ca57854e8c1f060c6168dd30c1e364408788871982285466f81e505fa0394014815e910f20946168dd3188a183c6c888870106043c0c180531afa21a4332866b2696359c1048261049a5edc6f2868b0956377a50ac825185a374c622860f1b22221c24d81831afa013401d80f12e8e06ac0b285c71bc205dc6154887821e0a0c0c18053187602440d581d103ca01046a78cdf19822854ba3460f8dce1bbc18b8bc3061e040c0c18c2d1ba61bbc373831717860c3c0f2815f005232846be8263188a0134443803b0c1e353c0b98c771019183e0c18c2d1ba61bbc373831717860c3c0f2815f0052183a650c0ef2b652f0e6168dd3178603bc07c80fb01ea33046a78cdf013607440724c77862e060c029849b1426379414387ab0122011402097dd06492f0e6be8c2d1ba6060c01d8bc31bca284c5f2817302ee353c6f081d118db164c0b24c45985a374c62287e71bcd311616f81e9084d30b653b8d911bce10d46a781d30cdd30ae4068c1984ce2f0c6f24bed83562fb466f810105fa49dc69a81ad182743a46a74bed835606cc6a7818d0216080c5f5c6491bcd2f96026826710192f0e3d58de697831d346f24a778e9e379a50ac0f301ee337c66081e505fa026c07780e49427126c62784a12ff2377a508c7712faa0dcc9bc49c581f603d42188d4f19be1d2e6e98de703aa19be32d81fe8cb3532ca438cfd069e17d60b981308a9f49046ef43bd855e4d321bdc3fd17d90c8e8559148863b03cc07d8cd6862332840d681af1999037e1888afd01be0c74333866b06f60c8c12c852b010e022c33787f904060fec5b98bb1071a5f246a3432381be0fbc37386ef06460dec6068315077a) (ReplayFast.packedGroup 6 0x199c69c8d271a0e00f4136804b102615e42be90ff1a6d2f0e0298bc299cb32a46628cc7195a330c4e2862d0afa32bc66fc1ad0175335e07d80f7196d325e66b8c97101a476405b8cc50c5a331a526ca4d1bd2129c6f54cd782f605b468d4c979246203442c91d903f202dc65681ad195d2e665cc94b119ce338c6728cd31952333467084a702f618b413680f718ef15f44094c4f809e01346bf4c1982f605e46d54b99807a00e465949fd835e4784ac648619be253ec6f540bd9a3e128468c4065800e02f40328a8510c20434ab3876f011a063c2b88fb090c31bb43b78861021a19fc3248cd690c3194c2b68c4e81770464a5f4065817a01940038cd10e921d3c2588fb102062fb454288611a821dbcc0989fd017615c24feca850dda1dbc4e285e690c3355c02880470ede199433484b1150a040c7d8847910c209fca43809103225c12430c667072a35442508bed196200e42588fb10a9a19943358d4710c20a9cbe9823b220e35141a78d4301f20ab46a5836f19da05d409c883117c921866a382730cce0e546a884a1009e199433484b108f213645f68cb110c25fbc6768a1102ea351407c90d890c3199433484b108f23ec4542876f0ae2271484440bd80ca2e646ac40bbafde33b4332866908f213647d8854d1962011c4fe8835103e218405e80bb01f200346a293a91f4a351a4fecced00a21bbc3708667024e565c6848d472ff20614a4490f913fa2ada5e0c28722152e665cc8bc119d12e66003863d1732075c6744b9999d23064be843958a1e1a52032c0070cca19a403283951732562cbeb8c77000e2e64627d3c71f612e6600389290ede2a142b8810d0cae2e62616c16b27392e663b78f350ae124a60c38c2c8a9f191c2a743958cce13ec34a80470cca19a46a884b1150a2fb47d884791962153426c9425103a20cc47783952fde354c24f89291a1215f40b885b892530334029811b015a077497143958a9a1bb43b78ced0ae2049c68493b70bcd01960038065072a03646a84395800e199433484b1150a04345f6847909b2036466193a7035633aa06cc6670a161a52032c007192e33f43b786650cd212c4542810d1f6211e426c8065274e06ac06c8c4f0ae103660c380650cca19a4258847909b24e9c0d580d7821a07ea032cbed021a012466484a100ca32dc07a827101ae03640c08647072903662588fb10a9a2fb465680d919560c4e0b5973281b32fb465686650cd212c423c97ef198a52bc2be8b230a36153a06bc0f509623ec42a68bed008e32bc06b8cad037254a44138833107e337a06bccaf013209c407a84a1021a01240668053239e06040568111023632ac9f48175197243e413f8cb519660b8c10480d727da21bc415406597da33242588fb10a9a03340238313195e026468180d900ca03544138833107e337c6568053015a24a408d8cb902ea32aa06ccbed195e340c25886650cd211e408680470cce036416f9809196a1a2c1748cbf1a1606040e882030a362e62685ccaf1a0603343b4876f0ee2199c32381d91382469c0c3923e8627073418940d989623ec42a68bed019a011c6578d03013203644138833107e337c6568053015a044408d81331955340e08681bd037232fc656864703025f6a189c647150a12c47d8810d0ede080c189818f0ae133f63328669096a11e426c8cfd03564e9c5f687491995337e09381191956547c66f4cfd8cd2199425a8479150a0434675c52919ad337ebf78cc499af30640fe4cc1893e569a64bc6650cd212c45428bed1f6211e465884d90072025407880b7274e207440c81ab1046035c16f8c972fb2350c171874d1a89325e41988b50a9a01246ab84a1192e354cbf78ced024e34246608d4702ea09cc4084cc19b0a355c250848113fa12342bc9462992f1284024876f0b5655b42b88d472996350413695c525c6342223ec76f0cca19a423e8479096615c263bc6492329313e0c781fa988b1bdc3bb914a987701dc1024c19808e1dbc3328669011a022c03b8085031e3ec460c8478985b191cac84c19ae0a1dbc2398571030e55340a14bed8cca19a425897fa97d7195cac1422580a6048c11249e78c7e0734a114659820a07f22a7c187039a47ea1cac1c703f904de9d280b4800f001c31f8394800f19643b7800719fa1bb4a4786590ede1bb42f38de10cb21dbc2b7800719fa536468b8145011a52bc3a58ddf0afa06246d3813727de353c2a7817100960e5431589c519be264407995ae8cb319641ca46ab8ed21dbc02980570b51183e1c189e6872b001c67e86670cd2183c2ed8d35072a353c0c386ab17d606ac30f81d703a6126466f8d171bbe026408c8199109620fca8f8de10ad230625f5c00719fa0e546a7818723f51aae0038cfd072a353c0c3861b23f50e560038cfd072a345c0bf811b0d56001c67e839528a2345a355c61b02bd0e561ca8de102f6183c2ed8d3517d61aac5f68d031bbe15f49c88093012e535466046ab8af21aac9c8809919bd2fb65f5860f0bb634d408c83951bc2001c67e8769095612e46ef8de50f6e15f4a8f94cb167621046b381f72a350e5630785db1a6a001c67e818b29de15a468b816d17d630b466f86ab072a1752355c5790c36185c9c89389012e33021cac00719fa183ca778d1717d64cf41a793970222023c25d8de5072a2fb46d343958cce)))) (q (q (ReplayFast.packedGroup 6 0x32ca0f8c12f01ee01940798ca9002232d43a68cc90496330c34580070cca199cbea8cb30ce20c740f281f117650c7665786650cce32fc0d881e717650bf665f82fd2b9104be097806503971d343b4874f0f6104be079812f063a338400380650e9a339c33586652696334c338804101de199c25b8395199a072c66a868b14e246f466c837f18950e5625b800701e604bc18e8ce1088e01943a68ce70cd619949a58cd30ce2010403480ef00a60614048827719aa1a2c1ca88c108d211f62a69534872b01a403388f70d610c7628580d88497143c06c412fab7a04ba122c00708b228ac34597f6825f026c376876f29aa179a06cc6670cd2488a05ec447090d02b6125815280cb03ec18e8cd701360194a6a8d9680cb03ec00380650aba33cc66b831d00a251e42f4917e80cb335c18e80510bd2001c22c86ed0ede0194a4a857480cb03ec18e8cd700ca07dc0f880ad19ba2e7a056c5e900a2010404d913b0dda1dbc0568d8f03be179a056c43329f236240568cf119e502b60a6876f0ee204bc09e812d07e2066c5814065ab6e343a003c00700ca02b405e8bed19ad02f6032800701b25fbc5338d0308fa2e640b980ad09b25f5c2a686650cd60e5405e825f158a2f0c5268245103a20cc09c8127069e313c11c87a9242e3614a494a4d84be09c4139826d149a3622562c0d9015a32dc1388c18872b340c5cc800701b2299cbf7847d09b25f5c2a68065072a2f0c5628cc2872b019400380d92fde299c6818be5107a11f45cc84d92fae1534333839518da044c09381b3106a52d440f8579284a43fc6614c6d81b22b1468c93b71a6d02f6032800701b25fbc5338d0317ca11f45cc817300761364beb854d009e120440684a118322f0c122881d1066049c62787a91a7a4edc05e4c4f9a464edc69f424580ca001c06c97d70a9a299cbf7847d09b22e6460c8bc3015a1994335942529ee0a9c12287a92f165f7260ccccb0f5233225f2c00701b25f5c2a68b9900ca20c49dc8a672fde11f426c8be5024e2fb406c8caf276e32b25f2d1d910625f3405b4b99800e0364bf78065015a33cc21e8cf50f5a34121cac0d9000e199c5cc83952b7a34da5cccac519c1091669e95bd19cd02b605695bd000e0364bf7874d015a00447d28a11242e199c1ca8c4f17321d3c0328173000e0364681874d2fae15346fd8ccb1a7e37b407b8244815b01945cc8d03000e036453397ef08fa1364beb854d158a2f940568ca9199e2f0e07b93b9264a55ba056c00701b2299cbf7847d1a0612cc3a680651a0e2e640b9810f09b25f5c2a6804701e62f0c0298185015a0244088825f02664fa441a881f284a33242508cc297cb2e6400380d90966340c3a6810f2fae15340328047158a4edc5e18ca919ce338466684a127d609cc1338cd92ab633525e1cb99000e036453397ef08fa340c3a684d92fae153403280f31786509440e8833024e1d3c6914bc3a96233246618cad09420c4c13381cb19692e6600380d92fde1d3c682424589420912542c185035631b2530c4a11245293637786650dc219ac6ae9811290d221e0808886921b3614a6240d9800e2a1406c4813835649c2090c121101919d60d594628a5736146274245822a4fa206cc76f000e12c47d885710cca19a423c8d0300ca0364526852d048a331c3168c190a56442cc00452b80ca1d3465b8287087a32e2122c0651a0629343a68cd70a56036401c86a900ca05ec00384b11f621534332866908f21b8433385290e9214743e88695189e298457a8b45164a2d245a3878d0e361bdc3bb8675120a2434347893f0d1a091424f881294c318b46fc4a4d8cca19a400384b108f214b43b48a4d1b0a1eda526ca6101b21dbc00384b11f6215c42a686650cd211e468180650ed2199c5268cc9196e338c2538051019a0e543db8ce522160e5ca304a4da98a01946818cd701b205ec3328669000e12c423c84d90ede3ec42b8854d008e199c3358039178652bc87f8a4d189e203486c91d9054e02dca128093012e2e6489d813f023a08ecc054b998cca19ac03c8051046e2e62530c0d91a06199433381cb19d2014c02b86ab134626744ca8a6110c215f43568be5198533a63b7800709623ec42b887692dca1eda5f2c1cb00ca03640bd86650cd2001c258847909b21dbc7d885710a9a340c333803901ee2f0ca5790ff149a313c40690d923b20a9c05b94252fa6025c5cc89c51a7634f43168ce89787019407b803902f6001c023811b02fe2f0c0af8093035602dc8ec885503f218b46fb8d83094e2f92683c6650cd212c423c8667009e0124670851d0d29338e37786e7062e0c3c6638ca9196a18b4171852915953066294899881b303643a68c191b29325e14391709833019421e8df50f5636aa06cc76f000e12c47d885710cca19a423c84d91a06331403280f719c6476406c80391be2325c52693591b0230645f24ce3816e509404b8ce3138a34e260cccc50dde1b8433394c118320daca6582db1b8635ac1578ab6992f340c66280d9149a37c46f4804f00ca03dc01c86650cd2001c258847909b21dbc7d88571008e01546858ce3020627140088d391b2a025c13880b7192e2074a308d072e09342e07b80390cce19aca12881d04b2341e12f827918324ed206cc0d9000d340e5f6800699fb2cbc59a8485164133ae2be85b499d3) (q (ReplayFast.packedGroup 6 0x1a1c4da89eb147a274420087770dee15541e383db26b628b22aacfe70aaa0f3451649b5808a011c4c986870f8229544da89192c5526d61e383db136a1b4c36786f7146222a451149b582c229c44f78a51136a28ba538c047008614f42fc857494ab29544ea4a39851e5e921ecca3307b228e44c682a702c2010c0228a7121660d0c1e3978d071629544f58a3d063610049164a71854e29c452a8a2c94e31bfc1e8828d2f4e29c244fc40d113d29c60b089eb2466147444f871f13d9298e4fa89e913ca1ddcb4f4a5f87a2227a52ac0472f8d28e651c8a7114a21ddc0b089ef07ae0c6c2008913245a28bc1c583432f190f660b0898d07b2278c505872107ae1004bb7880a87b326340b0877b07b229544fa929b04362524446937513c92956390909f1286422cbb94a49931a282a523c161265e44cc4f5871f0a3a27b2519ca3312ed2826b5d804724121de43e0929b132601cc3fc8a0907aa202c9b88a629413282cbb68a08946728cc3bc81610102007412a87dd13ee1c64023920913ea1bdc3c483fd19525a2c8a589e913920f1c14b870929c528ce3bc804722a2255440296bb146648245248a471405292602392090ef21f0426587072cf601cc2f4874f0f864c145cc83c72c55291e0218045147a32a44058a2d078e42ca519d15112ae225439084110102058400e82550f1228cc37b8947146b092490d4a338ef2286e1ea929293271c1c38489d0928f011c90487dd14dd166e23185f119a9103e85e908b081e4d820b0d21f02c1155602180452c560de418b838b245905864b3855514aa166c3be877902c22f9460c8cae82c315544a38161176629542a6807f01065b7438f8719195e335c5238a6f0fea1aec3c9905d0a4617543d84947878e0f2c7f38be48b37259c2aa81610b360d0c4a38993079625f24c9c9670b3615541a18161132625dcb6e897c93270cdc2aa8343132629540b0871f0e3228cc36a8a35143e286c82e8a2494670d0c4d08a32946b333c0b049a18eda1fd438286bb18961eca4c9ccc714aa05845138a3518620f2cb6e86d50e3e1c6452f8a4920ba29ea2cdc16112ce331c2aa96a112ee0ff41e38a55134e30644be96dd067a1c6436a89a10b36264a667d221233e25744804cc792ee331c94d4ca98f120f34b3f45558aaa487c4b34a0fa37e1f82448c705293515566548a0f07a6086c52a877d0cba01fc040839b12ee29540b087bd008601140238789071a224476285551f71283e6678a0f0fea1c143e88ca914aa058403f8081073627fc1fe8cdd141a45244ac920719c61aa48da87111405338e52a854d00fe020c3d987b90f2a4ef266ec7930d7639d2667cca914aa1df40b0929b1286422cbb889fe9953011c6549209141532a66548ccf19b3266c66bd71f195d333e0239209199e288a66ad2db23fe425252aca5519a726344cd4ccf87ae05841fe86ff213e1dec4a4914b112a29bc661d21b197f08fc3ee4caf808e48245394ca9808e482465f431380960c4a562c7930d761ec252acccf14aa32bc0218047255617a46544a678eee493a52aca1d19a62874667895712aa223484d8a5513aa299c66a8a2e94ab2b14ba78a54958b4884661821b06721dfc1e9937294cf299c5628a55283a281a66ad221243e2752669d77102c1333e6638976999b172c3fc87b099971f744ed4cc7aef60582661ca07145e330c7f34cbfa43e2762388c7110082011c65f4cc587ba25f2661ca0707ba28ba65fc4cb0bfa13e2657ccaf134d32e629e85f30bcd32d629e8572931b011402387030d0d05864c68161135932be02180470a7a17ec2ba416182c218844b04cada55e1f22655c3f52c523dfa654c53d0ae9265e1e6970e82c3182c3f8816084073ccc9968efa82c301fc03e81ab0406011c0219513132e25dc0f9801b00fe06ac0b09429132531b60f98996931b26b44c6807f0106182cbd7860b132e1e4463687ed2e3e51a430e899b0f6226044c386a92cad31b64cb862112c207cc03f807d03fa010c0238619134e264c3bc85ed0b5a3b0c95892b31f461f9c4be83c70bb6586a627cf992c7a3b02625c35d0fa530661ee8fe6982f18840d44bed890a449a5f2ca312e3e28d25d9ca232e3e289a533c3df14cd2e6637b86ff13b12b161ed8fe6826f025407881372e8d29c6386966c94cf0a4c38994e2862b015402886f10dd20c52515c6711ffe596a254c4a92e19066e0cd834b2c0528460de950291db447c97f8254916f100c1fa8bfc90fb15943ba439f910a5db21cac78915d50c760f992b285fb1e3445b424b8ab604f20f8c7690ede16a425594ae825f061c0fe406583ae191c0ff401180d203bc00380f701e601940978ca90e9a00446648cb50496330c223868b03e232b4ade8caf023206b417e831d09164f84a5a431d8496330c00384590dda15e42be8cc50a2218fc25b818b10fa543a17ec12f01ee07c4656806901e632a40328011196a1d34664824b19861a2cade8caf035a0bf4003844700a203bc3b8866719560c742be8cc5096e46f45088cb906ea32cc1aa837f182d0c76476892e83e303dc09780650e9a33240798ca9002232d41258cc30d160bf402894f503e10bf600386650cce011418e8a6e83e304bc07b806501e632a40088cb50e9a33241258cc30d161bbc3b88667195e07c465e83c316160e7c17e431d8ce2) (ReplayFast.packedGroup 6 0x7a49218fd280372634145831b008e0f5c0b0801d0102006c405825514460ad44a3401b803e250c4a790bd11660e8421f833707165e3200cc037135a006400f8043008a42cc1ed816100fe01f40408083294a0c6c4b340198c42130c309807f0036057c00f807d0086011485981fb0032058407283db300e020404194a512ee25844c383f901a23a0c72f8e41075a06b472944c380fe188400f807d0086011485981fb02c20f6cc038081010625dc4b08c6d294a0fe426141399cbe0ba47ad407382721fc403944c3a1be3da200fc01f12e1011e09c89a6803f04e401b8161008e482400f8a8313f229cc3f8877f00e61c244ee906b04360f4c43a888d26ea289a00fc047241204e401b816100fe01f40408083003e141406f89fb14f2295c2aa8a410e0e01cc50484c31286277c85e8935099628dc39d90fc8aab0f5401b808100fe01f40418047241229e437b816113f6037c3bd81390b3617c44ef87cb0e12252c4a1807311a642f43fc893514d628dcbd6915f1495141609c87f100e61c1c03e80830c165c8200fc0470086544c904803702c201fc03e801d003e0204041825507361f7424a85050aaa28a47eb8a788aab020409c87f10f2201cc73a87090d5202040b0801d04aa011c9048555243a251c8e98a228aab02040b0801d04aa27348e98cca8a0b02040b0801d04aa1f740239209027200dc02289fb13ea27944fb87f11f5601cc38489c889871decaac4379a012387c1578fb48273095c1bc8cc5027113061f896da86f30de431082b086f31c44158861d06f22582230c7d10e260f8a15ac28f243104e615a813900fe01f4102816105621fb498e98070102020c23083ab07361c9ca408705293624dc379446185ee0ac21bcc7bf2e3e05844b5899b130e23644c0433f8efe4bea15ac2b102c20ad4177c41f05ed0ad615887ed0f22020403f839b0f6a007400d834d0272020c382949b0c4a17542b083e3064e1dd2158c0371359090e1249120827300dc30589ac80830cec9bf4037856a0de419f840104860a2c390831b0982216c4ac888105d6130c1779199054e0584c038043008200dc022804704ae1fd41e38fb51d9a405c70f8d9b128209ac15880f1012a05d484884db016e2074419885f102204e42309514898708fc3ee8a7b0492289a260c2b50f12289c3c2878904860a9c0b087050fea4614512433f84860de418d84010e420ad419f878509821c14b8f82a702c2601c02287f5230a3ed410d8a6e898329ec65787dd20d608fc439887b24150cfe1bc8243056a216c4ac887720d63362121c243056a095c4ee962b0e12246212bc70529e5090e12182b5134d090e4b383df0aaa1c141e383790106526c3fa850504862c2c50082570d52474c50b425786f21fd4382872124220c5ca908a168487020c382896729361fd428285552e3e0f1c02080450ec60b5cbe286a90e220de42068721051e4644482801d0102058412b8043008e1a7412187870f0a251c51f8a5d236a544c529424386f21034390828f270a46444828037265e4dfc4ac87590676466c501895f1416283426184c10cee1a3c121833e8ec70de4147840d01061c14a4d87f50a0a0c9cb8f83c70e420ae43b187290a3a1bcc34e84bd27091d8e18b8379051e10343fa87052e3e1c84388869d270a12f437987390ec64dfc19d8a03097e28123b1c379081a1c8414793870f0651fc3d9469d803a02040b0825706f21a7419d937f0f0a251c37c8a3e8d3b280c37c8a0a8a0b1c9435d92370f261f74abb82b90f621a74325850509ce5e0a2aac3c706f21c841f083dd139e0a3c45489cc87b3103451c42b5808e482415a837982c225aa15ac37912ce155415a8a49213e250c845915114450ad603f807d0102020cbe0828b0e420f643de807f00fa0204041880b0ec6252c90382b509b64254a5342b59016250c8459151129621dc1ec828b0dfa0ad410d89fe8aab0de40b0898d0aaa1e6c53189c88f370de41ec898d0aaa1bf4390879b13b228c414583d1113d1e6e1bc83d9131a155437e87770f36273c1e689b28f371ddc489897c8aab05844b5899b08021c841a1978d0716010c02290b3078e0f6437e8a330eee3114916929306361e1c4ea89db0f36275a1bcc043008a15541bc83db21650de62aa804725821c241ec86fd146605841bc899313d228c439084010eee4a4c3c48a169327011c96083d90dfa05849198a3913ea579c4f243798f82010c0228047078e5a841bc877300e61eb42b983cd145d15561ec86fd0aaa264c4e889e3079a4d6a4f1c70913c60f1ca71829707aa28024f1ca3313a2264c390855507b21bf494987870f12287c02180472a2628724e8c7770ef629224c9c55507b21bf4519816113c627bc3bd898d13ea0f54405914b128627dc84590bd0cce264c899871f13da5e5c8af89e89327058402180470f0e544c4f8455582c23eba1ecca3302c20f642aa8993140e27ac50189d10802263451e86f702c227ac3908041008a4c1c516829705ae0f5418b95211431281e52a8a0714e2058420089ee940f281c37b8cd2940f291c5388a06948f0104022877b14a2291c4aa88050f861f142f483c72c5a59ea528c0470a3a058402187870f0a2944a8989ef14a64c1c33387252bda28ba528c01f0106124452e89b58e4a55da2aac3d91466058402280471326))) (q (ReplayFast.packedGroup 6 0x310638f91332d2645243c48c409a0f19c425293529a0b0c0c8ed86f29a071dec1e7976299eb3ef481583551da11e662a1879899e71b8c84c4cef86760f241d04a5d89aa2972674c5ef19b1251631989450f91339e3ba856f08b2001a672c0850735338e11b837099bb095413c827b0f6533661fe8789079a0cf44e9c9d32bb2250ca0846d58f020cec36a4cd787ae0a349be4cd58e32435a669c3690469333e04b819699970a4cb884cc786e20d1412a4cc58ae211da660c4f108ed0af608482bd02b702840ad4caf807203e44914c7782e2127c2be85ba98db18b40bd8696989705c42dd91f900fd310e1fe922b2ee126b61e789ac98730464ace4c318cca1dd260cc2732be102b601d817301f62002006c26327b2209c069800b001a02b25f2c18b0ad655c25e6c59303a657ea5d9c0f123c2276a5ccd2450f46497a5c3c27d06e12e06498895494f71e4c35c87b28a1f12ac28795448d4f1aec91b86a70f661ec4522c4b70322011a4d5c5ab0b012646621905d1871262e05080c68d331a64867497b87f607cc221496f88e204fc01a4965828600bc11a49518f221ed23acc3972215161e2c38b810eb217cc2e5853d0ae200fc00383c707ae0f341ea896512f625bc30692a702821fe43058a0912a2109a3acc5cb0be614f42b892950c121a543038991133e00e453d898b0be6172c29e85710c1200e401e8a450ff212143ac8fc706de413a4c5c7f90c061d662f985cb0a7a15c4a309295131643ec04e875893173824719857d1c61261604e81a892eb09fc1cd475989ae32e2348c3cd07ee44cc4aa909b100a1f1c3ac90a28b0f2e044cf89851316181c4c8878b090a26ac925869112ae161c4ba49ab8c1626aa4c2c609130919e637b867914092e06a2089a495070ff4b494a03927e44b492544d382a2134c865458791ce14dc2c3965e91ab0e2c3dc45878702161a387c41114050f6e46a909484671c3c14b83db2c3a08cc930961494f71bdc4058679a3fe00f401f87770cf129e608c81bb032d29ce17289dc94e303e413191f114e929be12d825d011e00cc249401980324702535c01929e9067e00c819e94c70064bdb4a5d8032598244cc0191131295e00c97568d0300643404a5580325aca267c019099d294e00c96f094a300648604a4b80323d42524c0192cc5291e00c95f294830064af74a3f803247a251ec019239d28e600c9580946f00648de469380321a4a519c019290928c600c946e8d8f00643634a2f80324e02516c019245d28ae00c91889453006491e4a27803240e2512c019247d288e00c9084840300641004a1f803246ca266c0190999287600c913c899300642644a198032455250bc01921f100d600c8034812300640484a0d82e231da501c24914050aa615682a91bfd282e71582ab1f8128263938f46940f1dbcaee8006940b1ddc8d74a03a24244b4b494a018ede1dacb6b47c38da61b5cbb787c293ff1c7c3c387db214e3fb24fec019096e46824fdd1eb037e06dc78249f982de054a4fbc08f09e254ac117847e92e325c422e40b984d202e24fac26d145527c60c593c293df013c66049ed99de001a4f5c77b2e7127a638496f692fb02a44be4919809e246216ed7ef05b9279637b95e687cb0ff41f249e38812511a2b1c5ed2ef10bfe2b182fe826305ac09849df822a53aa2a2c1030a8902f624e80bc803f12b400f49dd81e656324edc0f12e8d27663818bcc93af06240c587b88cf7128433d49d58156438a4e9c3fd2be9173625c85cc93a300fca9f49cf879648322c5c44b0b1527362f692a4850b006425d828523ad04c6089813093931a6c92049bd858656624d9cf8b086640d24d6c80521360ceca0c86d30741269e3ca8db093371e1caef499380325a148bf498d9e5a3ab40d98fa8930f06bc72649818a76170c2b8497d80320a84a73497785ea50aa4b8c0190e56433c3c986bb28fa1a04883496b8f2a17524b3c593259925865c28b810bde2e1a4afc6bd2469251e8ed80eb01ce14cc052872b2a21250600c956a926b098c0258171094e4f7205cc2ab0172003410f49198942020243ec18b10fa4f0a090c0390241244e0d68154922303cc4fe48cb87aa0f5c55244879052232c06a800f090d2416089951e91b309e448e415d84d20b840ae489f831249f243dc27f06da26f49f14875807203c440045458a1e039a16ec56b031612cc2ea87a70f5e0b74a6d93e30a8a4f02439c51927112026ae780c505960282346c68d122213f23cdc7a102551d8e07b956e8e23062c2b293c28d3b0064b42940e8d1f0b941718fe88cef3a1c73e82e11d3d184e5ab85ef169515563ca97bc8a0b0a341e5967c898712547cb84311ef9125621e90368563040c9d041db8946119205fc715053202fc16b40a3814607840d4416183065d0a041c1db24e5020601e932680ff05c40aa407d87ba42ca039c43b1d160b8c7ea404580320112023c019021e011634991bd0f65010e3819142806f006402991fc803f165c9e58031092900761be94e88033058400c896a80373f7417b4019803e0ac400c870900e5006600d82b10032058400e808105ee09544e6841f0c4a189c66589d71012274a00fc01912f9006e00c801b07e60fe450b401b931a058415398070636011c1eb8019003628c49168a170102058400e82550562006417b87f1083e) (q (ReplayFast.packedGroup 6 0x4e6271ec04b1c79395e02a8277012139360248e4c9ca7537c05a80951ca5392e7b88e8903663c2a723cf71035a3c2a4fdc9fb1d463e5c0d98f229c8319c42d34e3d809238fa6d1c17502e605ac77b4d979b46365a693c0511a4d359e02a8090836f34dc6b381b7036a38f271cc383027938de1cb87b69c03380472f80f11c1538ce11383749c633ce473781b91e092ece0b68bb29bb705e40b68eb29b77376c6dd8e369c0303dc0798e00939f07cc4e74e1786fa4cd26ffc4b508964ec26fec80b0eee4d8a6fdc3171f7610ec21b8f7c9bbf05cc6ef40a7853e029c1874ded835e55926f3c2ab156937960248e4a97f30aac5fc4de381ea03e46fe4de18226055a229d1290922114c2ba4a0d809628326efc17702d63c026eec16d02f63ada6edc1b3036e3ad2530c04f14c1374e182845c9b7706d471c4bb383662eca6dbc5a302cd36c6025803b062620042a6883b0baa15e44974dab925e4ccc0934da9807e49ea6d3c2c32c4536966d28da704e2098c7ed4da79b4a3f241338ff89b4b0994139826f1fa1368e13382731eb9365e7b182651ef53646105911886a70d4c1ab8fb69b13584c061870d01412fbe2ce8a008977226425d9290891b15f4a8f93e10919134e29b878709a510465f78b7708222d8a5f7c41517dd35ce9a48ad707962a926b3ceed1e6606cc72b4d379a6e06f40d881bb1c7d34de10181af035a391a006c2e30019348654e91d31519282e18192a894072a2c0f98ae093430b941c1800c924f06e409e437986f2385c50548c3918624063fa87349187510448085ff0eda1fd44618af515661c1412b804324420d745a288a50f66481c354892723522cc2493d1b5244e2c5a461c7f5124e489c480876d0e0a095c02191a906ba1ecc35488c30c3a18845498a9b1522595c54a48c384ae0f1c4808043134217fc205833714062bf457c8af715da2bc43c291b511861b62501c257078e240402189a10e0a17fc2058345068e1dc419b8a03074248841448969156a34845554a03914a467c903895d14061e3469b8b51163e46d459c4d378e3244ca501cb4d163646d459a49278fea1c148d489a1068a1db412b835d0f661aa41a383c71202010c38285ff08161dc419b9227124e280c1d08505051225a455a8d21955e133cb2b8aac940722948cf88dd12ba280c5788b3526162ce430c861d165e24e45904a03a33e257445188e7114a481c8da8af7169a4c2c5a886190c3a2cf469b8b26924f2bb45898b1b15562c64910877d0cbe467c493895d162a4c2c30c8b1e92030d8c12b45ff868617fc5869441068617fc58687f5068617fc5868aeb08160d1c9138aff14062c3c480895911ba348430f861b16022c1438f9459127212044da8b0a9a432c1c54781ff0846491a501caeb0c3218845828a8f02ce05446c845ff86862bac6c48b0f081617fc362cd67128517fe1a186c5160e2bac6c48b0f0f121eec2058347066e17fc58187790c1a181c5478167160a1f7c0a8853712ae478c3228d208bff17fc5014d67a11624022ffc3430d8a2c1c2ff87730eda172c2b883610ff25d62501c34315fe5aec5818da306861b1458385cb1b122c3c3b9876d0bd215c46b383610c1258cc3db8b010c0e1aa4a1d86b9160a280c58546c586860d142058aeb1b122c3c4808955100a255c44a862b0f121dc43b683370d8a368c2f685ef1b2e2c0c57f85e5231635cc9228b090eee202c94d8aa91b4a2b043908da70e4a43ac144920f12ae22544ac8881227e0e126d3cb0b04ba09247af8439070936963b8968e9ae72c3c6b98ac10ee21b0caf28b092e9e2aa26b9c6a91ae61aec5854da3923e4aac554915716111b161a18d89161e102c1a2842308421cac575878903d6078c3ef8955100a365c48f92ab15522c24195829325c21b1418786b704b1365e2f685ef1606422457f4d9383c642226c4cd890fce0d0c6c986191609364e1a18d8915d60d1c2bc8d971b2605443108a8e9b2f07a40b34d938686182c3108d91960e515c5474d8986862bac20583470c422a3c305861902ce2c140a88b07151e07fc0f98efa88170d0c2058aeb1b120ff46c7c621161d102e6c4862107e20fdc57e4405880a102c2038abe880b2a242028a8c9b1336241fa83f1151936261a18a8f07f62baa6c1d791006936061b090f087a30f4414686ff2f3e0e8252bc7f114ad35fe0f1841e8d4f1e4c3534d7d899244d26bdc77b239935d60c6810d1281297e1468a5e9ae74b748a84d6f8fde1cd200cc051003135ae10682349acf1dcc2b74d658cfa55eca98422f89e20424258818721f6573ca668091005a08bca504d5f821212c4ab94d5b82f6477a6a7c20b05f6015425a867d220e0b14264942c9a7f15f469ec11309d534ee0c785d4902f1eec40b499b86760f243bd899a9a4b34943794d398bb607b269bc5370f1e4b92691c02b1a4534d610982589213118c4844d33880a2bf2696c5d10b9e43dcb834d2b829a296c0d681b31cb133ce2fd8cf3235134a6a0585729a4f04040484d25842a0a94691c0290699347e02a827b01210bf619c82fc9a3759d48254d19a67a50da107c20f04750f6ebd6846307b5242619f890921290abe1578bf98ce22ad2154c2a91ce20aac7014bf197e25a246334bf197f210342048bf09a2f1e241c248d58d522352687c5672cdd342e047808b0ba9) (ReplayFast.packedGroup 6 0x522c64d876505ad23fe2c789b49107118c64d4503897e1c7c14780d10a06327c32f91492706255437c909b193623fcb8b45038fba26d411f848105e2220c2814991970a2ebc5cf8cd916f51d862e180bf0c2e03b430d83c719462ec463f8c7118ce1de481986fd07ea1d843e5894b1286234cb668c11132257945f196e7189126466388f5124125ca464e40bf81da150c30d8795078e132c28e86a1017e2a645a48b25254225544029305101617a45a29607186102fe350851d01da150c30d8795078e164c2c789b5132207fc1f383e92d5a5a3c21180be93232e145d78bad07ee1d743bc865f188a317c5d588ff866e30c2350cb4b01db16ac2bc80ed16ea185c35081f3214e23fc47c908b26164a848c08991190123fe2d585630c611a862e18b750c2e03b430d8795078e16ac350877926e2250c845977125122dda350cb93173617ac31788ff11f2234c84597ad23022ed43508bb896eb03b430d87950b56132c28e8b75080607cc8538c592eba300c76587e08c6b201c31a4c5983e60f1c62c90aaa14f07cc20190a6a15716ac47c863498b3422c20792a118b12dd62a183c716ea4ad41f695ed0e4a2a7c9b889432116460454e4b75878e2a7c9b88943211642f45bf977126c22dd2076c61b154207cc2e183c70b5631a4bad8b56817f02fc07683b1036d42a622c9208a14f17b431888072621317e3de878524f2460206ec72b01ba4bfa61fcc5f19225cc461f50a3995230da84ec52514c542561f99716a10b0e5c04850398f0a4dfa81bc38d188506ee2e48795281e5d0c1d481bb2ad23e5a62ec70127051b2684e96bc8b372aec5748b1f0b362d421b1c70306c61a0c3644c55977e2db4b738bf48d1f31543478c5ca06717c42f68c7086c7010c9048363253d3f2613e83629eb3461c17a4f4fa84a4e944ed404580a20112791c1a307cd002600483e69de3063c8d34e5b8f2a172438d41bd9eb20b841728e7e83773c8c72d81bb037a393a72dce5b037e3bc2791cea31e4606e47a74ef3888e12742454495892a3f2271fce3f05c63bca66ec21319b93f267e48ffaa057231424550158bb6386a1d8c12b03520ec4a075011835607fa243c92f090e2102489c119122537f62a190ac92e31bdc6fe46a78e0a1a9a44fc05512e1047e08f889e922705b44894875809221d2803c26127553ffe20091749fe705ac9f94f11820a3c426f0c16b1bc137760b98ddc9acb0a046b24cc189623302669c27f19a51c463b5871094d70144535400382e2000a524c02f149124d601e89348e3712dc023468d8e361a32090c0f7024101ce21e80729d5b3ab47d481af1ea53fb65818b070bda2c327f4ca9f153217b454a4d4d8806353245bc3ff116d3f9e1fa97489d4f013c0248ea69e4f013c79346c98d921eca6d8c16b1b613ede8078f0b06fa3fea261c4c31f6e403a537c69b14dd3f76708805b21b13f6e70882ab1ead30e604c8c389faf18a426890989d0f03cc07d8e8697ef10045fb44c7a7125394aab9525098e5bba701c0f301ee380a050c4f501413c46a5d93ee9d170fa41f382cd06e9380607b80b69bc73414847431386263a2c7884479806211e2230c46107cd2d966f18e0096c72dac5b185f116c93f56bc98f8a86cf0d9c14093d29fa335ac3794cb78fd232da7e5c0f301ee381271cd00f1e163f4c71c8ecc9f9310cc8074fc7869200d25cfcb9f175e17c45c64fbbac522aa41eb8b0c9f73084412a4f419e8240a2050c0a101853ede7b884331ff50c46188980e9bc703ec6f14faf86f22a1a7a0cfd30d16407a1abc3571f6937ee6fd8fbb1ee210e47fd4f399e823ce478281bb1f2d3d067a08f4f036a3bc27a0c1b125093bbe1b587b29c6304649c64e1b9c62386c72d81b31de1391ebc090289c3706bc0d68e4e808b04040224d2b9e1258347a04a5b9c8e3d124c3ceef1a56261c52d468f8eee4a2233bc68f0cee386c8064fab87820fa272cc2e51cb10d8e1b1928e9f03398c7c08f89094a3962006c16f0019031e04e80c69f4b433c69a83749e4f012c7934f7d88623d9a7bdc6e10dda13e27b1c8cb15720f4c5734f5d875a0fa27adca5d2131386e1748fce9c1b01ec03b85d49c17383c70584371c1900361bf800c9c33386c21c8e189eab062c9e24de5809637927a8c4b308993d1e1a283749ddf34ac777425980660962164c2c924753cc62ec86f29ddb0f54586436590fa0d9475b4e21887a3882347c68f0ced397617082e51cb93b9e1b782d69da31b8437782da8d0f19942b58ec10d0d3b1615d82cb0de519c6338903308763fe2761c6e10dde0b62760c18b22264f2443e4ddb8dc64b3a6d1cddb1b45305e09580ab182d3ae625684969d6f062c9314eb5841a08ea5bfc3e516ea0fdc5bf42cf859e4e7a759c6e32c913a7e01a8a1908ad3a2e0ba93e89cf3013c02680491cf1397eac393d31cbd3a0e13c8d349bcb013c6f24da39b463ac40b78eb89abb097c12d8da4800b13740024cb7876e1dd2101c00705a632dc6c68d99055e35720dbc1b7040539f633492289ca306ec7984d37a89251ac88e4203840634dc72881bf1dcd376e0b98dda80130ea43ba400580120014007c03f1022207426e9547001e49ea002c81d000939d673a9015093a407273ac4a50942404272fc66b0ee919c6b1a8439200d11ae01e8671094a11aa72cc8751046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x453a1edcbbb0bda2e921d9c00708d627446b443b1ad322d2a1b1c3451c650d26264832286631c34a0d43238e761bca15cc103128d083e3a186f283771284252906c81c31cac936875081873ba472a81b31e5d02fe05f8f6d01f2384a05fc0fb01ee387203ec4b72ac5011e00384a5093a37aa022c5c70f2a170c2e48045008e02fc30d86171122008c0a2802100ea0c9c061967100a6001c33287cd0bfa176c070807d131d03865278a6508c628ea05fc04711220114023861b03fe1f3472d8322808f0ae44cc82b90b8e170c0228fb1000e1dc42e487950376186c8bf861713263d5410780470f5a07fc05f8e8b1ef621c46438a430aba33b2023c6e70dc2011cbc187af01c252020ddc2b90b8e170c02286ef0ee21b842e487950c0a186406f81bb0d3a0f1c3778771078a0fbc197c6650cce2d245a38c4516890ae62e385c3008a3ec437686650cce19a42e4861b0c3207fc06f82b922fe185c249832f00f20084011805500ea06a4a8783ad2e8a608486e92a7073652043d48d4d291a26fc12289c0865f011415c85c322fe3d540ca86170c32037c30d85c71f621dc433285c9078e16ac4c9832f0f5a02fc7458f7b0ac63fa4201850311421a3a197c5c70b920ae40228993041e186c0ff83238dce1b843a883118f5e520215cc0450c3607fc15c805300a2176c18889628573170c30285e9008a186406f85c70dde1dc437086670b921e541e385ab03761a7430b83c507de18bc47d88f9100a422c8c0909322ca32020ddc3e907ce083c279852d05ae08b40484047808e1b9c37087510a5a502205fc20f17d636b203ec6e70ede1dc433286e12f061aa43668019062228944dc89bf2cae26da022c5c90b861e542e380bf008a06ec4f8940f0fea1c1444882b91f920c8c03e832e86470c8c0ddc045017e17242e381bb057326640fa41bb8c3206ec2e385c9017e01141f483c706560b040fa89f3008629a44bf8a6d13762992022c0bf0b921e5402282b90fea0f743828891281e0cbe93783af0f661ce479842b9808a02fc2e487950b8e150c95a832f00ea0ae430b85330e7e42b41d990ea857302fc3ca80450a864ad42e1860507da132c15c92ea865f07d41f6432da0fe50547f741bb8f2a150c95a83ec808b186405f85c90f2a171c0dd87f511220114326861b065a0cc4195833303ea1094aa58053076206dc4b1432d83760c8e3ca940f11860f8a0ddc0bf062e17242e383c70c3606ec77883e906620cac19982c103ea349c44c84250086014c4bf89b507ee0c8c4508195036e26c44dd89be864729f44e181f3064506ee30d80bf0b92171c0dd8ef1065a0cc4195833303ea349caa5954d084a554c02981a9036d0cb618b8795078e503c19b83490bda1de49828943129e42f44598363212a3154196832f0122554c28289e086c72e244bd8c32869331ac5f48bbb139e314a107c3e903eb0cc41998090817f18642e180bf1662186c20781ff0e0a1fd491b8795281e489c2e189f1017e150c2e485c70eca4ad41ef83a906920d8c10783db04ba59bc47f81f50806491a47fcba5181230945ed8c8b19f60ffc10d8f568ecb186c20780bf0b86108c3b28b38881f02fc30d85c30b56103c59887950a864ad41e383ed22be2ce454a840303e6140c47f81f301da2c4a47fc3c7099657b438b87e112aa256c4028807101618c42f4960718622cca281c1f318ea3b2c950440f817e170c59880bf0c36170c0dd83e707d2455c2078b8317462de44f28ba0881f07cc1e390ab0b1e422c20789b52f6506ee2a185c30f2a29641f383e922ae2974af28c3e81db1bf42f78944817f150c30d85c90f2a02fc38287f5281e07fc30b80ed03764bc4ba183a907b62a6490981b6837703b43ca861b017e1c14a0783370fea48dc2e483c708460f6c0dd850308062c1c5a38acb13965c5a281c3c70c3602fc38287f5246e1e54a07833701da06ec2e4842307b62e145d6903916cd06ee2e480bf0e0a1fd430d842307b603b45d88cfb116e140a076c7950c3602fc38287f5246e503c91385c313e2150c2e485c701da23fc95a83df25e20ea41b1820f07b659bc89881f5080607cc0dd41f583ea0ff42008b6083eb3b240ff8fc520c23fac7cb900f04d201340fb81f5140618046838d2091ff03b430d80bf08461d963b2840303e6140a3b2c7950b921c143fa940f0c36108c1ed8337246e0f1c5478a9d20722a221edd2370e561d44366801924d903b63ca861b017e185c0ff940f0fea489c2a185c90b86171c07692b507be4bc4ba183a906c60f6cab181b68ec30ffc60646a19fb63da21edcb95173a2dcc5ae83db176d03b630d80bf0846171c2e487050fea489c0768cfb0a060fd458745038c3607fc3fa8f9681db33ec0ff89c701da1cac3a8909d0a0503b65c48b6d07e603b2281cb9d172a5e0cab086a92cae2eda076c4251f2d02fe2a1879501da02fc30b8503256a1a845a48761080623fc4a48943112a422c9509149183e31ec3ee823f243630da3b0c6a10c3603b405f8b490ef21d841fe8b7a8ec3186c5c686fd0c2e2e5c38f83c725261e245bd45038b8602fc30b80ed0a86186c1e387611322100c28187790eca4a844aa880511ff5aec58b4765a146315a281c5c30f2a171c6378c6518fa1c7c2818c0f11fe327c32f914912b2481cb108be10e1257941498f512412) (ReplayFast.packedGroup 6 0x41344da91ec8d1f3e1c2bfc3f7208207a4b5b857f1e3115ee8288c9319460fdc82081e903c61a3c78c857b0afa42b482684ab236d1a3e828861f252a44a40f4904d0afa3c622bfccd920ae546407d874f200915ee6498c6f190e15f482691292092482444143498dfe335a0fbc1a5160e0d2415e81f7034a15ec2bf8c950c2631a4638861f21125f1c0f1819d03420774894846d006a19e460883f3207e3c4c2be903c8cf30a6cbb0457f87ee187c5598b250dfe1c7c52f457b9926328c207861f18f9103e5f083f72d26255484d9221188d0d260d28b07057a07dc0d287bf0692103c64a861318d231c4b47908924be30440ca81e303ba32741f9963f1b6a40fc7898777114615ec2bf920123c5103e1a482bd0c3e07dc0d283f72d6e065420788712d1e30043f0864d92aa20144d6880b15c2140e8ab8b44881f1c2429e908921321bc426b84d529fe1a3c20792952a6251f2207c53d0d1e5a6a1a4c1a516910af615e81f7034a18a43948349179231846338c65170a460c4aa880526a2202c62d8c630a7a3f5c2b887030d390d2615e81a516920d245ad8bb1174e0fdc8b583a592aa426c40283d0869306940fb82bd16920d2467d842319550d26b5b81951fae2acc59d8b31230622149a842bd8e1207dc0d286290e2e1344394840f2bca287c1448195057a2c1c38484d10e52287c0ca96b7176222dc67d8f7e857b324c6328ca3175e303c3c386c9074907deb5c81a5857a06940fb84cd0a06068c31487290c9a0d247d48a4108761d1c813464d8e9e1d0c529962711da3db2281c1a320a23e1c0bd85e50c52415c10784fb0a3a142c288874f0e920ee4b00904d1d4e3a548029055208238a424f82711cb113261cc908483ef069415e8fbb20a23e1c0fb90570e9e1d248029055086a09c42539041084607a40f581e31e323a547a58c3910962324ae286b50cf2269224cc399072e171a216c76b0f610f6e53187b0834b126426681a30bca18a439481a5099256f43a78743257e28ac1ed87391ece398c1728600834b126426681a30c521ca42f28a2f034a065428e85210a4a10b42b1864d0b9215c47f48c69165e140c57845c98eb249a2216c74f0e86083c51583bb25e610b22e3c52d0a4e024224cc2bd09323eec2644499857a1e6c30f8fbb0e761d0c44e84990996422452585c88933126429e85c68933158c2f384990ae2171a24cc4d512ca1d3c47f93c30f421e4c4b0849919fa3e0a4b2c08d2e3523fe26a84d7252a528425880430a66021c0428965045625ba44ec74f03c6178c1ed87391f0a3d9c2188f730f421dd46c085711d761564617479b857a18a427d84d10e5223fc3a787490e86083c28e85210a1614443cd8fd70b8d1e6e44e80c90bc602acb63802f023a048c3cd82a5198a37946d1896105be383c8868f8092c318b4b5148ff9f760af615e82d9899a457c0d18628857b1c2416c82bd1f0e415c3a7873b200a10f421a903120821e8438b861f03c6287c26585e11bb62974613948a8e2f18a4b658424857b0b6438482a711fe06ac4b0834903c607a438b86f10dd2132c26b94ff057a3ea47a98f2d1c6a07dc71847178692078c1f78709143e5e3c38b873f268a10ec813496185b21c244bd86f10dd2132c26b94ff12c20af4980497b85b257944b0d78f0eca1084b1388ed1f25251e1368d068d1f1a3c2b748ff85b223fc1a484252d1e0a4c980947d22de5ba247fc2d90c521344af284252c4e23b47c988fb916e5402476c42f0e9e4032450c29500690d267d4842f20d10b6616c83490b8e5a3c2e4cc690b92108439cc4c907b63dfa2e4c3f71fd9171e2b18b370bde2c4a1a4c2d90692187c264854d0a7a15bc894868f035613240ee81e103c606846f283db1f0a3be47c18171093e15f4adc85b90e9e1d2487d88f11ece2d947c4827112450f6e316903f086a1d3c801434985b21c24314834909a21ca450f81950a3a18a426895e5084a171c7bf88b712c20f6c85b8b628b8f18b40f9903f07b610045b143498a7a15c438488a085b30d24384978f0ac6172429e85c705b218a47eb87292d8e04742b842d98ac61724384861f0e72426437886e909ae53fc15e82d9066614cc25892948e7317940f195e50e723e5c5fb83f7080217bc5fd45c78692158c2e4853d0e1215c42e388a18c523f5c394869d823a5b1a2e3c3490ac6172429e856f0b8e1a3e84c84d70e9e43ec6ed45c99fda0f3459b45c783c607842f185e50e9e1d24107937b052a0b4c52885c70ae2246c216c69d08571724216842b1ec917267fa84371ed1171e2e391572cea1a3c49e845686931474314834909961c2484490ad143e1dcc3b5854b0a921bac2e385c9006a1cfc9744349af1e0d24b4781e30e723e5c3b2c3f708022b0239cc62d085e419a326cdfb0e9a1ee21a4c3490a3a18a21a4d78f069207740f081e30bc606740d0864d14a21ce496485c68e73149c1a485e30c9a5a3c26c82a725921d3c3a4852d0d1e24f412e8d831bca43ec1698b65045a02440b483991b4a1a747f683f71fb91a76316843b08723fda347c7930fba38dc476464d89960a54107434989961c2484490ad143e171c3b9876b0a961bac1a485c9845258922e3c9971fd9141610b80428a0707cc73344c9a0a618b47c54493879a2c1a235cb3b15c22c1c4cd8b4a841f1cec107440f8e12)) (q (ReplayFast.packedGroup 6 0x294a5bdc78b17d91a9e3fa87250d4d2de620690012e2d2dd612483f906720e3444b4b7387f21c7496f4b6d8dfe2d9e18d828b05652d8637f914696bb10048b946c18d525ed2351d64d05ad094e12986c10d452d6e26487b494fb060c9fd437b88020dea2c2c5370b0929b61fb96929217118ca3e86a9121516163df833b0f024d921c0c537090a1e2c4a589492336239cb2f893f22420e0435492510b09290635c8a41251929563c18690944342f41f9965d2d99272e30681168a070cac8dd97012bca555c8678eb2857b1e3c12483f9233a448208bc621022e140c15e872f95c2159e1ee8256857b140c08b8b3b16960af43de861f164a492c4ab856716621fd429b878115ea2b1419c9631168d159e0d18a548a07045c2818b0716960af4480967315661fd45628af514422d1a281c1170a0614161f182568a072b845a58b0716761e1c08b968300822b2c15e83272bca5a3c26889ca88d71cbc3514117822e11ac1a18b4916962cec3c381a32d2a58742b38acb15661c8442d840106360a2c37f8959252621dc3bb82b30a0a2d12235cb4908d62acc37f8b0716960fdc52f871f0c3e2c92235cb07022e2d2459d8b4b2d6a0fdc8b58955100a202c281411796922d2c59d878715c229b42358567022e2acc5a48ae10ef60fb4b298acb2d2e5aa21d8c76d0f69045e1d88af50ef62d2c1c6833916761e1c3de81ab0c3e29a4b6f8c011886283c4ab895528ee03ec44688050da20d6c3e3811723c529b60d1846b88d62d2218ac53f2591067e0cf819b082e0c548b34767871a1d9a534c1a3033e066c20b95e5062b508418a4a65833e0a74bb0431589ae135418a803493971cac38287f5158a272ca3e4a598a6e0b62346c4850d19294e23087d491ab2354b0c49cb8d965e8a496c769139511c62388457215e1204354892c902f1dec40b4a41a25251aa51dc5fb2d5d28ae14e96f48aeb139c1074567ad0258741a042bd8c420af444885672186187c2fe972685b31e0416c4567857a28ec52a42bd8b560af4598861f14810af65158a3b0aea0af45a48ab30dfe2664100856707820a2c20b8aca945715d415e8b4915661bfc583828d0acf173c5a587bd167628ec30f9099164a12f428a89b5168e58ecbce42bd969615d45a4856724122d143bb861f06820af22bac54d16922d2c59d8787035629642ba8b072ebe2b84b40877b15ea0ec41c6833918865dc44ab895d111a2254459835b262610fc07d95428aeb266451d861f211214f48bf9099164a2c5c51584d50dfa15d4a508a5322ae1dec5704a5996922d2c59d87870bd2159c9048b450dee1ddc1d892ec94a72d2c59d87870e3e5df2515c5cf0ba2187c844909914561b8c3748a5294ab1fd46794a3b8bb6224451d46c78bf6224223ac4750d8d290659d8b4b0f0e2c94925895711ce449c2408a4094a71e7c3d19782949f26cc8224a4b8e261f42520c9b5090a2d1a51dcb49169606540d18b072d725ada2b0c77508de158427c400d81ea00324e3c9c71ff928ae29e85691eb6498a512c1af274d27e66ee8ddf1d7d27ce7e580f11cdd27863b79805000d273e51885e693971dc43b78ce6846b09fc11a49c7a4623ef46f38e2293870f2ca6f49c1896211324dfc097013238124ddd3f1076a0a8c09680349373476c3a38976936f043486849b18a3a1ca4aaf94a0896b12d468f49a58a8a00b4ad848b7893e22da4cdc11504a25912487cda7058600acaea442b88563dfc7be8f72885f243c804842f201d264670c843b1c4125ee61c94432a5125be1be89f892c35eac76a85570ab23b4a47fc55d1dc523b625384a120f120260878808913b05c444e48b7894e3e7a050c1090142573a44ec17d1ded1e6e3cd8f6b1cd63de4780800d1ec122160bc816d1e1d220e17282e11cf5166e2cd8b569013202476280a090e34204796857d20fd15be3b5856e8aff10142bf8ac08fc31e1c3c48af28f3b1e743ba47d782124eca3cdc79b01f603cc742479b9ed603d47354759afea5c64648473982de3c0238bc7790eee1dec610459b8b362ce2199cc750666301a113c22706e11b261b894270ee629742f34333990a30f43878c8c865f09e47dc41a5866606948bf8a330c5245fc51989930ede1dc43b48ce70dc21f5c28e832f1f76371cb538d4a865f1b844c987d701be1b241958bf12d720cba199c1a522fe28cc31489930e2e1b843eb83331f751c5e6e18dc70c5a352a34ecdf91bea18b46ac4333a2fe147434e86c90666148426498008d9314748bf86ef0dc2585434e822d0ede19a4a1e8a5507321484292954c8d3b516c04e94f08d1f57ac56e457f88020ffc550457b83461332207cf031f3a15f47d142d986760f24b2041a584ae06920fbc53d0ae106960d281f7099a0b645a48341034e068c5178ab316962cec54c918312aa20149a8909f10162cc45708b450ae24a544b7822b00850b6616c81f6857b2cec5928b450f0e1c7c37b947683ef06940fb82bd0af6103c5e48c6118ce319448f89432116492c30f8c56881f07dc0d2857b26d2371415e840f192a328c5f1861f18fe1a748949209252a327464487770a6e4314624440f9f0e15fc30f8c93081e31f22bdc1a5160e0af430f81f7034a5ad42bd868f192a31fc34e91292092482464e8a05128642f494a8c8908c631c4b4784ab182246dcbb3963e8d3b) (q (ReplayFast.packedGroup 6 0x3fb4b5585632d6e2cda101c011096e036400a80450ed20b543d9820317390b5618880108557005400882ab0f5a36b2157ca330c510aae00a8df884770dbc11d4225a99a525a101ca072a6e45fa06cc63f002101162e28044802b17a40088769002a192c02280d90e9a1ecc3e6820281b303643e680110c9601142f482038b56080c3f880de84071994101866723022d345a38b3f16a618bc3c387772531080e4aa895b100a201c317969081b3520400ac0150cce19a400880452eaa1ebc3d684f9000e11643328d850ce630145a640158c6e0046c0080110312036461d801101b254dca6586652b1e3b4410180152329080e3d5874d03e336746ac843b1b9d03668bf80112996199406c82251da207c43d580158e9e0054186820283e300446c294cb0ed21ec43a680d9044a07c437087d31da21bbc3b88c7e844b03640c4836b18be1f349378c2a83e3001c01f8dc31a6231f465e8d631b1a35e425182ab009a29c206cd4cb0dde1b84a6a8029125a29dca9c82d52329005676880070cca0aba008c00718d6005424c869d0f5600446a98ced18ce35546ab84a301b208946c28a6b1962350c66894c904ce03c400740d9800e354c25181f11a121d2c69f8d5080231a743d58499002a31ac06c82d700220c9c624874f1d850c9e3d58665064e1d3c10143279da21eac186c43b1785004624c80d918d6005434e822503e21d2c44e852b05ae00443d58007007e11643b4876f0cca199c3359609064e09fc72f934b069e5174a62880d10620c341d9862d1b8610ec6ca43b38cce32045a343278dde1b8416ac74f05a90b5e44887ab064e278416b4327ac120c9c1d944f9800e11643b4876f0cca09fc1b48e5e861b001c6f78d0127ea347216bc00708b21bb437084f918c21d3c61583690dc21b9c37786670cd60b5ca2e83e91eba0c3430087f101be100461b43b38022278433286670cd60424112974518aa58249d981f1054e13643a5852b113a1aac430890d07662cd43568b32921b001c01f8665121a20344f689f5169e17b46b648619bee18b46f846ab93c219945988b45167627b4430469d8932036434e89e10d552f0e0038665197a358c5fc8dca8d4701ec03a85328933176c00ac01522fd072e0088d4501f232c200ac01504ae0c9c4f080d918b21da433587cd19a61ec43a68c62802b278406c860509b231643778771002a0f0c24c8fbb03963b0a24cc0071a96370c67c8d31197a156c5e1401593c203643028c59002a1d3c2f486650cce1a8c1f787e701be30ac24c89a3133a45344d44c2b8dde1b84a438c2a8d471bbc3b886e1078a1a8c7d540158ed21b9c37786670cd61ec43a6828718ae517424c8d87134645a400a89789903001c01f852b113a4d642ab91c698f7168c0b24c61800e1994b588b309893001c22c86e10cd609fcae14a2783d2518a355c00708b252a459840d981b21da432287b481b303640c48c811876062432786aa81b319143b7800708b2481431c8c810ed21bb437087b10d5631243e8874d050e060c1cc84f918ae148c51380d918f622746df8dc319f234544b08d3e8d571da433387b10d520a1c2918529147e268c355899513125ee44c1492d821206246308941125a310a643c99d131e118c4c1489d913a001a640c63922fd1846308945098ff0f0c7dd4c7d9a9605ec6e14c7b800e1994465868f169e118c58e4c71809e01246704c6f8aae47ca635ccff29d9319e00384591ae131961fe8af098c7001c22c94a92fba2aba157cd411a9632c41578d5698c313cc08494cd1281317e3b487b1050e329a62dc55b02693166609832714ed315e51383ec93eb217445d89f498ab0b346694c498a521f5a623d28b2965310e0118077028926464c88e0a987f1fa42134c3b925a4f1261bcdd90c5a375a617cc2f1a8e05bc6844c2f82da05e468840e1a7fa0382612c5a528a10a96bc28f47054922163728884984337f43144c1fa2da18a2608c7cf22a5030e0618c111cc206e477b4c11835e06b47214c078a22484a0d8cc070362394477c4c0f805600840148299099d30362558bc698131cf416441b1836a06c47754c079efe3c4c0d68f48980312c42994bfba15a25925e3c4f32915227624e84a31bd122161088bc68e73227444287391ef12e8e085812e85c30b845d14a6184ce29824d0c0f513412fde1d683e297e31e542e287b497db1e543e980450f692fa60f484c297cf13c4aba4be392263d320dec1bd201e3f4c1748e8897c31e54a0585a8978f2f1c12a4bdb9c5a402c1558fc2978f257c12e4bbf977e2f1c1248be69793127c251906e976f1a6cc064baf8e0a2eba5d8c5911d6d2ebe39d815b8212056a5d2c73b01410b861708ba493f33f7c7fe82e31d1d24ce6ee89f885a30afc16886f28007012c00145958b2a24ca4fccddf13f205c47584bad8556087a44ec17b11392eae046814286a70d4c8014ba787fa1e248f3915a86a740bc78b8e93001a3f8a1a8c3531d8e0d447674ba585ca39da1bdc3f706f5106e20d82f6974751147404ba18afa3dda5cfc08719c91c36a1f82810e1a3f425cec1910ba92e5e84590bd2f292e360ec904496eb1e345ba4b8980ea30ea5bac71d16e90af619c838d05790b0602182c12ac1139e39584e725f9067e0d1819e96bb42345ae44e789ce22425c2c40116ba42349974b838bf6) (ReplayFast.packedGroup 6 0x447cabf49c39386333a551c1190706054a544ce7f06fe393a4ecc50b2445228613b88a091ab1dc468c488f9e2a308a36ac1130aba04ca368c7bb16c10cfe1e9906b111e0cfa27fc4ff11ba5da21d9c3b31e3508c611880428d9f011460746878f2a2ca2300c5350ddd0d6e3ca83431651053e20987890f761dec19c83d5071a1804ad4929b10161f143e386cf0da244cc5d3895712ba053c446889523c622cc9ba835b243642d41348209043e154c9d193fe8c030e341ea877b2a4210fc367945f115d1506bdf8f96880b23545658ac10a82180456883cd080a250c9b8924f10161f1c94d8ac715862b344ec85e90a7a2e6492f868728251016560860115a20f342028b9715a5180655f87f51582101456983f711aa2b2cbb88955213648845518713261a1cd48d483c7157a2b1c36a9037159207cca2a44058c4218645608abf1512101456488d5159605443c88601083e07fc0f98c411df52356a328ac1289615046548abe86f74f6c1bd48a188ba331a1bdc37b11a90a6614c88a08273397409c4c6787e2319a1c9c393161d2ff6384876897eb4bbc99048d597ea0fc45fe43d9879a0f6217ec33911aa0bf23e9c3c70fa531c60ca92ac98db4c8457e4c6b96f2109a633c3cd2c95318e1d58dfa8ccf0f9c33383e898c3281c214468d8f161a3262fca2b1219090e5a18afd165a090c5aa4c59a4260c261848b9a981f1e543da835d1651001e0038c0e98af001c9f2415b800e056a60fc007183d15d600385749813001c604470d800e1c322cac0070b290b4600382d09763001c5d84baf800e2eba5d2c007174929f60038a7c8ac3001c2b04503800e140a624c0072a9d26e600389b89883001cb6b4679800e19e261dc0072ec1202600388088f3b001c3ce40a1800e0282107c007041d30de003916e985f001c9794c2b800e5b1a004c00700110c8e003832286cb001c1b24c29800e4bc2611c0072ab9306e0038d24982f001c6f142c9800e0b22064c00701910b3e00382ce980b001c7604bf9800e305a5f8c00721e52fb60038d7c9787001cb564bb9800e3622053c007014d2e6e0038d048f33001c3cc4b89800e353a4c5c007131525de003897696f3001c95f4b4d800e5d72162c00705890ae600382b88e23001c388487d800e21f24d3c007134d27c600389f08197001c0654b29800e503a538c0072c4929ae00397428bbf001c2ef44cf800e133a52fc0071e75293600391669493001cb474a45800e2922055c007015528de00390ec8e67001c3994a33800e58e2506c00721d5281e00395e493eb001c8af49f3800e57b24f6c0072b7d16de00385b693c3001ca9e49d5800e4ad2284c0070a110bd600382f49397001c9fb49c9800e498a4e2c0072a4d04ae003812a9383001cad04993800e55224a3c00729b524b600393c2921b001c975459f800e167a481c00727f1227600394029133001c9df4885800e5012237c00708dd2186003939a8fef001c8474775800e38ba3b8c00722251dbe003910e8ed3001c87e474b800e2752379c0070de51bbe00387748ddb1e545ad46718bc619c2373c44709151b868c08787167d1aaebb88aee81cf059c0b28029010a039a34ec9032b5919ce6b283748ce3001c65b45f5894e17d2335cc4122922ca2334c709254e282482346678e120a4c1958ee7260112362468bba832705040c94665800e1c24b0e89d5254d192e003818924fe553a2e9c62b139517168a28600820345e400381011eb114ae1fd90a489f30fdc57544e595160f5454f44bb84f63e9224cc3f7151d12365cd8ba916d62df43878bb882c3001c0b044398e422de21d9d6ed2bf10e9e179888485af0b5c5f64327815e27ca188c33d074d0c361e696b681bb0cac06e4203811a080a16bc7f717e101f631f807c85ab195ca1142538e62094a157c4e513810aae01c8a70848b12bc4e4423b893e2832112c1ef0ce1080e04784ba83e3127c24641cb8dfe297a06fc49f1a7d03662ab8c6c808f40ac4004015821e12dc51b400f953e0f345474007800e191c0078b89000d00466118c1b08c630a2007c00717d6001c3b4810d001e1edc8ca818d2acd003e0038d753001001e003874f001d001e00880071ab2373c21c8db28023003c335866728ba0a0c00887af03221eb43b4810f0e36226433386731345003e0038011001e1eb4a6b400f83e2001e007874f001e001c008818b0ed21d343d98eef24dd001e0078015002201143b48a07000e1d34023874f0f65011e25b85291739001e00a8a070022011400780070f5a011c70688912faa1dc41ba899307cd011e00386410021001e00a8a07001e00440228769000e38340238a450f65011e3a6800e800f0054008800f0ba6281c3b4871b000e1994643400f802a199c3348011008a5d54003845904061eb43d480df001e3dec11d948d292e19943338055134609144ce400f8406004402280d9096e037c0c585d50a9a199c33497550f52011c3d682ab002a001c11281cb001e36bc6ab8cc91b3205e41378004801f005406c82ab01be080c1128a4d0396004402284b7031617542a686670cd25d543d480470f5a001c01f876f0cca45fc4e28d2d276e31c41b78c2f001e251c659423b8cca19ac166823a81bf080c155801101b2005402283c7140e38343f887f501be0b5428e82af22fd0b568bf8993032a)))) (q (q (ReplayFast.packedGroup 6 0x13c00f838b04be022c1ab81ef02f203dc2769017093a2744090854d1e8a4f147cd8d0b008a37ea00fcffb050e007c4d889311ee209fc7da803d010e023c0458a171fa6013412f835714b6405c72380c729162f1c26c84f52e5a409c4af872b25163a2407981c72446519c222857908ce036445d9023101a165c0b68f0a838f40a480f8f41088e1abcae68466818f3fec00f8a5b12623dc40d584fb04fe0a1c72389b1010e40a412f851d0e52527c06381c726623d14744935d104e232435a4a5b86ae357c3948b98936340a41ab84a50942405c80f8d5f089626c200fcffb12623dc413f8fb5007a021c047808b142e3f4c02682872052387c00f8a5b03c607ac7a28e8917ee129c25284a12046405cabe901e97ef03dc12f8087011e0d5c4008121104613646f684fb0a65296e7b8816d05bb07a4785401f92623dc470f827f1f6a00f4043808f0116285c7e98209050e097c0d5900f003e3a2416e81e71e150b760d5825f010e023c0458a17050e09fc7da8fd3041200f44988f711c3e403c00f8e8901ee40a40b682dd2046546c4208aa306f307847a242dd82da05348078e1f01ee0a1c8148087011e022c50b8fd304fe097c1ab82dd1c721534217804517390b767da803d009a0d5c16e9017094a248c406884110ba2a8cae08f452a6e0de2525c1e71d11007e07b8fd3009a40a404a82e92a5e209c4359401049a0e0c3448f411e16007c8118a1582f65c0a498c35728e5246628882b88c23001c81345bf83a616660ff835786ae3c2c30881690b32408c0bb8ecd0236181c0b145998c220d5c78586431ee205e40b98ffb1d9a046c2cc86110c863dc41ab8f0b02e63b3408d816902c516662df858d8b3216344a3473181063dc2308c6110c7e408a308c3571e161cc43088ecc920b12e468f489981323a22398c639204e22649ab8f450e620d5c0918f0a8e6318e4813855906ae3c2c3158f71184631f439897a910ad22661ab8f0b0c5620c442a86471ee2308c398c81303f1071e07b80f31c3e4cc474441238246071c96243578c8e18e41ab468586da34da2a9c08f04be12442228da8892b13eca9443579ee218fc1ab9023202e181c24a43579ee205b440990270c5618fc811855709460d5c74480f303f2215c47791f286af18fc8118f710c5656f42888f4506ae337c70f85790afa4a2c80f893d09561cc428a95571132549225dc54d0ad6049c76644958962409c31684951c3e13c40418f45087e407c24f857d19be153494e844d0bcd12561ab80831e890d5e813817b102618b407b81f910aa0d5c80b883110a620ec9ab8ecd0c223c2c08c95512a3e15e480f843f8a1644a21b2d0270c5a204c54c43578946155ca96408390260d5c22993b71e16020c54581e3087d020e04195bd1d1203cc22993b71e1612dc31583650322204c24a81e3201e102c3b785d5072e1e9c3d7854d10fa1bbc23790291d9a38e429f9017094a36c49c7826d157a3ed224ac453096e0d940c8881312c6125470f809d2c12042487d92c10122250454d827f1c8d12564099027010656f474480f308a64edc785835706ca025424a882513b60b7c25d881d106604c476695371b0221f461f842e897750942f585ef152a1e5c54f4495a3b220c4aa38131202e4f3c766408388a6020c409863f1531020e229835706ca204c3068ae1022e15e424a8ecd185a3c2c041858d0b32403c20586ee892b246c9e787af0d0a391c5a24453892a114c7859027204618b40bd835706ca204c0f181e11d1203cc0fc8855106204c47669537085d12562298f0b204e408c316817b06ae0d9440989632b7a3a2407981f910aa21648ec883102623b340c4953712363ed4a8d90291282042470f83791429114e1b281dd02c10d5e1a78357087e3c2c9db8365087e3c2c8788ecd204e204c8118559262e26040ee8a94887f403c1b290f11d9a409c4098113087e24bca74857907062e7c6138fd3142e064481189050c5a47dc80f9017289a43fa21fcecd06ca409c41e8831024e15342ac9023032212dc31f85d5008a10ba1abc365069e43c476690271026020c78581e306ae20f441881270a9a156481184b70c7e064454c85d50bda01143ea8a9e86af204c1a7836501063c2c1f790f11d9a0e2c8138d9f1b3624bca74878f08a6154c2ac8931204622bc0c8843f12ea0d5a229c365102643c476680831e16309c497857903c605cc8138a95024e20d441888552b7a3a2407981f90c5a408c0c887af12ea40a47da8919203e142c229436586ca12540f7834f1bf62fdc5258c8e86cb125440981ef1bf6296c54592b90c323fec546915d1e160dfc3c889511fa61ecc1b286bb0975296e0f18494902707bc4098a5b2b7a392a611c0f701e6387cadb8e8890272a1463f85a50f6a308c4094c818a2218e425882b898ff308c0d5816698fb128c24f9017203e112cacf4c2382463d140d78e890a22048c7a281af1d1200a40d595a297eb05b40b98f0b25c63b325d3d2251d112e6608484f10195262e4c587032bad001ea6a8a77178e1c240034b978c8a3d4a5b0c70514992b4e38187f928612b463c78bf4959b4474b7d4ac98cee1012563cafb16ae2d04595870f16a52b0e30690e8958310346994abf808a468a2c2c0990226214c42a88231076211c4189503125e065c09881270f1e161255ed0cf0416) (q (ReplayFast.packedGroup 6 0x405c125808104ce3b347da82cd1fa5007e00b8e89003e15e400c9023019a3c2c2be901f2a16405c05188bb06ae143c27995b109b2409c222855703b5007e00b8e892aae007c42288f50032408c0638f71019a3c2c0b68a5b09e6405c81384a30c5a16ea00fc0171d1203f400c9023019a3c2c0638f71003e06ac08f820700fe24bc489900f1f6e0e0c0888ecd1e8a3f4ca9c90e112a6332ca9240a38032408c0668f0b002e3a240638f71035620f40e380fd029a087403f892f122604447668f45276643c487080a321aa549210ec83d023e403c0668f0b040e0e0c7e981c70032408c00b8e8906ae15f480f851925160c0418388610a1d081e0638f71019a3c2c00b8e89035603641bc41c7838e0536063814c838f031c7b88e1f01ee20f442a80cd1e1605b400b8e89003e06ac0fc81e103d63d14807842f01b2025c1f88ca714f20c2c4254019818e005c744801f003206440a6c4c3023f005c0f58e8881b74f8448940cd9496005e00b8f45018e3dc4041c5db0105005e0e383cb1e1604640638f7102da0654066814d01b60b7c04c80f30092007c0d58357040e212c426883f1052244c06c80d50af208747fd818906da0d841b58fb5007a005c7e995d304b6047c21086bf104215942ea421d89f615e4063801f07160dfc6fd8fd306de09547da8033272a126c2418312838f071c06d80c71ee20f2c785814d05be03cc00f92811ff630e40638f7102da007c0d5884b109a212441f885512260ac40fc8fd304aa11740178fb52c164e542d79022838f036c0638f71019a0f2c785814d05be007c0d581c70fd24a047fd8207109620fc1588fd304aa084c3da85650ddd081e1e582dc838f031c7b880cd07963c2c0ca811902da0fbc0a680db05be02640798049003e06ac8448c3912f64e44425884d0e4620fc42f80d9038e1e3c7fd82b1071a0e447e9825508ba081c7da821d007a4e543f1920b0ffe120c60e887f098a14e422d8448879707a4066c0c7029a065406681ed01b6403c1748fd305be007ca28862504aa50841bd414d81b602640d58ecd022a053478583cb105e211c0cb81e921750f2e0638f711d9a05ccb22834f029a3c2c0f480c7003e2474261414d9d9a04540638f7102e600ec0ca80db013203cc02480cd0356366c0a681ed07de0f2c429885510b2208c41d88471062035448980d9032e1c8c3c78585067a005c14789df112d0f2e7668115018e3dc40b9809901e606ac0fc830b048f212c0cc40178af213ec12082471246005c24d8483088a0c4e248901e8617031c7b88ecd02e606ac1ab8833107e4ee4b22891301b215342d6834f071a15e48118ffb0322309c2ea42dd98723c2a06dc0c71ee2277441280db1e16212461c42cd86de512415382cd29c2387a08fc1ab2046547c80f944d1279036e0f480db018e130c612811b023e5b442ce86ee81b7036c0638f7113ba209c4198ecd02e659141a781e911b2130a06dc0c71ee227744128849013206ac06d80cd080a0c2c7e980c71ee227744128849104e217c04c81ab05ba3fec0e3836b069e0db48048fb5269a07a478581190796065a16ecfd3019a101418580c71ee22774413883f03560b74158c37f01b1071e0c4801f0735036e7668115033103660b6935e818f075c0ec8e89201e031c7e9830b05d21012063c1d903ae036406382112371031e06c82df00aa031c2bc85bf1e1607347a2811903b2403c0eb8e89003e06ac1ab81c70562408c0c78d3b27be3cd42a68e1f13b6209c419883f12de3fec3d3911f0736036c1a78a191fe61bbc08f8ecc8563031c2df8f0b0afa407c00f81d903ae03649fe911f2b121d420e3c0c70b7e3c2c25b90230afa12ac80f40d9803e09540e681d928420764807801f04b646b41bd40c7835607347a280d9018e408a06cc5bf1e16076480781d71d12007c0c784b7021a359c0488fd306160ba430740c78b7e3c2c08c807f107a20c408685ab06ae08149eb8a131ff63b349ab89df024e30b4a8e9027201215347cd834f1f6a13b49b689650e5230443a8401f8116021c1ab8205003e036406381e31e89031e0e383130d5e031c04784f309ea409c158862d2046142c2c7895f092d0ac618986af09e2405c01f82b11d1203cc2d0801f02f2031c12f81ab06ae045c32a85790946554481185971e150ac618986af018e549404d84e9140e0ac2189c6af09b2007c1c581ab1c3e025c18989311ee21d8c40c884709860794785811903310c4e045808706ae0c4c7448e1f0d5e1364063808f144a13ec383895f0c36125a357c0c7010e023c1ab850b0a650c4e1028f70818f031c0e3c9311ee1031e0d5808f00f2021c045825f003e407c06381c71e8a0c4c70f86af1d120d5cab146af81ee00e40bc83570a66298c27d959b205112ee1ab80068627031c04783570c3e522a0e3c1c7039a3dc20e3c1e303de007c06cc38b0985031e06385bf003e0e2c5f440c7818e407c49881ab003e0e2c26c8f0b02de3dc43988f4501b23a240f584c281b33c2c079970b1e160464027825f06ae15e42be90231a1615344e89017097615ac4178ecd10460c4c241935c818f007c0638f710b7e3c2c0b784f31c3e00e426c901f035613b480b81cd1e8a046406c80f103ae3a2206cc49d009e097c1ab89d112461534420951f02aa408c2bc8d0a818f13cc70f84d9203e) (ReplayFast.packedGroup 6 0x1bf4b8e940c860304a47e381a885cf1d143794227879a2baa015c02b1472132411342cd932e0b3216ec72714190b3658682c787aa0f3456b42618e3e034427f41378dfa1c7c3dd85ef249e252c4a1894d11a62374845880709c63eb48b292b70fb604dc173875b1241096e75c93d50f610966384947d140e0cac91b8329097224da125c8a512b24d82123c56d09ee3c4210ec4031865081e2118f7e83df07cc21541c78fea071c0628b3b03de2c1c1fa820715c22bd43c79321112629645c18b30840f07bc3fa87351566071c0628b0707ea2cec57a8151067a1e3c91088a3233e2254473895d070e0e2c1038b4b22921a9c5a342078f2225442d58583118618020f7c72f038e031459d87f503de464c5a5829d15ea0fec990889512ae1c143538a330cd507be0e381170fea2b2c0f793291be619c421341ef8fea4c74559831b05162bd45708339071a2dd419f8b47168a1e4c35c870b2249071e36387f5038e07bc2f487d50d9e11820e3c687066e1fd49138b170a861e54598931d13aa2bd455981c715c20e34382943112122d120f7c7f50c36489c598861904ae2c1c3438337162e1e5454c8b4b08060f1c02287b1181e1aa457083e30f0207bc67790950db62b2c891890b168907be4529207236a448c5a241c795665a741e989d515c1066651789d4823f22a457a40cf8fda1c4c97e85d90fa1033614e8c3a818b045c54c40a3837e268204dc11b0b1a058a012c07700f601e403a80a330420084062809b1d1a009474c80cd0e6a26a41e6897f2c3a4a9c3598e6f0876005c2748c5e819b01dc03c809b07363a32012c07700f601e403a80a330420a9c04d8e8d00aa39fc0298e4f00460094a9c8c55058e38ec73980170412471409893a31249028e702809b1d1a01dc03c91c50072026c74680571d52015473f80531c9e008c2d080cd1c7649a4621836d06d6028c7398e9904c20ef4432886311ea033c737832702da203a067c09b1d1a015c7548c43014615340298e4f00ea4f5c06781710cae3aaa067c09b1d1a01d49eb862b00ae3aa40298e4f17d633ac75540cd81363a3402a8e7f00a6393c03a811302d604c44178835107220ec47a897907063a8c06681d921d1033601c809b1d1a015c75480551cfe014c7278e6f064e298475787af1d56547c0f98c768147127424f8ea50ad63aaa04dc05500a62a244bc40838e52522a013c0452185007e026926a80330c141059282802f00647b880170b3100660418019204612dc00f84bb004d007e00f854d0032408c00b83571c3e026c0c592e31e16033405185d4819b006425b90228137387c00c902303323c2c04d84b70032408c00f854d06ae028c5ce409b83323c2c7668115019a405c70f80970072026c00f801717ea204c7fd80d92ade117c123804b022a20cc41f8811019e0e3c0a940d9903a047c41f80d883330064811801712cd033670f801f0a9a0064811835709660334a998f0a819b046400c90230966009c04d801f0a9a005c5fa881306ae028c6858b9d17ca3fec76680cd02a60ac47e9811f2ade1364687847714f6096208fc81d10660e3406740cd8232025c41e88490331031e04b93908147046400c9023002e2fd44098579008a05540669008804f007c00b881306ae409c54c85eb0bda2a4492b8a9e803f005c00f80f701e6009a00fc019204612dc00c9023003e06540c580c7023e15ac80b8565204e028c7448099002e0d5c0e395fb1e1625ec61c84fb109a207c85695472916387a0e3c0192046028c7448099002e2fd440985790b264e44785411fa04e00648118813002e0d5c25b85d5008a1f547f440c78032408c00f8813002e031a066c0cd1079031e2b48a9481470064811801706ae12dc48c401f9d9a04549dc882f108e005c00f80970132009e5d38e1e803f204c0cc40199026026c08f8ecd00323d1408a801f204e18b42ac9116803f204c00b8357153200647a2811f0136204c00b802714b632044df801f0145009e00c8f45023e3b3408a80c70b56005c80b8f9b094613ac2bc9463004e3c2c04980990afa3a242a2901e818f031c0f78dfa823f047c041c0831e89047e00b835706ca065406381ef06ae047c0a68e1f012e028c6fd854d29210536a6a800700522eaa08fc0171026031c0f78dfb03120db40a694d5023e00a42a68144829b0b4c7d740cda3b22124066409b81ee026c70f40cd81ee270a04dc01701e63a2404d8ca0818f03340638019023f3d1400b80a3244a2262066c0c71026005c1ab854d023e03342d68a98823f16ac52d8f9a819b031c2d58813002e0d5c6788a99152e4b8c3dc8be10c5a12bc30840c79026005c1ab8e1f01ee00647a28097153218b481380a30b5a007c97189151e15028e00b835710262a6431690270b562a540518a970aaa1e5479b853b02c2192c2b985a909da142c6ff40a3802e3d142d58579004e3b349718f0b0afa407c040cac51279009e409811504a24ee200fc5ab002e0d5c2a68f9b0b5a16c42769575190212c4b3a901f1d1211dc0138445003e13ec8918a570f2a18a200fc82d26b900662d585db08a5005e00b8e8906f2005c7448103018e3dc400f8e1f01ee00e4051884923b2006481180cd1e1605b402581ab06ae046404b8763032e1364287901f093e547c420892303d61444ab1842f201e5b3c25883f12052))) (q (ReplayFast.packedGroup 6 0x139c97e8b3d162a12f43bf890b17062cba19dc33b16850ad615a8adf07922bcc1c684c10d4e2cfa15ac7ef0e0a0b7c6b78ab10fa60c6c57982b5230a2cfa2aac9f306c914e62fe8b148a2709c498f450186560a4cb6144ff8a5a081227bc7890ecd07ee1da81fa85ff15c417f857689cb149420b43db895e02341ed44cf9c36003a263c70508711316afd92cd140215c224cc8e716f510e60818c16819f1fbc39582572326033a1efc4752f890c363938bfc86031dec37e8a1a82b305b48ee8158801f0c3454f83011542003c4a1908b2ee22a32186c3df080a0c34545830115421264547833b86760f2421c44998932576c543449986022a841ef84050e420c3454583d30636548454643df89320f7c186850489330f7c180829309322a4c4f084230d4e140a24cc71305260cac39584992e022e6c187449987be0c04550830d151612648b28957112a08fc90d8a8c87bf131454384c707be433414e8baf2601131e2628a8707be0c343958b6106564c049d784c71599131614e830d15160c0455083d3099e2a6c3bf821b151a4dd444587052116456c38f84c4899f1fd4448872b16c24824ab0810f096224da262ca3315250c361868901150d0c361808aa1151a0c342b38a8f051a22a4353871915390c361e38256846717f4448400f84662a44b5d8a95061a003c54383d7123e202c2f485ef15362a642e5941e861b08cc54886fd0f822a2c2728c50801f1f04186800f1016455c54d430d898a08ce1198529153108ce3e0830d123e4aac5438a9b099e42841198a95001e4dc2267c7c11516139496c430d86022a842f68a95099642240ca830d151e2d3426794331535133e18087c10eee202c94d84e52caa2a1a266c795099e15520d3d089034e43bc01044c9867a0e82189c05709890c063f8861d099a1e4418090890e4e1c1c3f5831317f10c0654884c90601133e29d8f370c962602264ca9309921aa4bdc86bb1539132626684c9153e1e442678a910fe61ec454c85ab25121ddc1ab8a9a899f1e442668775211204a439382f70e0e1d2a266c301099a182c54c44cd952a132454f85ed06ae2a6cbb292aa89931fbc382889123522a543058a9906ae2a6c2fe8a910c32187454b88e515250c0630c8a96819f033c1f1402180420c02015c02100550a660108298898b008433440158042005225dc0210dd912be0108b5a88eb00846ba445f804211d222dc0211375114e01089ce889300842bd442b80425b9220ec0210b910f6e01083da882f008426441a58042069220ac0210b8d0fc601086c883eb00840fa43dd80423a7a1e8c02117d90f2e0108680877b008464b43a3804225f21cdc02113f90a160108284871f008438d4387804225021bcc02117810dbe0108a6286d7008452e43658042411a1abc02114ad0c9e01084ce862f008452843138042291a178c021147d0bae010958485230084289426180421a4a100c021146107f60108a2c83f7008451441bf8042288a0ccc0210401038e0108a1e8187008426640918042287203dc021221500d6010803480eb0084048405780ea1c1c39382f70756015a03cc7e90ddd01de0108a2e80eb00843c8819880af132c379405590fa0dca029c7270de5014685c87da804b1c8417584371a2d008e4ac96928043008403a8077037e07ea010c021004a095c4d440218042030c4bf81ab078e07f41f78025135201dc03a805500460144029807900f625e419e826112d20f84a53814307360e346d182f1135e108402b87890526255c4aa889521364c4c1d083a30dae1b6c1488a0f062e038c4c4939121ce23f44d1425991221fd4395825885e307f4396841d13461304202426192f20084061897f03fa4884452919f1102257402b872d083a268c5b9840480af07f41f78057135e26d48a489a2818707f401289a900ee01d402b807900f6105c1ef83dd080a25e44b494a706360a2c5ba8326804307f4011802121a6258c130807500f601dc03c94a700a2014c4bc839b071a030a130c96303fa00944d483dd084600944d4805300a21fb470d41fd84c201dc03a85db2392014402981fc84c3009444889a883fb06dcb708962837f18341024025804a01dc03a81bf132a186c30381fc837f009403b80750af209840fe81bf12f10986012807700ea18340fd4025804a258c4bc861b037f187c4c481bf135e0d5c4d1918112aa426c4ac88dd132a1c3c49c896d1306292453289692bc225fa012c057064e06fc4d78365133206ac0288053230225544028025036e0fbc130851d130617bc6bd931912e60f1c1e6934112fd09861f781bf135e46044aa8805213606ac314854304c21764178897f07a231844b442f1837e26bc2f4914d133a1c0c4c4918112b223744408719149a101406892d3130642244c787790f860c4c1784261a15a1a8a012c365133206fc4d7918112aa20144ac88dd11021c640d58023004201440d485e506d626243518b4d080a034420a8261004a140436d8749041e0bc41dc868b1d410dae4fa851d12d2260c2f7891e86cb06fc4d786090c0e26244ca83571346460c24281bf135e1c7c4ac88dd0a5251644c1435780ae26d2193c9b5134506fe30586210c32265403b8075040a266439689a300ae0144029896303e618744c484851dfe39a47d081bf0fce3e3a189c24912f10c2e38f8348860f) (q (ReplayFast.packedGroup 6 0x548c0354049800236e401f86630cc2352409181ab029233dc0f381e903ba336c6da8d2f009203cc04c81152e761ff441283f32a05052609181ab1a9200046dc86610cbe197408d94510af2164c0f381e903ba30942ce85a31b82336c6da8d2f1b7a128c07980990dce231c45a88bb104e11a4a818a732a5e153416f8d8b1aee05244a388a0824735249718cf7000236e432f81231b82128c2ad806b117222ac462883927724ffc697811122ba36dc2bc86e71b79048e1d9911481cb03946c54001800237040c281630002164c6e0400189620cfc6c581231a920004126817703060742023c6610cbe127c02341779a9201d48ea81031a5e05dc66d424d8246352419f8d8b03d20392056c44b0a1a13bcac4869b042242fc3794001867e362c0918d49015a00046e4828703a1000612f84a7000235dc13c81d1887a3682000c1ab01f601640008cdb03ca039621a8db480030134331865f05c60934433886b1002209c00080d2815b097c045808702463524258833f1b16198c33091d502be05949718d2f00520444092857919ee039401d8da1077a285c6e48d77094e01340e880ad19b6073e04c87fa824712c419f8d8b00b2198c3308181147a048c086825f1a5e073c99b92c525c615e40148111024a33dc01d80e51b420ef450b8dc91aee129c02681d119b603d404c90f483a3198c2a2867b1b79039667b80290cbe19740e88dc9050224146b08d7706aa4e4c16f82e301ca336a0e8c0290af2198432f84a700da245c462848b148a36f20e7c1231a5e097c0c0833f1b16198c32f81d1039e36d466d80f505ca2844413886b119209346bb8279096a36840368dc882c7058c1d9c9c11b990d063228dcc867f1d3c6e64175850605d219cc74d1b910886253869d00d905de0d7800e82eb12c40878036817321748ec865d17ce55d465d84d9017105be251806a8137198c32e8355044101b632f865d04e6129c358406b8cc219742ad846880bf03ec6c582770735016602c8d4902da344c0b98cf7023605e46d0817b1b8201b40b486610cbe1974a28809b279615e42a6856b1b7a151c6dc405980da01ac330865d00b2048c689816b02de33dc6d0950d067e153443288ab0681016602c8da102fa05d40b78dc119ee2f3468940599a5e017c02c86630cc20ce467b817702d604546e08d130766245c3fd8099012e336c4e28cba87671ebc6e4806d00d60e9632f865d0d610ce603686610cbe0ce446383a51a265144a30857906c2122c2cf8dbc874b05c46e083658f5a373219cc06d00d6198432e885d11760ce4a3094911a2615341a0c17108d237042b58db88673198c32e834f06da0ce219fc6630cba5d0448d834f067308846b043299b763af2189c16b0076012c24f8a7e85df00c4a8b411f8b1a0f241778b0707ea0c4c5a5811f15660c2c592861716760e948c1411f8b1a0c4c5a582ef160e0fd41e48493023e10141498c37164a19348b24313823e10141898a49140e0cac384872b0fe248dca3e83290972141a189c58d05de2c1c1e484930356071c55983e90fe2186459d8af502a24b5c451889526420ecc57042ef85de187408f840505de13445bc8703168a071c4fa83410b1a0f245a5880b1286185c845918316750bbe592811f080a0bbc20c82f685df047c202829d18762c5c2c681ab038e0f245a5840322ca255440296bb16620bbc5598341213e202c5708b450686269c3818c1e85df047c202829d18761cac2c683c90e120d94189411f8b1a0bbc5a583c9023e0c4e570814f15e9047e08f83131689047e1e4858d05de2d2c08f8b0706861a1c59d918312b221dc0e3915700862acc1a0821716d90c4e1e4858d05de2d2c08f8b0706861a1c59d918312aa201416f81ab038e202c1e3944f06810bbe08f8b070b1a0ffc0d583c90f760d5c57a8b450b0a197437b82ef00ae0c4c58b8ab305161b7430e8b2485df0f241ab8b450eee197408f8b0715ea1e4417b87270b1a1eec570838d06720cfc5598bfd0c3217942ec8b3b01862b441d485370eea2cc208fc11f073a0b7c2c681ab05dd047e14783c9079a2d2c390811e8b1b2a6430d80c48b0b08fc12487dd168d160e06884048af7275421145778a8616a430d81608a73182c59644e78c36003a260d2a115dd0f260e38b4886931834007433b8ab2049a180ce091c0a06cc70a42b58c5606ac1fa81f303fe3dfc3f38f8a84b301045a182590c162cea12cc25916822bcc58283cd00822d0c17b83570c422cf4007841f0eee1bdc8cb81f3156203b43998b1484b32c140208b4304b20ad42024259912201045a182570f2209641f188c30bae1bba020cb0500822ac414683010d4e095c59f83c70e3222a45794041960a0c0419d872907ee1a9c12b851d0fea240459f83c705822c542928adf0f0a452459e80cb0082256437c877f080a481ca3e93030a010c065828b4106020d241e683f70a522cec52484050e420a3c1ec91910dee250c59e937128662cba1a4c30116822c14558830b0a3a2c8a180cb41162a0c0459e8b0513ca2bca180cb0507920fdc1a48ab109822cfc3c2830122ae2b7a260c6b715e64b846818ade87932c1438f8b2315e6148c6748b3a86770cec1fb870512021fd4353889115621f4c59f865f0a720a3462e8b2286770e743ec8adf0676101439587f51122095c2f483e30582) (ReplayFast.packedGroup 6 0x3684ad68003001636e425880011a26012c02c8923195e03bc2158d8a808f0184001800b1b720004689804b0cc6198432f80631b42011c6a4810d030e543425a8d2f1aee046404b9643200d011e01e8003001636e40008d130096016400e80f7008e05646de837f015a35da031c061007a000c0058db909620004689804b00b2062423a837904c235240778d8b003a011c0fc8dbd01722152030c03d001636e402c854d0ada37140308cbb00c6352400e862d01ee07e442b88ef0b65018e2a6800b1b7215b46e28061197601742a78d2e80bb00f4001800b1b7212c40008d130096198c330811900ba025c6a487fd107a01fc0d581b919b6191c48c4061801636e42b68dc50a9a00f400184b10002344c02586630cc2197427887d71a5e046402e8d49030e08bc14890fb2672358412f8093054e58ba01ec57900790176316955100d2337a01ec00b1b7200040bb8d128007002c6dc80011a2600ec01e803900c2018c02e8cf71ac232ec1178d49003a058c6e0816f0a9a15b46e2862d000615e40bbc57d087e36f20b7c00b1b7200ec67b803d1ac200e465d8163021213c432f899f096227dc23f807b2545058e08484b1031615ac4fb807482a719046e6414b8c7a047a04dc6630cc244ba033c6610cbe15f4245400b8016019c6e0816f19ee0004689865f0136061c6a4801d02a634bc08c814b028636f20a9c00b00ce370432e8661094611a42ab85db1b89052e00580671b82026c330865d0946119c26c814b0a1625920a5c00b00ce370432e8661094611a42ab81319b8a193c6e6409b80ce370432e86610016128c23485571b8a15340b78cf70002344c32f93c51a5e046404d8d49003a050c6de86390261050ea8f93e1029504c6098800b00ce37040b78cf70cc21974251846709b211a42a685571b8a026c6a4801d0002344c9e28d2f023200fc02580590cc6143c2558c0d19b614cc65d8e030132043c3fe87fb1b162094406881914ea0c644ed41318016019c6e0816f19ee198432e84a308d215342ab8dc50136352400e80011a264f1469781190cbe048e27d81f10a1636f204dc6511425019e00586610cba019c67b81231a92195c04d846708d213642a6855d1b8a049e12b8604813712dc0918d49031e043403a825f00ce33dc252849d028637246de886908ea555442e8da10136358200ec001003a344a091c12306ca3682091c43d067e362a033c0191b921974330800b094a11a42a68049831627c425b863f12d500760d681b31a5e56f466d40198f523732005c03f0002344c46088b9115621bc411883900923524005849b00de128c252849d1b8237246de80191b16007467b805f0206042466d8cbb0366276cab282df05c613ec5378d76803b20ec0008d130096198c3308113003a1fec0d581b30126151466d405f8002344c331865f03160de468f8da1049e35da00ec0011a2653a4098838d0f5e368200cc00b094a0ce2005c0491a9222e441d88c110c622ac01f80011a26002c6e08019003a33dc0c5806701de03ec02f81271b1635dc697801505623682033c03f1156002c6e080011a26012c02c807100ce034c6c540678002344c0258059115600fc038825f0016370400e8cf703160e6a00ec03f115601246a480190016370445c883b0002344c025805900ce01c40698d8b003a03f600a8da0803b0004689826b04ca00746b08d771b2236d2033c0491a9222ac41c88c110c60004689805900ce03ec07b8d8b1976005409886d51b420d3c6e2809b09e6243c6b040d384de09c46d087af1b9100660008d13009601640d681b3036a34bc66d8db5110e362c07d807104c609c41348d771b9200646b0400b8092352445588390002344c0058cf70226156c9ff400b8cbe000468988b9118a052c6de803f115601246a480fd1a5e20ec41188c111ee218c0258059024602140c48da100da3724093807104d609941378d611aee362c105869b176e24ac16f82f91b6a336c0da896f0016034a0a5c57d1de5049e331865d00ce03ec07b8d8b1976226c4de82a7043e3582091c03f117222ac0248d4901fa048c0938dc5009222ac01f8d49117203f40a4c5db1a5d03162da85790189049e2d584590bd24a52091d3c51a5d03f641d80011a26012c02c86630cc2244c0d681190af215f43fd8dbd0126026404b8cdb1976146407e938901d207ac6da8aa31aee0be48848d8b1b9203ec138807080932304437803f028601242a681271b82156c67b8187278a052c0918d2e824f063c460886f028601242a688b9118a23dc0008d130cbe197408684b70cae01d469d825f0af21ac47798dc91b7a11d468f812682870004689865f0946129424e8dc11b9236f40c7810d120a11d4093d55500d735dc6d090071ac1012645588390002344c024812719ed012645c803f0002344c02586630cc20124088811d0ff634bc04c809719b632ec035922482470d3c45c883b1182218c0008d130096016433186610cba04643fd8099012e336c65d9525244a0a9c0d581d50446054c6da8d6106fa0db46d04049807e061c45588b9028601ac02486491b9901ae0008d130096198c33081cd03ae34bc66d8119039d01260008d13009601640978ba301de362c038826f04d236841b68d60800301240c080011b72197c0e98c7b25c64cdc4b38dbd19ee15e46e0849f0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x28547f2826d157a3f0204dc2df05d2571c7f240938136003c7c581f3009d020e04181e712cd020e05c8f8b0106289c8228435002a4022041cf8b276e3d3474c81af136641140f4800e809f02e47c580d3009e413c04193171e9a19d407280fd1d32046c0b98092823707e44298823023503967c580b901064c5c7a68675144e4114069905302f607e4429882301b63a6404c891114e654bc16f90091fca0a0ca3696d081b7079c0074083809e413c05c808303ce2692041c04f209e036c82980831f1602e406985a128a2039206dcf8b206a05e4027904f0172034c9db8f4d01b607e4429882301fa3a6408dd35d09f6497207ec4ad03ce545c018911481b74edc7a684ad01723e2c0d581af222a0bbc74c404f809e2a1402793b71e9a036c76c81151f16034c23e911681b702e4a28404f81725144829849f1f1605ec02780b901a63b6407293171e9a19d40fc885510624d5c06d4047a06a09ac02340e5a0a63b64072855901b7036c82b40e59f1600ec81a843d201205ec8e3903504ca09ac7f28fc1041644645274047808e3f0205cc0b90b2616943da40b981723b642c990530b46413c24f8f8b0af205840ee81e91e9a411408a8435201205d4b4684ea81b718e408f40b9817205842d28f8b0b2605fc0f49045086a402413087b081a703dc0798e2b2b6e3a6205cc17f0236057c04dc1e9149d024ea288ed8810700f4acf406da19a1812035c4a3094e127c01e904b20b2413c27684a913b21d34b624069a096169c0259059209615f40b884a10d3e01a480484a100723bcc05e86890d161ab427d8fe5263e54240788e9880d3128401c80f90a25019e218801680c74cc415d82cb0a120cac945406181f603cc8048e992aae549438a84e90576142417a928a808f40d4132826f04e63f948049059171200c4023405f8c7e06442ea858f0f5e413c250905880bb1cac17a875080b306ac0ea81c9208a3d341c18aa310da0572023d5ab0a3e2e241a3813f06e500f624f84a3209e112c8254029a0b21a64105827b007a00a437790c71a6900a6105905904f600f411c866d0d32240c78d8771005211643b981fd0f5e0914829968d0b4e413a01ec6990ee23b644818f1b02d60444014820b08b20d3c1af899303fa1ebc12290532d1a413c5e4821918b50076223849d08c900662e8841706c601d2005caf915fa2a9c38c81ca800713c425881090106262a000c341000600746a481ff008e370401e80011a26006467b8113035601fc41e883100060cec09840038002344c00c8cf70226011c6e0803d00fe20f432f81230cc2198c0008d13003233dc089800300961ff441880471b82002c6dc84b11abe32ec19d80951b8a336c2769544808f002c6dc84b1008e336c02c8153057201746a4804719b637340f5874f01c9017602c804719b6002c6dc84b10cae075c15c4059808e144466d40478cc2198c0008d13003233dc08980030096011c65d80950ffa20f441287fb00be36f402c805d00c224bca7489db09060b7c43a82411aee11746b080d304d603f46c540618c7e06ac00e94231a91017633086630002344c00c8cf70226000c0258047197602543fe88c701e2017c6de800b1b72026c02e801d1b92352436682ea80bf002cabe8db8808f002c6dc84b109e204240a9804680bb198432f84a10911011e04180ca8033002c6dc84b10cc61974023818b0ad6017400c8cbb09e204240b18cc108fe01d46b080312a56582c15392e1043e4eb402f4019801636e4023856b031612c40008d1300b2197400c80611b16005408782610736395c13e80631b4237246bb8d6110d221bc250837f10ba210c6de95150b160d3c2bc81470222055a030c019001636e4023856b00c237242508dbd2a7627c2030c05d008e062c0058db90962198c32e80671056018403a805f050221a46b0885d1759019e02e800b1b72011c2b5818b000612c40008d130096198c330886f00be040c66d809500c2209c3ff811102890186023810d1a9200740818cdb001636e42b5818b0962276c16f82e31aee18fc5f2896b0f52162466e88848033017402380030002344c025805900c2219c0318d8b01f2203c47b806700323722033c05d0749018e023818b001636e425880011a26197c00a810f0736395c13e806a80c3017402380030002344c02580590cbe197448b880101ee03e46a48d8b050a1ac46e4405d801636e4023856b0316097c1cd8d8b04de09c41348da11b92358433e887a808f002c6dc80011a26370401e806100ba32ec0238dc52af254146de8031093e019c9f788cf1a922114489814880bb018401e800b1b72000468984f117ce3c443eb8dbd1a9234bc24f80db00cd011e03080471ac2017403080471ac2018c0058db90002344c331865f1b4201a40368dc90a3e19f4227844b06ce36f4377849f00ce1a644668d7710de093a036c061007a0164110862d27de3522034c0610006002c6dc80011a26012c33186610062044408e851f1a5e372404b880300d9018e0058db900ba3684139826f04ca37246c58d770a3e00c45c4405d86da5242023c00b1b7212c4023826904d6362c6d0810f0855011e030803d0006002c6dc84b10002344c02580590cc61984023862b0c5a3524a868d2f0232025c02e87fb0b6221d49c88cdb03562462023c03d00b2011c6e484a70442) (ReplayFast.packedGroup 6 0x1247c58013003e3c6c0d6800f009e40d4219904503d63a6404c8ed902d6249c1c6899a809f415c0248f8b096e00a4009811f00c23d3400f8f1b035a3b64089816b0322005400b87af20b209c40278109020638ac74c805900be04cc417831b1046277202fc01f1e36004c76c816b009615342f5805f02410166089938c809f09c400f8f1b035a003c0098ed9022605ac01d804b142e01d47f2827f086a3f04822820903d63a6404c94fd05c6209c20293b50ffe094c827844513b1012616a8b8d035612dc086818f00ea007c78d80131db205ac0248015142e105c4ba80171fca3f0405180591d31012600f8f1b00263b6481a8e171fb209f4033402993ce00a42bc80131db2007c78d80491b56013c0318e2b2b1e13c482b855d2095018e26c801f1e36004c76c811302d6055441e91d9284a01c2027c0290af2007c78d80131db2044c0b5804902aa2104414883d23b23e2c25b80631c5603dc0278071ab7a3a62031c6172915013e04a956513b602d427d831b2e4e043c8044049803e56f47ea4029ab7a12dc00f89e71f163f5400781e3208a00a42a68b9d136500a6822801f1e36004c76c813d06fa40d400a842e802724a4009401d8026007402480292a1a4a1c31e801303fe004c0e680298026191c7a68013030e00a42a68795125900a600e904b003e3c6c08c804920a6128c0b88579005256d2024c0d30ede16442b48bb1180a0d8403183f0803b004c00e8643002600742b584b3030e02e200ec0130c8e007471590530af2004c02780490026007c78d81870232025c03f8841105247ec009818703ae076474c904501e2276ca9782e51fca402408582770962359a031c54f0025013e00980290093153c7a640298026007c78d81ab037204bc07f8e98803b414c0098247003a0124014854d2a1a37f47884029805215e40098187003e3c6c05d8f4d039a013a024c013030e18ac8fd86231abd00a600981050356181c097401d802604140c3849b094e127c01e807520b2413c35e89d8802700742bc8f8b00c2018c024854d003e3c6c0b6804b0212004c825803f005201c4829818b0b1e170403a904f04be274440084d910761f5c5f14013803a0204031801300923e2c2b5856d1abe414c82b86230c5a2a62038c4a3093a414c2c7904e803b012404e90530ad6412c00e84a5093a41642e6904e803b0274829818b00c63e2c0248109096e01d412f856b209600fc030854d003e3c6c0b6804b102201c441388ab018a136400e8465209e11149c740c5813a414c7c584b700c2018c009801f1e36555c3eb948b1d3212547a6409d81023e2c0318013009216ac014904b0ada415c0d2862d1532189c6af408180c63e2c00f8f1b035a3f544e58f4c80533e2c030806308b200a480481070102027481a8189070e416413682671f821a147f2409d80c6041c139826b04ca41647e08fe50586082c17d8bb9220d00a67c580fb010209bc01490348103018c00980490a9a007c78d8f8b02da012ca838841010218b482b958f1e9a001c08c81ad0956547c8274081803e3c6c7c5816d0096541c47884a3007e08ec062904f035621cc7ea402984e209a41318fc11fca0db4014926880c7012400f8f1b1f1605b40258e2b01ee018c2b4856d20a6412c04e8f4d023206b404b80d701b6005c040904f2a3e20f442091d92a0e0c8405a40db81ae0124031856920a615b482584a31f1638ac07b80130a9a007c78d816d0096043c06d857d209e142c255874d092210ac2999059088a40d426c82731b51036e06b8e2b013a3d3404b8f8b003e3c6c0d68119122620f44248197073a096206bc09d1e9a3e2c00f8f1b0092018c2b490530ada412c251854d02da15e44899595108902762ed80639f16004c82b80e50092004c2a6801f031615ac2b2904b096e018c0d589191fa9018e7c590571c56137400f8f1b00c63d3408c809727161d8a031cf8b2b7a3a647a7942505be207445e801d209e163c49e8793071e208421783b71afd004e024854d0c72004c715863f20ae3e2c031862b003e3c6c0b69053013a56f47a681ad2aa2206c2bc857d09ba413c06ac43f2095027600f8f1b1f1605b46e880011d323f545d9809503f2214c42a882323b20354a1280b5097e1c8c26f828b102a237c27e849f0afa356a009cf8b00c618ac024854d003e3c6c0b6863f20a6035caa88f4d139602743eb8fd521f6136482586970946004ca5f40d78c7e414c024801f1e3615e42be904f0a1612ac8d884908093007c78d8f8b02da012482980db1e9a06b406b862b00c655440fc85790afa215c827863911de415c21f8c6f2095035e06d8f4d0092414c7c5801f1e36039482b80d71c56031c2bc857d209e24f43c985b70f69031e0d6816d018d0396829862d023d036e00f95bd1faa587c00781e3149d035e6098a770e6a0532069c59113e102e64b589f0813744a487f92f9289a11aa049cf8b09b213c47008e2a80c303dc0308e2a80c703ec07b80f3012640247158e990a36018a049c0fb01ee03cc8048e2b1d32555c94584e909ea0bd2041c251026501ae2378c3108f5007e00f818103a6035a027c6070cb1007e7c580d30172013c04190530c5a415c0358093262e289c7a690450cea036c0c1817b0b423a6421a9009050605d40878261006e412c82c84ab007e026c5088827003e)) (q (ReplayFast.packedGroup 6 0x1e4404e812b035202a416e40a387d2015c1f640998436585a04bc409067a1e244e9405180a2025c4488ae6812f025430480950a3a0264574811f012a025c30b8adf15b217bc0564051812a026457485e900a22b9c05180970c2e2b7c056c095015a2b943c987dd0eea08fc19b861f001e02645748ad52eea5dc48f2917c815b02645748787012a1c648c0869112aa2b5c40289f5123e2a92051c609012b0254573889100a317ec2fb8050812b028c56f80ad0c0e02543ca85f92112269c2e1809d0c360c546918020815b028c56f8adb01322ba456c8607015a047c57185ef14ce252c4a1894d11ba422c40392b709cd02d6303811e815b1bf404c8ae90e3e181c04a879524121b0c08f85c30f6e11642f7857709c2120446888d728b1028e56d809915d2028c08f924b12b225544698805015a2b6437e85ef14ce13848548ae2815b02b43bc877715ba50cc57140ad81322ba456d80a3023e492c4ad8807015a1bdc571943321622b72056c09915d22b6c051811f2496255440285790e3e5034b798add0c52505c16340a38a522b6c56c80a315ba02645748adb0ff2172c56297b115c9028e04c8ae90f821de42948ad92e4a5b5204ed417034e1dd204dc60b023d02663f886210e4e026456c8a0d001e182c17b83570f2251a40ff8a030c3a2b8c5738adb14161ddc73780d1080a17143998ad7154a5e6c56a40998c322b7c3058357023e280c30e8ae315b65d444728ae70f2e2b7204bc11f15ba025456f89cd0c3e280a04ac05115ba186404a861715b5025608f8ae7012a2b64036845908c64824571409595ce132c08f8ae90bda025456b861b169a003c50184052542100c98d931501a225544288aa5038620142138297032a499498240958ef232a456a40518fea01443ca8257008a1ec4354912315c62b7408f861715b6595c9138ad880a31a9c57288910bd22b7408f8adf0b5a1e2c04a8ae90e32014204ac11f15ba186456f835728d218745718ad911ca2b6a049c4cb08be174492f40838c3e003a040cbc920e6127483d402987d600a203fc0eb0e521fda038c987001d01be0f190988067152422b402b806600aa036c5f1060d01a6201934680bf0eac02f40678112080a032c70914bd018e16989c680c314fc238405f8772116a02cc04d0555013e2e785d100e9011e83190651e423b7482f855b01bd00f61a88cf4805335cc003401f8612301a009c5092515001e003801300c23e2a009c00701de019474c80f101ea38ac804873f019613a4404400780be413c2558029009e3a6401e862b000e414c00f8f1b00263b64089804b1ba2011c0318f8b1faa016431693ff027a15e42d79057105e20d489484912e563034411881f117e412c22283911c5655942328469012a136c4ed80b50df622c49654063807a18ac014804700be413c255800720a6007c78d80131db2044c0b5804b021a14cc38384d900c615e42d79129092224f428a904b088a1c942a98da908ca1bcc03a88ab031a20e481a813504de09cc1a78fd92012416415b870c80c700f43158047003e3c6c0098ed9202236aa02fc03d0c56011c0039053003e3c6c2be849f002634f476c405980263b6400f8f1b1faa36aa023c00720a6004c76c854d2d1a15642ad905709da01b468d4029809e3a640039053003e3c6c0098ed909f60164285904f0afa121c0dc8f4d008e15640144047809e007c00390531e36142c827857d09f63a640098ed900b2121c7ea810d022605ac02593e9008e412c05e93e7118d01660039053093e142c82740478962011a027c03d009e0164827404784be011c0c6807480b3001c829801f1e3615f431580132b7a040c2888f4d00b2075c9c489191c5612c425c968d00d10166315800720a6004c76c801f1e363e2c31681ad20ae36acb4684ed1801013e01e862b000e414c0098ed9003e3c6c28c804f00b23e2c31695bd020612ac29990571e9a13b40d6968d1b55016601e862b03ae12ac48c404f8a3218ac0039053003e3c6c0098ed9022605ac2bc85ad2a16412c0998835117e040c25595b10a66111426c81da807b001c829801f1e36004c76c816b00b2017c827849f007a23bc2dd403d800e414c02f904f00263b6402c801f1e3605ac42b803d1f1655440fc8f4d1faa06d48228887002e013c189403d800e414c0098ed900b200f42ac814b20ad017e00390530026016401e968d1db2156482b854d09da55d201ec00720a6007c78d80131db2044c0b591f5026636ac25184a7093e00f441781ab2096416482784ef107614346f080ad1fca0e0c1bf9045206a10e423a8fd480b3001c829801f1e36004c76c811302d6012c2bc857d209e0164099883500be541c06a405f803e3c6c0098ed9022605ac02c8133107223d4003905300de16f202cc00720a6007c78d857d209e15e4009854d01365a32003c63f000d013e13182691fca374c7e0404983e6047a014c5db20ad001e0038beb1f15001e0148f4d096e01240038e2b012e007c78d80131db2044c0b581ad009e1534041404f896e00a40308f4d003e3c6c0d68049000e38ac04b80131db2031c2bc8b9d206a036405b84d9024d012625b80291e9a007c78d80131db2415c0248f8b035a047c0078061009e40d421980d9208a07ac74c809900b215742f5904b12f655bc04984fb291638aa02cc0291e9a) (q (ReplayFast.packedGroup 6 0x148c30393d50e82224420b802100621834071918700e100c61f68f631dae414478c904d12c2037a009c7f90a6214bc31c8417005a10b42b88013050600f439f8037006200ec30687f90c7210b42b885292cea148c303852f092e2244010804b047a0fb47b1803e80971fe439f874728fa012c14b8bf0809718e4010841f0c1615fc023403f9f7e41548288f19209241344b08e40807700b43fc85310a5e105c31c842d0ae2004c14180371dfa148c303803d092e1cfc018803b0042261c1a4403b8e8e14a439f96750c72224429180212b7a04044f6861503d60cacb0183ed0b3635cc023896118c9004e31c802d0c0e00fcade801303ce518a009c0210ff25f14b7c842d0ae200ec294862b12663b940258fa31eda3e9c7818271022647dc7cc967500f61c0c05f805d0025012e01087f921021fe401085290c562e5c08a94c300963cac812907501f655d4aa8857d20f9012e253804b1e1234ac8098c4b2aea15f480d404b84e203ec03d9076807f1fe40168639085a15c401d806b009500ee0108529007600fc2c38edf2aea26d2035c6070ba6518a025c6390ff210b42b88021210618e401087f9009609c413682671f66227c7e7404b804218e402589330ff214a4303862b00d63a1c03d80a3127a1a2456784a7094a41c2025c04b1c99028e31c8e87126618ac79381bb21025a1c8e3407baaea59d4793866d11da4d4a035c9331f4638f47b68e6d094e03d4ad791c7081e55d4627402d831200b4a48839705e100b63fc85290a6214bc31c802c8053381c712857d1c4d008601480210b9617a43fc85290a6214bc016c02d0e06448c341807b27a100b620b82ff0312272420e84790add00a63fc80212eb2172c2f493d124a61b3417881870c0e51440c986cb0a521b0c2b7942d18ae00a42f48dfb09860eac230402980421fe43a6925280431fe401086bb005a0084014803d936a1f74303852f0a4612441798451121900a601087dd04f200442948b130052182c37e87930ff21c941e586bb136a12acb758531037e12bc38b860d16721a3c57895e3001d00a601080110bd222443058c91136a12043048c750e3e00a2016c63f0f7100a62948011162612fc2f488910c0e321427e88dd187a25645414021802214a458986090c16181c59a8b39165e5ec459040118c7e004200ec5591dc1004630485290bd22244305860d0ff20074bba8ac500210076b338b56802317a40088021005a14a42a685e91122182c30397230022183401094630e5600743fc85310a5e59d449e8417292200a44b0842307da2ff41d4947d0bc23122016c72b112214a41e385310a5e032c20b93011ec5008632387f90f721aec008860d0e56181c3a0874d0c1637ec26192b918b2108c14e830f063e00bc0b384ce802318342978531005a105c2f48647003a14a42a696750a4622443039463180e182c2138011162a00f401084110ec100860358557004100f65c58b8f172a2dbc5c9871f0efa1bdc2088787143500462f488910be200445da848d17522eec5be8b710cba1f745f985370f0e1ef411f95d0802317c4213854d0afe00f4601806b0aae154400884631baa31343de87891702432a035cf1d1d3606cc7c6403d98a632646418ca5182a05440688e48805b18343fc87b90e9a191c3058427098500a682d85571db5007630685310a4615343fc86c30c7e1ee4018872b0a5248242978477005a03a420b86070bd200a42f88b150a6e1de43dd9575136a0d5c4488a090afe00745b78b9116c60bf45bb40298bd222442a687f90d8618fc3dc80310e5618345f980288063010c13f92090ff25584087852f055e243420b82c51ad500a6291860706ae1fe4361863f085a14a42a692092aea26d42f488910dd21cac50485e7091a499c258801d8ff21b0c31f87b902c2010c904854d0a5211dc01893e3003a0634194855900433a7478f401d80861fe436187b904fe0bc200cc529003a003c08f800321125f1c236801915760b7451d83a301463eec15a8aa88033000c00c851d15590066be3846d0e0e008400190890996006455483a30645006638f8003211206540148c3b05120062014c405106e2a9a010c003023e42240ca97c708da007400780210c320b74558828907462aa45538311080e0544453885103e60702010c01d0bf214742668628803b000c28e8aad2f8e11b484481950c42068c18b8abb155219e438f9439003324ec5534003a112132c29e85f9015214a400192030032007430d867f03460fa40d2401daf8e13c405480030a3a18a40078707211256f4010811d25c6153c4fd874b0e561cfc05b801d075a10a2010c5f903ee0066383908900061474ade97c708da02a429e93b70032003c314806b034e04a4615872b13ce10a44fd4019af8e42249e78003240611cc23680a90bf2024c2658d93034606840f083170cf214b40109107042611bc00c87a700a20fac1bd803c804310140148417054a24340de4003823e5f1c2369089099614f42fc8021001e364c33f81e1062e19e420280b90e0e132c1078003042a1e7c2b040b98e0e132c5d283230e9e08441068677017604e405c862d05d23f3205dc6a10c5a2f6a05cc1390c5a220c742402183565f1c23687070152422428e873b0c5202ac01089a680d7164403540b786020ab400b40ad8c8a001a054c6212112) (ReplayFast.packedGroup 6 0x1ee43398d28806701e4555402f8066186c029803b073a0104017803b0142014c36386a71122095c1e380a3018a17f41fb87870fbe255484d80c70a6e0b6402883e1012a488457740c780760284029802f0d8e1a9c12b83c701462c84062c3f7073a1c7c12588dd008251644ff8cfc814722442fe86a70d8e014c01d83f7014200bc5898b150f0e16b458887df163612644ab40538e0a028401d8033005e014c0cf84050ace0144aed88910d8e17f430d809509ee2bb45788aef13fe2bca04acab115562abc4ff8aac80a708cc050803b006600bc5808aff0d8e2c0c4ff80a2807751040e386c700a600cc0178b2d167208cc58f809515fa1a9c5aa878d0076186c12c409580a62bf402980952bb62aea04ac0330e0a067c202856705160c6c029802f012a2dd43538b5480a71884019404586ba0ec2019c7f5008a51040ff800f005e00cc31486870e0a224412b82d70bb60ea40b08f388067014c019404580a601143fa8a52808b01143e68256808b014ca20802f008a00cc31440458c3251042fe87050bb607fc007879504ae0b5c02281610aee108c28781b681532cb45aa84851685014e01794410fea095c36780530c51017e2ee836a80a751043fa81ff04ae1b3c448800f0e4e1e4417b888f098e4052019c7ed0c321e444479469005e1c1451d82f706ae1a9c448967504b6176446a85d7006602a402f805280b3003c1ff8404805f22442ed84d11122187430f82570f9e016401787cd288207fc00789671e7100be01784d10c3a187c44882570f9e1f3402c944103fe3ce4007405998d6108a017c8910c3e095c535861702ce00bc04587cd02c20ec43dc95fb00b201441f083750d8608da058c3e516fe0fd410e40598162187430f834f09a2016421296ef0a090166058861d09a21c1439486f30c3e510402481ff069e224412b87f50bb60f8c16482bf054e281c29282950ea223ec941836f00b638447998f691ebe05a402c40b18c3a134438287290de6187c1a78b6113ea224412b87f50d4e02c42f483c707563ad41d38405288201240ff80c5018e3d5c7af97e3177d031e1ff9604818b10042a040bf80ba594403540bd867a092438e912a817717bc2f68b12817318acbc781ff03e63dfa05bc8a915ed02c6021956105820834aea40a985ee033c20f40a38c360102050d441023d007600e968711fe41ca048c3d300a1023e361863700610126024800e810f499c73283ad1cc501ee7dd807a80ff0b844fc407d86ba1bba02ac79f0f5a015203cc019155d01de138803901f217d44ed407589ae00d2039c343077e175c03c406da3b6040c526807e8057196c0868a1327ae0dca00ac0770ddd003600a800d011a02141cc806d005612ec3a491a280db1fc44a8402b802a00341cc92c7030e050412b802b0a3a148c016402b801a0e64963813b06860dc400a802b045201b44eb80310e760f444b2406d801a0e64963813b0e6e1992015c08b00561d0439b86c3046e50d43a593f08057061c04589d700621d0c4b281a50aea13b415095c2801b095c00a8343001a023c12f80a9072e08c436680b7258e0dc43dc91a300621f7411687f10e76514401582a3053a01b426c851d092e43240508a13034a17a427685f9278a051495681ab022e10144c8803902222d9439c8e7900ea2ad403e80731c7e1e6c45b977f24b616b45ec407d9cea436203ac31b01820f5c563406d801a00ac1cb80150d9a1ee43f883430062023c04380a90a6601b430f92ac80db4b1c1dc8a130c3e047c0f7800e80571b3400a83970f72023c043802b06860f0c048820e801b0d0c34382f1082a0d0c00680750962148490480770dde1e44314961122b25d7c19a82a100fa338a006c257002a0d0c04480ef021a04240818525021e01dc377807d0f061e443c992c706e218a40d2849728a2433c0d5961122b25d7c0d18de505420efc11b83ef0cda482436184590ada357403689911aba1ce46f280b10146003421b843b0f362e8477b40a38072394c051881d1ff240744f79020816300e439c8de501720ab4006c353016215f47488fe1001a40b205cc0a3044a3dba051d353094e128480c406d8e722c5403687011322028c05883d7055a32646058c791a1a5b62058cef91e1a3c1a051c0b101464e4479e406d80da2f72051c039055a02c49c88f3f1e86129c9a9406d97a62f5c0368bde80fb0d0c3778c49185e1e44be291590c5100561a1807d06e600543d387af0f5a1bbcbe285e3078501f61a1818b014601f205bc27904ea0dc2051c0a9073501f605c83430f4e0dc43cf889f0f461e4405180b72f8a2824213972d00fa0c3a05cc34310f9028e1a192a7222257fc43e87a70f461e7c1b880a32f8902de0d1863f096e0d0cb0e83c327e21bac37882a3016e062c388887d12d604fc2b583dd0b2a208449e40b786e60ddc00a827f046e1eb4ab040a985062e1a051c10f28a501ee1f4800680e3006458f406b87260ff427c405d880a1d941fc8afc8097269c3c881a4807f09c41318ff0807b006455c85ef155500ee29b8939090a16b446d403791c2238c8458949252d00c63fc80130f7100b630281a4803b0074b4340138a622b0c01087f90c72004c35d87a50e821cdc3a6802d2b7a04ac3a580e12d922b22016c7f90a62004c39b85290a5e18e401686c305fe59d436680370d76)))) (q (q (ReplayFast.packedGroup 6 0x155402840778162081a026c0210ff24824021808f0d861a54867832c80974aac4a5894d2336201c31885ab158a1b043d8402b8f6e00ac3d840478eda1e7c025403b8c12145cadd8cb8805b0294ad2402b8f4200a4015804700ee00ec01685db0bae264c03e804d0fe258742118709001e06dc912897705a501362eb807d1326176cb0e803b140e188430f84211a721c2494582db298e0b4a016c7a1005200ec023864500561eb4016804d0a96152414c807f00f20da403d407f808e01342a186450a96152414c87f100bf30dc314404d805a00a43d087ad0076011c322802b13aa30bc4c9807d0bce0d1c1698079009a06a2016c7ad0f4200a4016803b00ee011c322802b00be2754617807d0bce0d1c4c280798c42186c0d2405f80761dcc2a1854b0a92178c14c961d00be1b7c3f28a07186e311c60f405f85a20b3c5384047808e14f43d680290f421dd41b08573005a17e42f4833713aa016c4c9836b0fe2010c107805f081617fc25482890aee26d41d0919f129e25743358abb267e028a03bc1610c3629f2023c047005219141cb8399082a028202fc52109c9011e3d08029008e27542f185e10332083a023c7ad0f4200a401586450fe2033c02d81a50a86186c2bd80b100923dfa016c77506c207da015c66f005a1b9437586f10056011c0e680e2805700ac023c6532f1100ae01680290de219fc0ec82010ee6033c015402d80521e84016803b8bc20daa016c02d0cfe152430680290c42073484c81d900c6075c0e9861f0c360e643d087ad22364f1c44e811709fe46e48db847706f626d401d8046805b06ac01483970f421eb43d5865300be00b431085d703b2074c0eb89d5185e264c03e91b9068a09541bd93d7020a0b4c02d807f1e263a3c711903f208601dc7fe402d8e7a0b9a014c029011a00b402985e10e762ff2016c02d011a18840148079078e1e841c58c2f0c3e0cdc1d483af00c6183430d85d90bd229f40298051150229a45fe81ed080a1c9494580eb00f61dec10b83590f8d00be01780b8807b00bc01e40f1805e3d8a077c02f059903ae0178ac681d300bc3334009805e0022072c02f1fd90386017861281bf00bc65540db805e31a206cc02f2f1d035e017856281ab00bc60140d3805e290a067c02f07d1032e0178ab8819300bc57d40c7805e2d02062c02f161903060178b36817700bc5a940b3805e2caa055c02f1639028e0178b56814300bc302409f805e2d3a04acb9f184e14ca03cc02f1e4500b601487a1011a01e43f8802d011a00a43d0809507522ca43228628812b00bc0168161011a003c01480630bb218ec5cf90d1036e03ac50383ec805b00bc046802d0051023601783e70051022601783e680f73024b6140798bc630a2031c1992842114c1e284d509ae0d2c01a402d93ea0fb2014c7f90fe21e843d6873b0e8601ec3798b9f00f2022404a8029033a4f5c0d2974d0bbd00a604a873b0e8600b403d8089011a06ac3d0807914fa1bcc3a787f10f5a1eac014853d0a961524031820d04220a6c9e093bb08420dec81d9043207e3c4c7ef8f49207a1a2c08c814280c70a6401a8235053e027c02193c108420dec0314029812a1fe439d8743005a01ec5cf8089011a06ac3d0807914fa1bcc3a787f10f5a1eac6178e7d0bce187c10a8d23006a564c2998bc7018226d426c84ed1d06096403592090052550407c82d300c6306c18182df1e9e3a5c7388e451d2639dc1548934812b1fe439d8743005a01ec5cf8089011a1bcc3a787f10f5611243b48a4d0c3e0a842eb8533178e08d461784ed06620ed402e8062811b00bc0464089805e1d0c39d807b0112023616687691ec502263fc87ad00f21fc44db81a50e861cec03d86f3011202342eb8c2e811b08540464089805e1fe43d680790fe226dc0d285e90f4229f43a1873b00f61bcc3a7838b0ed2293415182a100da08d4213832f00865b8c03f80350a9230bc19b83bb03622d7c5b48b5913d62daa03cc7430e7601ec37987f90fe21e8434380790c3626dc0444079805e0b340fd83bb00f1022610a808d03f60d2c1dd9271011102361a6842302520494044c1b1001d01ee01687f909a2132c5cf8532805b1e843fc87f10f5a12ac2bb87ad0f4202240468527096200bc4e48205196a00b203cc02f00a2265c7b1933b1dd901d622a854b00e9016e0178fba80a700bc1f6404d8e7a1d140554045805e01ea020c7930d4a59e44ea403b805e02ec2b183330eb100e61a185e900725a5414e89a7007628cc314403b8bd200e414e86e3041e00bc2f4961d0686269c3ba87830f2600e4b4a9341078e047c0228049053a0f041f78041007501160178b4115622d0c66a8b3e80831bd41a1969526820f1c3ba8783008100ee1a185e900725a54b0e9089268200ec535804928e101064a28041005e2eec0a88c5280730d0c3ba87930f0614f484489a72c3a01142139421078a097437286eb019207fc3c987830092014c617879d0f3e003c01c8403023e01069a187de8073365c21387611c223e4402d8f5f1eea3e540be8bbf009a00e402080b3159e10141248afc80a7109c2bf8f96808b422430f802f080a2b1c022891f1296250c8cd908b10b6090a022c04515622aec55b97b11559011658a8bcb177a2f3c5e2870f17a101060178c73186a2ffc1fc916280770e642e88141008a) (q (ReplayFast.packedGroup 6 0x8c010801b0f061e4c02785231659013e1e680970d221c6457c4045813600d601b80030e1218ac000876d0ed61e543c98025080a0a4c395832b140e011403f90cf2df65c0405381df03ca056c98080e9011204b411484d5006901163158c1e806f1e44000402f929a201c8d240038006182c08f8037005d000e00187f9008900de3158037000700043c98002806f1f9c022401b8f22006a017c0cf0026188400781ff0092037a005c77b011d000600d87f90fe2004c03580370002000c005822715fa2be462280b115ee455c028400b80361fe43f880370002000c012840500d6047c009833d0016340c3c491ab00a225548ab8805005e576440597f114922c62017c3cd0025002e009801b0ff21fc401b800100060094202872b023e03640058943217a4634369802f0bda319c12c8a372d4a140a017c01b0fe21fe408f8025080a00dc000802f0006002c4a588dd11a62cb45aa8b39009e292458f404f81c224e427184e104b202bc22c853b0b864c04074857280170364405937116a22ce402191572866433c04489e8800701ac08f801300b6002c02a85ed0bde00cc14684c9233e25748d5800301b500be000803700361fe43f8806b023e004c027805b019e002c02a85ed0bde00cc30f800f08465bf40174055812e4dac55d404f80361fe43f88025008f011c2024001936a006c3fc87f1004a101400084ab05261c24395804f20ba46dc503815b06d60224980404f8956011c2488451140d011e1498c36800326d4240801b0ff21fc401284050fba08fc12986bb006e01ac009800115762bf4910964f067a228c3a987770ef222541c28b5116720e2c90492a3009e170c29291288003016c06780010026011c553875d06161bfc577848f04b21f8402a881700a1015601580550b560cdc8bd86d8808f047cbb180970ef217bcb7e8032806f006c3fc87f1004a10140358013014603243c4833d008e5b044f186d911f223a444a80750fba08fc68b921b07120e2c02880372dfa032a01bc6bb0f6e16ac4da848104a6006c3f880a30f121fe408f8037157e09640a891270b0218bc00780c10a6a17a402780dd06d601ba03ac01b0fe21fe40128405008e032400980a301761c6445482892dba032c384872b00ea433c03e407580361fe43f88025080a03240518013008e1c64b6e80cb06561cacb8097372df5011e00d87f10ff2009420283c700b600de384829326021cac0ad402580d6004c147803701460324390878922a20cf4454895912ae220444a80bd004a32fc05d4037823e004c01b83cd023e425c8cf894f12ba202c9b8915116722d44a198b1f01c24c6201bc013044e2bf41ec8075014a1bf44a18aed26e250cc578401b808a011c01b801a808f00dc202801315821c2402383cd000e02248ab807516a257a457e4075879a0a3c1ec87210dee02da023c28f01460324390878922a222a44ac89571102225491c80bd017500de39580450e12281c149807f02b64c040448bc3045201d2001c003163d008e29180370c0e096429480210026008c58c80ab16221bdc3bb83cd0f96250c845860b14da2c7a011c0370c0e09640098047016612fc04f865d0df2008c202804d0c16028a026c4bf0e3e0fdcb4989592c42032ca3e86a90d761a3405d40238f7e0a3c39183f30c16241c01180a2808f008400986fd008e013420283d90a71013600983cd0e560f2c5938a051296481c022804b80fe57dca3e40478dfa008400983cd000e01143e4808912862884202807f28fa14c414081bf07b500de294920900861b0c89184b3199a1ecc569929d1325004e0098047161d004e00980b5009a01e412c87931616024c575804b160200dc08f80c512960e048cd8b030b96020a026c0b5006e047c01087931616012c062804d25562c2205ac07904b2012c5808037023e03149258955100a004c01087f925561ecc3618b088027012c580807904b2492c4aa8805006e047c062852900262bfc2e596bb1605024e01b87f9023d020e0258b010f6a1ee43ca86a9127e096203cc0370169012e01b8609023d011e04d8037806e2c3c30e8b01008e00dc58787910c56031439383570fe21864584804504b20124384975100962fe457f908901c9011e6c78037806e01e45804037818a011c57f86fd006e17bc38f87db12b22554469880509c2299c22c9209161101e603c8943211600dc3ec87df1fce020a03cc0c5008e2bfc2f7924d14ce4c643bd8b0900a2455c02d4047806e14740234037806e1e0c3c3878504b22c2c2e186bb0055011e580871f0fb625544028037018a17e40498b0910160f1c01b8019099614f42fc87d90c56281c0238405099a18a4037867f00f210042e785d11f2e07d42174037818a18ac58180e50ef20e5401b8259253242c201bc3950d0e17fc01b89432116185cb5f8b00806f0e5458180c52d764dc457f8d73018a2c0c3bc862b01ca02e412c85370b5a00dc2af8a4908b21014904872116120e7c89c40b99606031434385ff00a22924202974b0ebd011e844862b078e03bc8c585ff008e1dd2058c9ad12aa0f3c9b0918f21250296147840d0e424642047d24f213e4dc4019408d80a603c4003407f8e561c24149807d82b6140203dcafd019a1cac384807b0e12028c58f86fd06561cac14b877b07aa1f144a4888d26ea085c0ad96c280f7) (ReplayFast.packedGroup 6 0x41a186870bd2001c016800900260124007811f00022d0c012802900222ce448f8943109e00e457e81950a5500260168001000e0d0c00480572ebe2aec001891f129622048cd81a30c3e5a5434380bf165a10143918243197e482a004c02d000200240168001000e0d0c0118b1f2ebe038437e93191576252c4698877002e2d4432e861f2d2a2cb420284bf0da1005e000975f1576010c3819209042e08ac22c8b6709c21014596829d03360c9a003c01d002a005c00780510ef6008c00f80270c0e14a40108b43163e1bf400387ca804f000403d8059080a0a5c0078023023e07fc0248c37165a0344076808718422c7a00fc017003e00960008297186e18e4314401f8bd2005c00780510c0e047c01a8afc802f007430d8016803b0054028801d0ff2009a00ecabb0ef6008c08f800b1292223400e8b510086085cb0b401d9292223404c401780a2000420d8b430c3e00745aa89b50e4a005a00ec0010836187c596807b080a0af457e40178902000403d840500462cb4894872324122d44405894b11ba27cca2c8b1e800f252444a8c6c800b000431f80250c8e001c31c87f90c1a003c30386090a5e00749c495bd23b6484c03689b9134a018c2f383050e82005c94e80e7007e01540408f2900963c147968f251c1205ec2ab8004803b191c00f86070c1a57ec3fc8007004a18e4297915d1402179c226801d0181009632386390c1a181c298803b098a007e31c87f90c1a003c010898c800f18e43fc8023000e1834007802d0806191c3fc860d001e008431f90690062007c012403780a24c84064402d8ff218fc31c86070c12005401880210d7602a40234025875a3ab200ac60b00270004004c0090bc61e444ea87270bca2ff407880530fe2001a004c7f100260054a0583b10002464c3c8861d0c421c9c0ff800923b657f45fe803c80271fc400982dd0c4200940168008804b4dbc1ef40138c42003c30e800100260252004c7f10c42003c70d861d0c4218645f7816517f61864310816500121fc417b8a27010a022c05082dd000228ac6314015804a0b743c882f7006e0eac1da8014804b002430c861d21865c9a004c791004a0004027853d0fe20bdc00480c30bb20c34046404f8002013c17b40258a7a0092035d0370191004600880ca80bf0a5c02f405581f203ec70a401f8e82007a009c79113aa015429e8012804f232c013405b87f64c3a01dc60d0075015603980c2809f0edc3ba402f8bda1de4011802f0f8d01360ca804c8097031c0a880c8808f24f483f4045818e032426980c08053008c18e401b8f260272008c00f002207cc08f860715620154007801103e6047c303801a804b27540004011801e012c2018023004a00442204025801e012c2018023115e22b4402908b21250046027800f0096100c0088023004a2ad4405894b1286253c903908b109e22cc60c91652306110c023930b261200a40be80450b7223cc475888910760c9407a81c32b960712022c4a7094625c2014c80b0c6a2532012c029008a16ac01240458d8600aa012c04f001e012c0118055023e50cc2e18045162a1e1c012405580222aba027c011009e14f4557404f8052008c01e80ac80531db40148023009e016c0ff879500aa31c403b405b8046013c003863b0c0e01540ca80c30001013e008804f155e008c007804b08061e0c3ef8955100a202c55a80530be6172c30193d080ab003c02a804a809f003c025804f032a1e5402acaa71cce2ac2027c053019e003c0148013009b1e5401c8fd6808b1bf42f78cac803717cc30485cb003500460268023008a0044982404d804601149b8811e809700a455d404580522aec4a1908b001e100c8b29183008a011c303860917a5011e0238bdc808b25344038044808f185c5ea404583e617b4319403d807a033a01ac023006a4b6201ec9d500a500a60148000806b458497a4029813618ac01181ff009200d41a78053000e2a9c1c680291ee500d6028809b0c5601243c8802313aa14f401a92b3155d00d61a187991561009e0298006804b00f495d4023878e00041ea800d00a1006e0fb929525c644a401087f910e1004e1a1961d078e06ac08f80230036009420280130bda01247ff8aae804b06ac14e9775004a2abc55386c526e100960d597750dfe1a1c3f087df12aa20149b897f118762c4a00dc11f0356034c06580c10806006c202829d1876035c95e8687018d008e08f81ab03fe0d0cb0e80230146034c06580c10f22186499180c7080a16b418d80c9188205447808ef5004e342c19a4023823e0d0c1e3802326462bf459c93711292239c968835b1685008e08f961d080a008c00185ed0bde015c5894023823e58740d5931515762abc024861925662ac2009c11f0356004c06980cb00372d748bb4013a6122554402931926e24cfc019400381c201c406d40018006004c00d8037014600043ca879304b2032401280bb235610144aa909b2442032c0238a07016612f447e401b8a521fe400180230036028a011c00301561fe400987d90c0e096430480b300461e4c07580bb080a197c0264003806a047c3228055009e00d408f800300260f3402285290042455c58f931916a22bf44a595e9240e012c20240558112004c1e68035015a047a027c04f0e3e00d408f80130ff2008c0108a54809f00d408f80130ff2))) (q (ReplayFast.packedGroup 5 0x2aa002c0030022031c0008007001e00540518005019602ccb49895912ae220446e889505da101401b872b053a2834055893901761aec3c9804100ce00aa008c6070a861e54006c00113aa014400180150146001c00280cb01a60244035400b8002001c0078003002a028c00280cb00861b0c10b800b0d0e1e5430b8343019200ac059805125ce170c4ab80c1111a1e0404893748017000c00a80a3000e002c3818001000a032c0638787002213445bc80d3080a2e141e3800d01e1004600a80070c52002e3618007001e000c00a80a30c12181c01880b30b56172c38f80448013104c06440078002000c0648003002a028c00383432d2a1014200861f01aa0014065917712b22204905823f16e61f7405d4007800a014c0288007080a068cb294007800600540518005019613dc06440058002000c00a80a313ea02cc002811f0e3e1c24003861b001e034c20192a112b2256c46e88510012002c20292d3015630842f480688017000c00280070c36034c3ca854313aa014400a80a300ca03241e39036801306542f281c3149a160a003c003002a028c4fa80b3018e492c4ab8895000e5d7c5348051080a032466180ea800f001400a805e8007008c00380050012000c3ec862900060024002811f00161bfc003801100265ddc4ab895511ce2014a0687c52fe61d5c00b89b50d761e4c24089ab0055005e0008b2f00362c52009c003000e1f82008c0030012001c00886e12eed00462688005023e002c37f895912aa466c402940d2fe64cfc40585e90a3a0024003800100061f645898b1b1632426403087030746307a005c00b000b14a4002400b8012001c00080030fb2017c00880098006183408f80070016008c30f8b230e3e1f843ed895712aa225440280092fe64dc458a8019165d002e001861f0016250c845924b0d55002e01180010346004c306811f00061e1c3ec97f310164dc4005803300a21bfc94d891f2ca202fc3aa85e9080a5e64848828b063621e425e82b32132085c0218b328027000c3c380010fb229a402e87df12ae255444a88050013183408f8003000e0004baf80510ef6493c53484050c3e008c3af880b00122bb458c8a3514822c6a004c00114d21014baf8051000627cca0b872515e228d459a40078c36008c0008003001e1e54303811f0a862754028814f000e002c4a1861721161302003c003001e1e54000854313aa01440a7877b0c0e047c15389f5005e001c04e8aef026e2bb2003c003001e1e54000854313aa01440a78af0800700040118007068600b408f8009001e07fc0248013002e009c001868716862bf401483fb167259647eb4017800e) (q (ReplayFast.packedGroup 1 0xc00a80a30016027c00880c70f0e0014304811f2eee255c4ad88e3112a214400980c10a7a0034064932100b6013402840138c12047c00190870a3a) (ReplayFast.packedGroup 0 0x600540518007001e00240008007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38715 : (runProg 6 (evenMask 217) (s38715,get4 s38715 0) p38715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h104 h109 h111 h120 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38715 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7645,(R u1 Z4 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4258,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1562 32),Z5261,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2386,Z6719,Z2386,Z2386⟩⟩,⟨⟨(R u68 Z166 68),Z3540,(R Z7845 u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),Z4708,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6972,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z366 68),Z3762,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1167,(R (R Z4815 u14 14) u78 78),Z1167,Z1167⟩,⟨(R (R Z2002 u40 40) u47 47),Z6154,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u53 Z2763 53),Z7197,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4002 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1355,Z4967,Z1355,Z1355⟩,⟨(R Z2210 u47 47),Z6430,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2956 57),Z7445,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3378,Z7680,(R u65 Z24 65)⟩,⟨Z888,(R Z4342 u91 91),Z888,Z888⟩,⟨(R (R Z1601 u91 91) u96 96),Z5376,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6829,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3591,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R (R Z4750 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5846,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z7007,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),(R (R Z4849 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6229 u64 64),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2821 53),Z7261,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4030 u14 14) u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1469,Z5015,Z1469,Z1469⟩,⟨(R u111 Z2232 111),Z6493,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 Z3085 124),(R Z7473 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3427,Z7737,(R u68 (R u65 Z62 65) 68)⟩,⟨Z922,Z4510,Z922,Z922⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5476 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u111 Z2486 111),Z6905,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨Z270,Z3639,Z270,Z270⟩,⟨Z1113,(R (R Z4770 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u53 Z1877 53),Z5998,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2701 124),Z7078,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨(R u57 Z1254 57),(R (R Z4874 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z6294,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7339,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z728 u47 47),Z4104,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z1497 u125 125),Z5074,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2270,Z6549,Z2270,Z2270⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3493,(R Z7775 u64 64),(R u4 Z150 4)⟩,⟨(R u4 Z973 4),Z4620,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1726,Z5552,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6935,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z321,Z3707,Z321,Z321⟩,⟨Z1134,(R (R Z4792 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1945 u40 40),Z6074,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2738 117),(R Z7151 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z541,(R (R Z3974 u14 14) u78 78),Z541,Z541⟩,⟨Z1317,(R Z4922 u91 91),Z1317,Z1317⟩,⟨Z2163,Z6361,Z2163,Z2163⟩,⟨(R u57 Z2926 57),Z7418,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4188,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1544,Z5176,Z1544,Z1544⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6610,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7590,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R Z7651 u64 64),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z5276,Z1566,Z1566⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z6763 u64 64),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3550,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1023,(R (R Z4734 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1788,Z5773,Z1788,Z1788⟩,⟨Z2613,(R Z6981 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3780,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1175,(R (R Z4820 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u104 Z2007 104),Z6174,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7234,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4008 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,Z4978,Z1367,Z1367⟩,⟨(R u111 Z2216 111),Z6450,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3012 57),Z7451,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,(R Z7687 u64 64),(R u65 Z28 65)⟩,⟨Z895,(R Z4366 u91 91),Z895,Z895⟩,⟨(R Z1605 u91 91),Z5406,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 Z2452 111),Z6844,(R u111 Z2452 111),(R u111 Z2452 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3596,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1087,(R (R Z4754 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u68 Z1848 68),Z5954,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z7021 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1211,(R (R Z4854 u14 14) u78 78),Z1211,Z1211⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6242,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7286 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4044 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1474,Z5027,Z1474,Z1474⟩,⟨Z2239,Z6506,Z2239,Z2239⟩,⟨(R u124 Z3095 124),(R Z7485 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3443,Z7744,(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,Z4546,Z935,Z935⟩,⟨Z1680,(R Z5493 u91 91),Z1680,Z1680⟩,⟨(R u111 Z2490 111),Z6909,(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3645,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1117,(R (R Z4775 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2707 124),Z7087,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z491 u78 78),Z3876,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z4887 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6309,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7353,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z733,Z4122,Z733,Z733⟩,⟨(R u32 Z1501 32),Z5108,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2278 124),Z6561,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3182 u64 64),Z7567,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3500,(R Z7793 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6939,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z330,Z3722,Z330,Z330⟩,⟨Z1146,(R (R Z4798 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u104 Z1954 104),(R Z6098 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2744 117),Z7177,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,(R (R Z3980 u14 14) u78 78),Z546,Z546⟩,⟨Z1325,Z4931,Z1325,Z1325⟩,⟨Z2175,Z6374,Z2175,Z2175⟩,⟨(R u121 Z2936 121),Z7425,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u111 Z750 111),Z4198,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5192,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2348,Z6634,Z2348,Z2348⟩,⟨(R u111 Z3256 111),Z7601,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7660,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,Z5297,Z1571,Z1571⟩,⟨(R u111 Z2434 111),Z6784,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3570,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),(R (R Z4739 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1813,Z5788,Z1813,Z1813⟩,⟨Z2639,Z6994,Z2639,Z2639⟩⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,⟨Z1179,(R (R Z4838 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6190,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u117 Z2787 117),(R Z7247 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4013 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1399 32),Z4997,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2221 111),Z6462,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7456,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7693,(R u65 Z32 65)⟩,⟨Z905,Z4398,Z905,Z905⟩,⟨(R u32 Z1611 32),(R Z5429 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6868 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨Z238,Z3617,Z238,Z238⟩,⟨Z1095,(R (R Z4759 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5970,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R Z2690 u60 60),Z7038,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z461 u14 14),Z3835,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u120 Z1221 120),(R (R Z4861 u14 14) u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6254,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u117 Z2845 117),Z7297,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z708,Z4056,Z708,Z708⟩,⟨Z1479,Z5041,Z1479,Z1479⟩,⟨Z2253,(R Z6529 u64 64),Z2253,Z2253⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7502,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3465,Z7759,(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,Z4566,Z942,Z942⟩,⟨(R u65 Z1698 65),(R Z5502 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2495 104),Z6917,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z301,Z3671,Z301,Z301⟩,⟨Z1122,(R (R Z4782 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6042,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2722 53),Z7128,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1299,(R (R Z4893 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2141,Z6322,Z2141,Z2141⟩,⟨(R u120 Z2907 120),(R Z7391 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z737,Z4142,Z737,Z737⟩,⟨Z1509,Z5137,Z1509,Z1509⟩,⟨(R u124 Z2284 124),(R Z6567 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7576,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,Z7808,(R u4 Z158 4)⟩,⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1746,Z5692,Z1746,Z1746⟩,⟨Z2576,Z6949,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z335 4),Z3729,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1155,Z1155⟩,⟨(R u104 Z1963 104),Z6118,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2751 117),(R Z7187 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3986 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1336 u122 122),Z4950,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2185 u122 122),(R Z6398 u64 64),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2943 121),(R Z7433 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4218,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1554 32),(R Z5215 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2365,Z6682,Z2365,Z2365⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7632 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7668,(R u65 Z20 65)⟩,⟨Z879,(R Z4322 u91 91),Z879,Z879⟩,⟨Z1594,Z5339,Z1594,Z1594⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6818,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3579,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R (R Z4744 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨Z2648,(R Z7000 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z398 1),Z3794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1183,(R (R Z4843 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u111 Z2021 111),Z6206,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2817 53),Z7253,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4024 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u124 Z1436 124),Z5007,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2225,Z6486,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7464,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3420,(R Z7717 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,Z4474,Z914,Z914⟩,⟨(R u32 Z1618 32),(R Z5462 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6892,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩⟩,⟨⟨Z251,Z3632,Z251,Z251⟩,⟨Z1104,(R (R Z4766 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5986,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u124 Z2694 124),Z7071,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z466 u14 14),Z3841,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z4867 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z6274,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2892 120),(R Z7306 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z716,Z4080,Z716,Z716⟩,⟨Z1487,Z5049,Z1487,Z1487⟩,⟨(R Z2266 u60 60),Z6537,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7514,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3472,(R Z7768 u64 64),(R u4 Z145 4)⟩,⟨(R Z967 u91 91),Z4588,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨Z2499,Z6928,Z2499,Z2499⟩⟩,⟨⟨Z307,Z3682,Z307,Z307⟩,⟨Z1126,(R (R Z4787 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u53 Z2732 53),(R Z7136 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z518,Z3884,Z518,Z518⟩,⟨Z1310,Z4904,Z1310,Z1310⟩,⟨Z2149,(R Z6346 u64 64),Z2149,Z2149⟩,⟨(R u57 Z2918 57),(R Z7410 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u111 Z741 111),Z4166,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1518,Z5155,Z1518,Z1518⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6586,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3211,Z7580,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3534,Z7823,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨Z2585,Z6964,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z346 4),Z3758,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1161,Z1161⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z7192,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),(R Z4956 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z7439,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4246,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u32 Z1558 32),Z5228,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u109 Z2379 109),(R Z6698 u64 64),(R u109 Z2379 109),(R u109 Z2379 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7641,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7647,(R u1 Z5 1)⟩,⟨(R Z809 u96 96),Z4266,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1563 32),Z5266,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2391,Z6721,Z2391,Z2391⟩⟩,⟨⟨(R u68 Z167 68),Z3542,(R Z7851 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z4730,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1770,Z5752,Z1770,Z1770⟩,⟨(R Z2608 u122 122),Z6973,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3763,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1169,(R (R Z4816 u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z2003 u47 47),Z6162,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7198,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4004 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z4969,Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z6434,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,Z7446,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3382,(R Z7681 u64 64),(R u65 Z25 65)⟩,⟨Z889,(R Z4346 u91 91),Z889,Z889⟩,⟨(R (R Z1602 u91 91) u96 96),Z5380,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 Z2445 111),Z6839,(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3593,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z5852,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R Z7008 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1196 32),(R (R Z4850 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6230 u64 64),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u53 Z2822 53),(R Z7264 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4032 u14 14) u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1470,Z5019,Z1470,Z1470⟩,⟨(R u111 Z2233 111),Z6494,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3086 124),Z7479,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3428,Z7739,(R u68 (R u65 Z63 65) 68)⟩,⟨Z924,Z4526,Z924,Z924⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5479 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u111 Z2487 111),Z6906,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3641,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1114,(R (R Z4772 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u53 Z1881 53),Z6002,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7081 u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R Z487 u78 78),Z3873,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z4875 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6298,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7341,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z729 u47 47),Z4116,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1498 u125 125),Z5087,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u124 Z2271 124),Z6550,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3179 u64 64),Z7534,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3495,Z7778,(R u4 Z151 4)⟩,⟨(R u4 Z976 4),Z4650,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6936,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z327,Z3710,Z327,Z327⟩,⟨Z1135,(R (R Z4793 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z1948 u40 40),Z6082,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2740 117),(R Z7166 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3976 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1319,Z4925,Z1319,Z1319⟩,⟨Z2164,Z6362,Z2164,Z2164⟩,⟨(R u57 Z2927 57),Z7421,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4190,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5177,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6614,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3237 u47 47),Z7592,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7655,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1567,Z5283,Z1567,Z1567⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6781,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3563,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),(R (R Z4735 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5778,Z1789,Z1789⟩,⟨Z2623,Z6982,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3782,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1176,(R (R Z4821 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6182,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u117 Z2784 117),(R Z7237 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4009 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z4991,Z1394,Z1394⟩,⟨Z2217,Z6453,Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R Z7452 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7688,(R u65 Z29 65)⟩,⟨Z899,(R Z4368 u91 91),Z899,Z899⟩,⟨(R u32 Z1607 32),Z5407,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2454,(R Z6847 u64 64),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,(R (R Z4756 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5958,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2669,(R Z7030 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),(R (R Z4857 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2071 104),Z6246,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7288,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z705,(R (R Z4045 u14 14) u78 78),Z705,Z705⟩,⟨Z1475,Z5036,Z1475,Z1475⟩,⟨Z2242,Z6514,Z2242,Z2242⟩,⟨(R u124 Z3096 124),Z7490,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3445,(R Z7747 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,Z4550,Z938,Z938⟩,⟨(R u65 Z1689 65),(R Z5494 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2491 104),Z6910,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R Z280 u78 78),Z3647,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1118,(R (R Z4777 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6026 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7108,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R Z492 u78 78),Z3877,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z4888 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6310,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u120 Z2903 120),Z7358,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z734,Z4126,Z734,Z734⟩,⟨(R u32 Z1502 32),Z5127,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2280 124),Z6562,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3183,Z7568,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3501,(R Z7796 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),Z4670,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1738,Z5586,Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6941,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z332,Z3725,Z332,Z332⟩,⟨Z1151,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z7178,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3982 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,Z4935,Z1326,Z1326⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨(R u121 Z2937 121),Z7429,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u111 Z751 111),Z4206,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R Z1551 u78 78),Z5207,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2359,Z6646,Z2359,Z2359⟩,⟨(R Z3259 u125 125),(R Z7604 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,Z7663,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4311,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u111 Z2435 111),Z6789,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z175,Z3574,Z175,Z175⟩,⟨(R u117 Z1053 117),(R (R Z4740 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,Z5800,Z1814,Z1814⟩,⟨Z2645,Z6996,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1180,(R (R Z4839 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u104 Z2013 104),Z6193,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2788 117),Z7248,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z595,(R (R Z4014 u14 14) u78 78),Z595,Z595⟩,⟨(R u32 Z1400 32),Z5000,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2222 111),Z6466,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7457,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,Z7695,(R u65 Z33 65)⟩,⟨Z908,Z4402,Z908,Z908⟩,⟨(R u32 Z1612 32),(R Z5430 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6877 u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z1098,(R (R Z4761 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1859 68),Z5974,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7042,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R Z462 u14 14),Z3837,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u120 Z1224 120),(R (R Z4862 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u104 Z2078 104),Z6258,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2847 117),Z7298,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z710,(R Z4062 u91 91),Z710,Z710⟩,⟨Z1481,Z5042,Z1481,Z1481⟩,⟨(R Z2263 u60 60),(R Z6530 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7508,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3469,(R Z7762 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,Z4570,Z950,Z950⟩,⟨(R u65 Z1700 65),(R Z5508 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2496,Z6920,Z2496,Z2496⟩⟩,⟨⟨Z302,Z3675,Z302,Z302⟩,⟨Z1123,(R (R Z4783 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u117 Z1913 117),Z6046,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z7129,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z514,Z3881,Z514,Z514⟩,⟨Z1300,(R (R Z4896 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2143,Z6330,Z2143,Z2143⟩,⟨(R u57 Z2914 57),(R Z7394 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u111 Z738 111),Z4146,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1511 32),Z5139,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 Z2287 124),Z6570,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7577 u64 64),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3527,(R Z7811 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1749,Z5707,Z1749,Z1749⟩,⟨Z2580,(R Z6958 u64 64),Z2580,Z2580⟩⟩,⟨⟨(R u4 Z339 4),Z3730,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1156,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1156,Z1156⟩,⟨(R u104 Z1965 104),Z6122,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7189,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3988 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1337 u122 122),Z4951,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2186 u122 122),Z6402,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2944 121),Z7434,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 Z768 32),Z4228,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1555 32),(R Z5220 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u109 Z2375 109),(R Z6685 u64 64),(R u109 Z2375 109),(R u109 Z2375 109)⟩,⟨(R u124 Z3296 124),Z7633,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7669,(R u65 Z21 65)⟩,⟨Z882,(R Z4326 u91 91),Z882,Z882⟩,⟨Z1595,Z5361,Z1595,Z1595⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6819,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3581,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R (R Z4745 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨Z2649,Z7001,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),Z3795,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R (R Z4844 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z2058 104),Z6214,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2818 53),(R Z7256 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z637,(R (R Z4026 u14 14) u78 78),Z637,Z637⟩,⟨(R (R Z1441 u91 91) u96 96),Z5010,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2226 111),(R Z6489 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),(R Z7467 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,Z7733,(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,Z4488,Z915,Z915⟩,⟨(R u32 Z1620 32),(R Z5463 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2483 111),(R Z6900 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩⟩,⟨⟨(R Z253 u14 14),Z3633,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1105,(R (R Z4767 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1864 68),Z5989,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7072,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨(R u57 Z1242 57),(R (R Z4869 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z6278,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7321,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z717,Z4094,Z717,Z717⟩,⟨Z1490,Z5056,Z1490,Z1490⟩,⟨(R Z2267 u60 60),Z6538,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7515,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3488,Z7769,(R u4 Z147 4)⟩,⟨(R Z968 u91 91),Z4594,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1713,Z5544,Z1713,Z1713⟩,⟨(R u104 Z2500 104),(R Z6931 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z310,Z3683,Z310,Z310⟩,⟨Z1127,(R (R Z4788 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1931,Z6061,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z7140,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z520,Z3885,Z520,Z520⟩,⟨Z1311,Z4914,Z1311,Z1311⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z7411,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z743,Z4170,Z743,Z743⟩,⟨Z1531,Z5156,Z1531,Z1531⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6594,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7586,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3536,(R Z7826 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),Z4702,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨Z2598,Z6966,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3759,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1162,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1162,Z1162⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z7193,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3993 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R Z4959 u91 91),Z1346,Z1346⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z7442,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4250,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1559 32),Z5233,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u109 Z2380 109),(R Z6710 u64 64),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3317,(R Z7642 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,Z7648,(R u1 Z8 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4270,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1564,Z5267,Z1564,Z1564⟩,⟨(R Z2400 u78 78),(R Z6730 u64 64),(R Z2400 u78 78),(R Z2400 u78 78)⟩⟩,⟨⟨(R u68 Z168 68),Z3543,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),Z4732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5759,Z1782,Z1782⟩,⟨(R Z2610 u122 122),Z6977,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z371 68),Z3775,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1172,(R (R Z4817 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u104 Z2004 104),(R Z6166 u64 64),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7201 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4005 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,Z4972,Z1363,Z1363⟩,⟨Z2213,Z6442,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z7448,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,Z7683,(R u65 Z26 65)⟩,⟨Z890,(R Z4350 u91 91),Z890,Z890⟩,⟨(R Z1603 u96 96),Z5381,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u111 Z2446 111),Z6841,(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3594,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,(R (R Z4752 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z5862,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R Z7015 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),(R (R Z4852 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6234,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7271 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4041 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1471,Z5020,Z1471,Z1471⟩,⟨(R u111 Z2234 111),Z6498,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 Z3087 124),(R Z7482 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3430,(R Z7740 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z926,Z4529,Z926,Z926⟩,⟨Z1659,(R Z5480 u91 91),Z1659,Z1659⟩,⟨(R u111 (R u104 Z2488 104) 111),Z6907,(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3642,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1115,(R (R Z4773 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u53 Z1883 53),Z6010,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u120 Z2705 120),Z7084,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z488 u78 78),Z3874,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z4883 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2900 120),(R Z7342 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z730 u47 47),Z4118,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R Z1499 u125 125),(R Z5090 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 Z2274 124),Z6553,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3180 u64 64),(R Z7538 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3496,Z7787,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z4652,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,Z5570,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6937,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z328,Z3712,Z328,Z328⟩,⟨Z1137,(R (R Z4794 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u104 Z1951 104),Z6086,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2741 117),(R Z7169 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z3977 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1320,Z4927,Z1320,Z1320⟩,⟨Z2166,Z6366,Z2166,Z2166⟩,⟨(R u57 Z2928 57),Z7423,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z748,(R Z4194 u91 91),Z748,Z748⟩,⟨(R Z1548 u96 96),Z5182,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6622,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u111 Z3245 111),(R Z7596 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7656,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4294,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,Z5284,Z1568,Z1568⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6782,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3566,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨Z2634,(R Z6991 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3784,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1177,(R (R Z4824 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u104 Z2009 104),Z6185,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2785 117),Z7238,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4010 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),Z4995,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z6454,Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z7453,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7690,(R u65 Z30 65)⟩,⟨Z901,Z4374,Z901,Z901⟩,⟨(R u32 Z1608 32),Z5417,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2467,Z6851,Z2467,Z2467⟩⟩,⟨⟨Z225,Z3614,Z225,Z225⟩,⟨Z1090,(R (R Z4757 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5962,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,(R Z7033 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,⟨(R u120 Z1215 120),(R (R Z4858 u14 14) u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6250,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u117 Z2843 117),(R Z7289 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z706,(R (R Z4046 u14 14) u78 78),Z706,Z706⟩,⟨Z1476,Z5037,Z1476,Z1476⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,⟨(R u124 Z3097 124),Z7492,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3446,Z7750,(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,Z4552,Z940,Z940⟩,⟨(R u65 Z1692 65),(R Z5497 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6913,Z2493,Z2493⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1119,(R (R Z4778 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u117 Z1907 117),Z6034,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7117 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨(R Z1282 u91 91),(R (R Z4889 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z7361 u64 64),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4130 u91 91),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1504 32),Z5132,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2281,(R Z6565 u64 64),Z2281,Z2281⟩,⟨Z3200,Z7573,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3503,Z7799,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4672,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1743,Z5671,Z1743,Z1743⟩,⟨Z2560,Z6942,Z2560,Z2560⟩⟩,⟨⟨Z333,Z3726,Z333,Z333⟩,⟨Z1153,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨(R u104 Z1961 104),Z6110,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2747 117),Z7179,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3984 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z4936,Z1328,Z1328⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨(R u121 Z2938 121),Z7430,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z752,Z4210,Z752,Z752⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5208 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2360,(R Z6650 u64 64),Z2360,Z2360⟩,⟨(R u124 Z3291 124),(R Z7611 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3357,Z7665,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4312,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1573,Z5312,Z1573,Z1573⟩,⟨(R u111 Z2437 111),(R Z6792 u64 64),(R u111 Z2437 111),(R u111 Z2437 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3575,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),(R (R Z4741 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨Z2646,Z6997,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z392 1),Z3792,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1181,(R (R Z4840 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u111 Z2014 111),Z6194,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2789 117),Z7250,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z599,(R (R Z4016 u14 14) u78 78),Z599,Z599⟩,⟨(R Z1418 u60 60),Z5001,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2223,Z6474,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7459,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7696 u64 64),(R u65 Z34 65)⟩,⟨Z911,Z4414,Z911,Z911⟩,⟨(R u32 Z1614 32),(R Z5453 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6880 u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z3620,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1101,(R (R Z4762 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u68 Z1860 68),Z5978,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7044,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨Z464,Z3839,Z464,Z464⟩,⟨(R Z1229 u96 96),(R (R Z4863 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u117 Z2848 117),Z7299,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z711,Z4066,Z711,Z711⟩,⟨Z1484,Z5045,Z1484,Z1484⟩,⟨Z2264,Z6533,Z2264,Z2264⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7511 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3470,Z7764,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),Z4582,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1703 65),Z5522,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2497 104),Z6921,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z303,Z3677,Z303,Z303⟩,⟨Z1124,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6050,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2726 53),Z7132,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z515,Z3882,Z515,Z515⟩,⟨Z1302,(R (R Z4897 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨(R u57 Z2916 57),Z7399,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4150,Z739,Z739⟩,⟨(R u32 Z1513 32),Z5141,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2290,Z6581,Z2290,Z2290⟩,⟨(R (R Z3207 u122 122) u125 125),Z7578,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3530,Z7813,(R u68 Z160 68)⟩,⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1755,Z5715,Z1755,Z1755⟩,⟨Z2581,Z6960,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1158,Z1158⟩,⟨(R u104 Z1966 104),Z6126,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2753,Z7190,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1338 u122 122),(R Z4952 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2187 u122 122),Z6406,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),Z7435,(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨(R u32 Z777 32),Z4230,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1556 32),(R Z5221 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u109 Z2376 109),(R Z6686 u64 64),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7634,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7671,(R u65 Z22 65)⟩,⟨Z885,(R Z4330 u91 91),Z885,Z885⟩,⟨Z1599,Z5362,Z1599,Z1599⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6825,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3586,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R (R Z4746 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),Z5842,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z7004,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3797,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R (R Z4847 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6218,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2819 53),Z7257,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4028 u14 14) u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R u111 Z2228 111),(R Z6490 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3083 124),Z7470,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,Z7734,(R u4 (R u1 Z38 1) 4)⟩,⟨Z916,Z4490,Z916,Z916⟩,⟨(R u32 Z1623 32),(R Z5471 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2484 111),Z6901,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R Z254 u14 14),Z3635,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1108,(R (R Z4768 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u120 Z2699 120),Z7073,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z470,Z3861,Z470,Z470⟩,⟨(R u57 Z1248 57),(R (R Z4870 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6286,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u120 Z2894 120),Z7333,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z719,Z4098,Z719,Z719⟩,⟨(R Z1495 u125 125),Z5061,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2268 u60 60),Z6541,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7522,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3489,Z7771,(R u4 Z148 4)⟩,⟨(R Z969 u91 91),Z4602,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1715,Z5545,Z1715,Z1715⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6933,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z315,Z3684,Z315,Z315⟩,⟨Z1128,(R (R Z4789 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1942,Z6062,Z1942,Z1942⟩,⟨(R u53 Z2736 53),Z7141,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨Z1315,Z4920,Z1315,Z1315⟩,⟨Z2154,Z6354,Z2154,Z2154⟩,⟨(R u57 Z2921 57),Z7412,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4182,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1533,Z5158,Z1533,Z1533⟩,⟨(R u109 Z2326 109),(R Z6598 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R Z7587 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3538,Z7828,(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),Z4704,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨Z2602,Z6967,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3760,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1163,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1163,Z1163⟩,⟨(R (R Z1998 u40 40) u47 47),Z6138,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u53 Z2761 53),Z7194,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3994 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R Z4964 u91 91),Z1347,Z1347⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u57 Z2954 57),(R Z7443 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4252,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u32 Z1560 32),Z5234,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u109 Z2382 109),Z6716,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3337,Z7650,(R u1 Z10 1)⟩,⟨Z811,Z4274,Z811,Z811⟩,⟨Z1565,Z5275,Z1565,Z1565⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6754,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩⟩,⟨⟨(R u68 Z169 68),Z3546,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R (R Z4733 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5772,Z1787,Z1787⟩,⟨(R Z2611 u122 122),Z6978,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z372 68),Z3778,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1174,(R (R Z4819 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6170,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7228,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4006 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,Z4977,Z1364,Z1364⟩,⟨(R Z2215 u47 47),(R Z6446 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z7449,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,(R Z7684 u64 64),(R u65 Z27 65)⟩,⟨Z892,(R Z4362 u91 91),Z892,Z892⟩,⟨(R (R Z1604 u91 91) u96 96),Z5402,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 Z2447 111),Z6843,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3595,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1076,Z1076⟩,⟨(R u4 Z1838 4),Z5868,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z7018,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,(R (R Z4853 u14 14) u78 78),Z1209,Z1209⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6238,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7274,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4042 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1473,Z5022,Z1473,Z1473⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨(R u124 Z3088 124),Z7484,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3441,Z7743,(R u68 (R u65 Z65 65) 68)⟩,⟨Z928,Z4530,Z928,Z928⟩,⟨(R u1 Z1663 1),(R Z5492 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6908,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨Z277,Z3644,Z277,Z277⟩,⟨Z1116,(R (R Z4774 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u117 Z1900 117),Z6014,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2706 124),Z7086,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z490,Z3875,Z490,Z490⟩,⟨(R u121 Z1271 121),(R (R Z4884 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7343,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z732,Z4120,Z732,Z732⟩,⟨Z1500,(R Z5101 u91 91),Z1500,Z1500⟩,⟨(R u124 Z2276 124),Z6554,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3181 u64 64),(R Z7551 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,(R Z7790 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z4654,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1735,Z5571,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6938,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z329,Z3719,Z329,Z329⟩,⟨Z1143,(R (R Z4797 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u104 Z1952 104),Z6094,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2742 117),Z7173,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z3978 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1322,Z4930,Z1322,Z1322⟩,⟨Z2173,Z6370,Z2173,Z2173⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4196 u91 91),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5186,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6626 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u111 Z3247 111),Z7597,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R Z7659 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1569,Z5296,Z1569,Z1569⟩,⟨(R u111 Z2432 111),Z6783,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3568,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R (R Z4737 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨Z2635,Z6992,Z2635,Z2635⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3786,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1178,(R (R Z4825 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u104 Z2010 104),Z6186,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2786 117),Z7243,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4012 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1396,Z4996,Z1396,Z1396⟩,⟨(R u111 Z2220 111),Z6458,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3015 57),Z7454,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7692,(R u65 Z31 65)⟩,⟨Z903,Z4382,Z903,Z903⟩,⟨(R u32 Z1609 32),(R Z5421 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6855 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z228,Z3615,Z228,Z228⟩,⟨Z1093,(R (R Z4758 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5966,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2689 u56 56),(R Z7036 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨(R u120 Z1218 120),(R (R Z4859 u14 14) u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6253,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u117 Z2844 117),Z7296,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z707,(R (R Z4048 u14 14) u78 78),Z707,Z707⟩,⟨Z1478,Z5040,Z1478,Z1478⟩,⟨Z2247,Z6526,Z2247,Z2247⟩,⟨(R u124 Z3098 124),(R Z7500 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3460,(R Z7753 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,Z4564,Z941,Z941⟩,⟨(R u65 Z1694 65),(R Z5498 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2494 104),(R Z6916 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨Z1121,(R (R Z4779 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z6038,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z7119,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z505,Z3879,Z505,Z505⟩,⟨Z1288,(R (R Z4892 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z7369 u64 64),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z736,Z4134,Z736,Z736⟩,⟨Z1507,Z5133,Z1507,Z1507⟩,⟨(R u124 Z2282 124),(R Z6566 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3204,Z7574,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z7802 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨Z2575,(R Z6945 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z334,Z3727,Z334,Z334⟩,⟨Z1154,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1154,Z1154⟩,⟨(R u104 Z1962 104),Z6114,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2748 117),Z7184,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3985 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z4940,Z1331,Z1331⟩,⟨(R Z2183 u122 122),Z6394,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2942 121),Z7432,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,Z4214,Z758,Z758⟩,⟨Z1553,(R Z5210 u91 91),Z1553,Z1553⟩,⟨Z2362,Z6674,Z2362,Z2362⟩,⟨(R u120 Z3292 120),(R Z7629 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R Z7666 u64 64),(R u1 Z18 1)⟩,⟨Z864,(R Z4314 u91 91),Z864,Z864⟩,⟨Z1593,(R Z5322 u91 91),Z1593,Z1593⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z6805 u64 64),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3577,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R (R Z4742 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1816,Z5810,Z1816,Z1816⟩,⟨Z2647,Z6999,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z396 1),Z3793,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z4842 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u111 Z2018 111),Z6202,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2806,Z7252,Z2806,Z2806⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4022 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u124 Z1435 124),Z5005,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2224,Z6478,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7460 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R Z7704 u64 64),Z35⟩,⟨Z913,Z4418,Z913,Z913⟩,⟨(R u32 Z1617 32),(R Z5457 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2481 111),Z6884,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R Z250 u14 14),Z3625,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1103,(R (R Z4763 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5982,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u120 Z2693 120),Z7048,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z465 u14 14),Z3840,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1235,(R (R Z4866 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7303,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z713,Z4076,Z713,Z713⟩,⟨Z1485,Z5046,Z1485,Z1485⟩,⟨(R Z2265 u60 60),Z6534,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7513,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3471,(R Z7765 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,Z4586,Z966,Z966⟩,⟨Z1706,Z5535,Z1706,Z1706⟩,⟨(R u104 Z2498 104),Z6923,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z304,Z3680,Z304,Z304⟩,⟨Z1125,(R (R Z4785 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6054,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2729 53),Z7133,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z517,Z3883,Z517,Z517⟩,⟨Z1305,(R (R Z4903 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2147,Z6342,Z2147,Z2147⟩,⟨(R u57 Z2917 57),Z7402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 Z740 111),Z4154,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1515 32),Z5148,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6582,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7579,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,(R Z7814 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4691,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1760,Z5716,Z1760,Z1760⟩,⟨Z2582,Z6961,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3756,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1160,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1160,Z1160⟩,⟨Z1968,Z6129,Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z7191,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1339 u122 122),(R Z4954 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2188 u122 122),Z6409,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2951 57),Z7437,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4234,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1557 32),Z5223,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u109 Z2377 109),Z6694,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u124 Z3302 124),Z7638,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R Z7672 u64 64),(R u65 Z23 65)⟩,⟨Z887,(R Z4334 u91 91),Z887,Z887⟩,⟨(R (R Z1600 u91 91) u96 96),Z5366,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z6828 u64 64),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3589,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R (R Z4749 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z5845,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z7005,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),Z3799,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1190 32),(R (R Z4848 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z2060 104),Z6226,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2820 53),Z7260,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z639,(R (R Z4029 u14 14) u78 78),Z639,Z639⟩,⟨Z1450,Z5014,Z1450,Z1450⟩,⟨Z2230,(R Z6491 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3084 124),Z7472,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,Z7736,(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,Z4494,Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5472 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6902,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩⟩,⟨⟨Z264,Z3637,Z264,Z264⟩,⟨Z1110,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1110,Z1110⟩,⟨(R u53 Z1874 53),Z5994,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2700 124),Z7077,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨(R u57 Z1253 57),(R (R Z4871 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),(R Z6290 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7338,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z722,Z4100,Z722,Z722⟩,⟨(R Z1496 u125 125),Z5072,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2269,Z6542,Z2269,Z2269⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7527,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3491,Z7772,(R u4 Z149 4)⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨Z1723,Z5550,Z1723,Z1723⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z317,Z3686,Z317,Z317⟩,⟨Z1129,(R (R Z4790 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1944,Z6070,Z1944,Z1944⟩,⟨(R u117 Z2737 117),Z7148,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3911,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1316,Z4921,Z1316,Z1316⟩,⟨Z2157,Z6358,Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z7414,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z745,Z4186,Z745,Z745⟩,⟨Z1535,Z5163,Z1535,Z1535⟩,⟨(R u109 Z2328 109),Z6602,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7588,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3539,(R Z7829 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),Z4706,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1764,Z5737,Z1764,Z1764⟩,⟨Z2605,(R Z6970 u64 64),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z365 68),Z3761,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1165,(R (R Z4814 u14 14) u78 78),Z1165,Z1165⟩,⟨(R (R Z2001 u40 40) u47 47),Z6150,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u53 Z2762 53),Z7195,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3996 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R Z4965 u91 91),Z1349,Z1349⟩,⟨Z2199,Z6422,Z2199,Z2199⟩,⟨(R u57 Z2955 57),Z7444,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4254 u91 91),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 Z1561 32),Z5257,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2385,Z6717,Z2385,Z2385⟩,⟨Z3321,Z7644,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38715 ok38715)
