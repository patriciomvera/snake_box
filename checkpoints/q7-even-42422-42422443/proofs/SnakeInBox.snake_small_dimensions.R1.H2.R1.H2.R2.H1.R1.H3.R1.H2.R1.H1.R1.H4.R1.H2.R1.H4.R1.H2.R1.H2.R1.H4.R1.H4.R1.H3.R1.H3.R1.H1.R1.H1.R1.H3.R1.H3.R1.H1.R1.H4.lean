import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 112157702848540) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7674737324360576057356) (lf 46734412161093) (lf 46734412161093)) (lf 892971)) (node (node (lf 1812062219) (lf 9060614172) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 86869875097630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 990888684977258516) (lf 1679437) (lf 1679437)) (lf 7852564533)) (node (node (lf 83417800140907063963435012) (lf 1135009369605242938) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318457409704) (lf 7516897334) (lf 97318457409704) (lf 97318457409704)) (node (lf 62128917192721) (lf 7231916400593078714404) (lf 62128917192721) (lf 62128917192721)) (lf 3277077)) (node (node (lf 33537051025421) (lf 927836086473162780) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 125351037239386) (lf 1548349) (lf 1548349)) (node (lf 138553297895628) (lf 8191210153817619808312) (lf 138553297895628) (lf 138553297895628)) (lf 3342663))) (node (node (node (lf 1204359) (lf 86863432089605) (lf 1204359) (lf 1204359)) (node (lf 92370185240710) (lf 116555749425180) (lf 92370185240710) (lf 92370185240710)) (node (lf 8412670172896167501956) (lf 7305586271203111387150) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1941613)) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 94564040491052) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1044956069761974292) (lf 114912724033677) (lf 114912724033677)) (lf 1007675)) (node (node (lf 84023517546408279848181766) (lf 125353251864662) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 102261024571450) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 8560118003799113007142) (lf 6107586579) (lf 6107586579)) (lf 3277089)) (node (node (lf 17044242358287) (lf 95663283355676) (lf 17044242358287) (lf 17044242358287)) (node (lf 33538661785629) (lf 846773493613166640) (lf 33538661785629) (lf 33538661785629)) (node (lf 52232909938767) (lf 1153049060304551992) (lf 52232909938767) (lf 52232909938767)) (lf 3490133))) (node (node (node (lf 1220741) (lf 3624108039) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 6845890588) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 7969786151448175050766) (lf 7047028807) (lf 7047028807)) (lf 15906480301)) (node (node (lf 6420178585566483398790) (lf 1026916381478387758) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 837765194645454894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784527) (lf 1153024868766679062) (lf 52232238784527) (lf 52232238784527)) (lf 1720444884831944766)) (node (node (lf 10268893333) (lf 138546787385349) (lf 10268893333) (lf 10268893333)) (node (lf 103366241058964) (lf 112158642667596) (lf 103366241058964) (lf 103366241058964)) (node (lf 990910679573102740) (lf 7969840213335401267248) (lf 990910679573102740) (lf 990910679573102740)) (lf 3408175)) (node (node (lf 999903581552459926) (lf 98962892029980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 8191020978444014092300) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7969930293024530235454) (lf 843875) (lf 843875)) (lf 3375457))) (node (node (node (lf 1384583) (lf 5771591685) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 86867861487646) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 8191327224318187470862) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510992464)) (node (node (lf 11879456911) (lf 116557158711350) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 98962489655348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 1153022670011826202) (lf 131405532684431) (lf 131405532684431)) (lf 3260681)) (node (node (lf 50031738707987) (lf 837756396002066460) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 116556688998484) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 8191291214212866113584) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)) (node (node (lf 1335331) (lf 927843783054671900) (lf 1335331) (lf 1335331)) (node (lf 12819316894) (lf 6936768482219049484300) (lf 12819316894) (lf 12819316894)) (node (lf 13208364209916567371814) (lf 1153035867104346182) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539307)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 113255469662236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 990910674673270796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 909355)) (node (node (lf 13624254603) (lf 138547525812252) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 783720901618548780) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 1153022669609173012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2105529)) (node (node (lf 117110136283283) (lf 112159112429644) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318323159184) (lf 125351037239350) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553901350691461164236816) (lf 7231952429390097743908) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3227927)) (node (node (lf 10478020865789331144716) (lf 94564442800156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107771) (lf 8456503386) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895628) (lf 7969885253729721565240) (lf 138553297895628) (lf 138553297895628)) (lf 3490125))) (node (node (node (lf 1335435) (lf 94566925828124) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 6443155484) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 6493947546356924235790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194605)) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 94564443177004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 6493947550754970746902) (lf 121509793800333) (lf 121509793800333)) (lf 1711436586065756220)) (node (node (lf 86871620378758) (lf 9060483162) (lf 86871620378758) (lf 86871620378758)) (node (lf 64325524299797) (lf 102262098362426) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 8191327237512327004198) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 87421577519247) (lf 95665028186140) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 140750105829436) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451359) (lf 1153030368875036732) (lf 69825364451359) (lf 69825364451359)) (lf 3178841))) (node (node (node (lf 188423) (lf 102258473926663) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1135032458745249820) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1153022669206519822) (lf 5973352521) (lf 5973352521)) (lf 8523751535)) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 95663954804782) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609573945547) (lf 1153035863883120662) (lf 122609573945547) (lf 122609573945547)) (lf 3162371)) (node (node (lf 14563877013) (lf 8456503301) (lf 14563877013) (lf 14563877013)) (node (lf 31339772698647) (lf 113256140849230) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721043) (lf 1153024870511509552) (lf 52232775721043) (lf 52232775721043)) (lf 3424565)) (node (node (lf 253977) (lf 102258474139676) (lf 253977) (lf 253977)) (node (lf 8523341871) (lf 6493947545257412608012) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 990910678028714046) (lf 57731139018789) (lf 57731139018789)) (lf 3514795))) (node (node (node (lf 1384581) (lf 8926216220) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 918821191845249054) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 990874391325884436) (lf 6107537483) (lf 6107537483)) (lf 13577312604388730732592)) (node (node (lf 14027202705) (lf 125353251864630) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 1026919677798645812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 8191210137324945391642) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3195149)) (node (node (lf 102815008776339) (lf 86867458637852) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 1026937271729553492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691760790363645214744) (lf 8191327243009885143088) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522881)) (node (node (lf 11476967587) (lf 102261024309276) (lf 11476967587) (lf 11476967587)) (node (lf 4228325425) (lf 6936804511016068513804) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498665) (lf 999920077514719312) (lf 57731273498665) (lf 57731273498665)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 56628003266595) (lf 113256543404060) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311491) (lf 1153049057351761932) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133264657432618)) (node (node (lf 13624369291) (lf 9060728860) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 94564442882092) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1153024868632461332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17248887001)) (node (node (lf 954862087049461892) (lf 1135020364721520718) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 7600977394952135344186) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 8191210142822503530532) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162395)) (node (node (lf 4228112411) (lf 1135001672419213340) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 125352782102624) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 1153035866164822072) (lf 69825498701915) (lf 69825498701915)) (lf 3490127))) (node (node (node (lf 1597603) (lf 95660598853639) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 138546787303452) (lf 7046766629) (lf 7046766629)) (node (lf 927851487757353094) (lf 1153006176531857422) (lf 927851487757353094) (lf 927851487757353094)) (lf 8389501005)) (node (node (lf 81604190059559036492267526) (lf 810743599364210734) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 94565516967980) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1153006177068728342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141304224653501)) (node (node (lf 3825410071) (lf 138547391594586) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447589) (lf 927853679867445324) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 7674674293757002055728) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227943)) (node (node (lf 122606218076303) (lf 837768490630152220) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916332548268) (lf 7674485122781442850828) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826974) (lf 8191327249606954909756) (lf 1826974) (lf 1826974)) (lf 3342681))) (node (node (node (lf 1237127) (lf 112159246352412) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 8456552476) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 8191210130727875624974) (lf 14027399367) (lf 14027399367)) (lf 7449927759)) (node (node (lf 5435957263) (lf 98964972716084) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 95665968119854) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 1153043560464629782) (lf 114912858267791) (lf 114912858267791)) (lf 3293443)) (node (node (lf 32437673631771) (lf 125353251962980) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835849238) (lf 113258154164302) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 48934106488855) (lf 8191210149419573297200) (lf 48934106488855) (lf 48934106488855)) (lf 3473719)) (node (node (lf 794655) (lf 5771804700) (lf 794655) (lf 794655)) (node (lf 34638576082975) (lf 990876589812301836) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307766132901) (lf 999920076306759742) (lf 130307766132901) (lf 130307766132901)) (lf 3457381))) (node (node (node (lf 1646737) (lf 6442680327) (lf 1646737) (lf 1646737)) (node (lf 26941055131661) (lf 86867861749790) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 990876590349172756) (lf 6107521091) (lf 6107521091)) (lf 811091)) (node (node (lf 1812127763) (lf 918836587491065914) (lf 1812127763) (lf 1812127763)) (node (lf 7583703087) (lf 98964503003188) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 999920073890840602) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 102265185853586) (lf 86868935032860) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178124557991190806554) (lf 8456454230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 1153043562209460272) (lf 14564368537) (lf 14564368537)) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 1135009369000722460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499761) (lf 7010609501709550452748) (lf 499761) (lf 499761)) (node (lf 62129454227497) (lf 140752254074968) (lf 62129454227497) (lf 62129454227497)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 116554004594716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 5682272792713718054926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958091)) (node (node (lf 80999653353768227677749252) (lf 783720902088310828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 918828889500385324) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1153029266679037972) (lf 114912724082829) (lf 114912724082829)) (lf 140753059381432)) (node (node (lf 47832447049751) (lf 8926216278) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840787) (lf 927843785336537146) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 6789194543922755797030) (lf 5839167571) (lf 5839167571)) (lf 3375389)) (node (node (lf 6375596055) (lf 837765192095219740) (lf 6375596055) (lf 6375596055)) (node (lf 8389107765) (lf 8456634464) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001951) (lf 1044956072177893432) (lf 53332690001951) (lf 53332690001951)) (lf 3260753))) (node (node (node (lf 172037) (lf 98959536390151) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 7516930076) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1153012773601722382) (lf 1646665) (lf 1646665)) (lf 15906676941)) (node (node (lf 113810124972175) (lf 954858787440328750) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 94566456623148) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 1153018271696814102) (lf 1695823) (lf 1695823)) (lf 140754468700348)) (node (node (lf 5972893717) (lf 7516979205) (lf 5972893717) (lf 5972893717)) (node (lf 846777897163456660) (lf 112157702963276) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510599237781) (lf 7010609521500759752752) (lf 121510599237781) (lf 121510599237781)) (lf 3391789)) (node (node (lf 122608365592727) (lf 98961818288156) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564735) (lf 6493920523659648335884) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1153043563014766652) (lf 6510338129) (lf 6510338129)) (lf 3473755))) (node (node (node (lf 598057) (lf 116553869918213) (lf 598057) (lf 598057)) (node (lf 3959775267) (lf 7527046288075924013086) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 990906276760911886) (lf 14564270277) (lf 14564270277)) (lf 7449731119)) (node (node (lf 401425) (lf 1135006071070359604) (lf 401425) (lf 401425)) (node (lf 131404458746023) (lf 98962489393204) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439695047) (lf 990888685379911706) (lf 122609439695047) (lf 122609439695047)) (lf 3383707)) (node (node (lf 50031738724379) (lf 774706000279355420) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655849) (lf 1026937269984608340) (lf 3825655849) (lf 3825655849)) (node (lf 12617996332616565440534) (lf 8560172052492199690288) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3440955)) (node (node (lf 794653) (lf 7516635164) (lf 794653) (lf 794653)) (node (lf 69823216672799) (lf 7231862344203410636812) (lf 69823216672799) (lf 69823216672799)) (node (lf 127558718357668) (lf 999920076709412932) (lf 127558718357668) (lf 127558718357668)) (lf 3260777))) (node (node (node (lf 7379454317793767374980) (lf 8926314524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1026907583170740254) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 7231862348601457147924) (lf 13758980235) (lf 13758980235)) (lf 8389566565)) (node (node (lf 1220629) (lf 102261024309255) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 112157702848566) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1153049058291286042) (lf 62128917192783) (lf 62128917192783)) (lf 3326223)) (node (node (lf 1946378253) (lf 810742494416699420) (lf 1946378253) (lf 1946378253)) (node (lf 104466222637210) (lf 138546787385430) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765696389844702937114) (lf 7969840217733447778360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162439)) (node (node (lf 125905692565667) (lf 112156226453532) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 7231979437793722482700) (lf 4765294659) (lf 4765294659)) (node (lf 128108407095464) (lf 1153049062854688862) (lf 128108407095464) (lf 128108407095464)) (lf 3473779))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1135019264605519900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 7969930265536739541004) (lf 55531042054213) (lf 55531042054213)) (lf 909411)) (node (node (lf 9597722763) (lf 138546786828293) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 7822203208151649861676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 1153018271562596372) (lf 44535388921869) (lf 44535388921869)) (lf 7852433461)) (node (node (lf 83418980732527781374738436) (lf 112159112216652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 797232803100295312) (lf 8456421430) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 990888686051000356) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326229)) (node (node (lf 1946329101) (lf 954857684640038940) (lf 1946329101) (lf 1946329101)) (node (lf 4094124085) (lf 6845890650) (lf 4094124085) (lf 4094124085)) (node (lf 14832795852) (lf 1153025970560024632) (lf 14832795852) (lf 14832795852)) (lf 3375437))) (node (node (node (lf 1335431) (lf 86863432089607) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 1135023662652096540) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7674521152677973508110) (lf 1630279) (lf 1630279)) (lf 7584194661)) (node (node (lf 112711552868493) (lf 954857687928700972) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 94564443144236) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 140752253517844) (lf 130306960662733) (lf 130306960662733)) (lf 2072701)) (node (node (lf 87421443301523) (lf 8926396502) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286613) (lf 102263037837370) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1153024869840420902) (lf 1744981) (lf 1744981)) (lf 3326241)) (node (node (lf 34636696870935) (lf 95663551791132) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 846773495223779376) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 8191210156016643063868) (lf 69825364451415) (lf 69825364451415)) (lf 3408215))) (node (node (node (lf 1351813) (lf 9060139036) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 7516979228) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1153018271159943182) (lf 5436416069) (lf 5436416069)) (lf 1135037413527748780)) (node (node (lf 7600770206283894702214) (lf 95666438012974) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 837765196658720814) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232104501263) (lf 8191210135125922136086) (lf 52232104501263) (lf 52232104501263)) (lf 14093884496544365527102)) (node (node (lf 12416393367) (lf 138547391594592) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796951) (lf 113255738163278) (lf 31339772796951) (lf 31339772796951)) (node (lf 120960776315028) (lf 990895283926171696) (lf 120960776315028) (lf 120960776315028)) (lf 3440943)) (node (node (lf 999903581552459918) (lf 98963563118620) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 1153002877862707212) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 990906279982137406) (lf 811043) (lf 811043)) (lf 3408225))) (node (node (node (lf 1646727) (lf 8926183452) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 837756398552432670) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 140752253468686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577312605488510992432)) (node (node (lf 14026940559) (lf 8926183478) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 98964502921268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 7674692296060883664922) (lf 131406606491791) (lf 131406606491791)) (lf 3293449)) (node (node (lf 50031738707979) (lf 918821190502694940) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622745) (lf 116555749523540) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 8560226095687728234544) (lf 53332287348761) (lf 53332287348761)) (lf 3375425)) (node (node (lf 2617548835) (lf 954865381221548060) (lf 2617548835) (lf 2617548835)) (node (lf 12819218590) (lf 990888684440387596) (lf 12819218590) (lf 12819218590)) (node (lf 13208364209366475784230) (lf 1153043563685855302) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 113255738097692) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 999920072951316492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 811083)) (node (node (lf 10403045515) (lf 8455946245) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511147) (lf 6862999537914772619308) (lf 103915728511147) (lf 103915728511147)) (node (lf 12248998395249496195084) (lf 7010609506107596963860) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1908953)) (node (node (lf 117110136316053) (lf 1135019265209892940) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 7516979254) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 990893084097576996) (lf 114912858316945) (lf 114912858316945)) (lf 3277079)) (node (node (lf 1302559) (lf 1026915279751708700) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 125352782102618) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 8191246182614638837816) (lf 1826911) (lf 1826911)) (lf 3359055))) (node (node (node (lf 1597579) (lf 94567060045852) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 125351037157404) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 6789095451536813932558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389501029)) (node (node (lf 918828891648401540) (lf 94566926303276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 94565516918828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 6789095455934860443670) (lf 130306960629901) (lf 130306960629901)) (lf 1711436586065690684)) (node (node (lf 86871553228934) (lf 125353251864666) (lf 86871553228934) (lf 86871553228934)) (node (lf 93089501971846011145191444) (lf 1135009369001033786) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 1153043561538371622) (lf 64327403610133) (lf 64327403610133)) (lf 3227941)) (node (node (lf 105014032031895) (lf 1135002771930857500) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021045) (lf 120960238510160) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 7969930291925018607676) (lf 69825364418639) (lf 69825364418639)) (lf 3211609))) (node (node (node (lf 319495) (lf 102263641554972) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 125352782102556) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 7010609502809062080526) (lf 7047094345) (lf 7047094345)) (lf 7584211023)) (node (node (lf 1140973581) (lf 918833288956182580) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 95664357507118) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 8191327228716233981974) (lf 114912858300559) (lf 114912858300559)) (lf 3195139)) (node (node (lf 14564139161) (lf 8926511200) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 113257214591054) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 7231979457584931782704) (lf 48934106587207) (lf 48934106587207)) (lf 3522869)) (node (node (lf 6509813785) (lf 112155286749212) (lf 6509813785) (lf 6509813785)) (node (lf 8523341855) (lf 6936669403027247153164) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 8191327250706466537534) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375461))) (node (node (node (lf 1646725) (lf 6040027143) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 927828391100006430) (lf 12550758563) (lf 12550758563)) (node (lf 5302214723) (lf 6493947549655459119124) (lf 5302214723) (lf 5302214723)) (lf 958563)) (node (node (lf 1204243) (lf 8926314550) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 98962892390452) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 990906277566218266) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244301)) (node (node (lf 102815008776331) (lf 86867861291036) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 6443188310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438467608) (lf 1153040263674527792) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 1351717) (lf 1026922976333217820) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 7231952416195958210572) (lf 516153) (lf 516153)) (node (lf 62129454243913) (lf 140752254009424) (lf 62129454243913) (lf 62129454243913)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 113257214492700) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 990873291411587086) (lf 125908377182403) (lf 125908377182403)) (lf 1958125)) (node (node (lf 7453250302387237781643) (lf 86870344515614) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 837764095133827116) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531337228) (lf 990896381558767636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 17248886969)) (node (node (lf 954862087250813060) (lf 1026937272199315540) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3691405347) (lf 918836585008037946) (lf 3691405347) (lf 3691405347)) (node (lf 114912791199888) (lf 1153025969217847332) (lf 114912791199888) (lf 114912791199888)) (lf 3195163)) (node (node (lf 6375596059) (lf 94566456066076) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860061) (lf 7517028448) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034719) (lf 990910677626060856) (lf 53332690034719) (lf 53332690034719)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 95666571690012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 8456421404) (lf 3825606697) (lf 3825606697)) (node (lf 109964519030918) (lf 8191093037137563779086) (lf 109964519030918) (lf 109964519030918)) (lf 8389500973)) (node (node (lf 81605370651179753903570950) (lf 95666437537838) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 1135001672419639340) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 6936768487716607623190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141304224522429)) (node (node (lf 5972893719) (lf 125353251864672) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447573) (lf 927853681880711244) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 8191183127821809025072) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260711)) (node (node (lf 122608365592731) (lf 918833285130780700) (lf 122608365592731) (lf 122608365592731)) (node (lf 138551150198964) (lf 990869992742436876) (lf 138551150198964) (lf 138551150198964)) (node (lf 14966964382) (lf 1153040264479834172) (lf 14966964382) (lf 14966964382)) (lf 3359067))) (node (node (node (lf 1368199) (lf 113254932381701) (lf 1368199) (lf 1368199)) (node (lf 3154468899) (lf 138546787516444) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 1153025967741452302) (lf 14564270279) (lf 14564270279)) (lf 7449927727)) (node (node (lf 139277) (lf 98964972765236) (lf 139277) (lf 139277)) (node (lf 96218744414351) (lf 95665028644910) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606508239) (lf 6789194537325686030362) (lf 131406606508239) (lf 131406606508239)) (lf 3416479)) (node (node (lf 50029859676187) (lf 1135032459349426276) (lf 50029859676187) (lf 50029859676187)) (node (lf 11437260579116744491030) (lf 113258154213454) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 1153025970023153712) (lf 52232641372183) (lf 52232641372183)) (lf 3277113)) (node (node (lf 237593) (lf 6040240156) (lf 237593) (lf 237593)) (node (lf 69823216705583) (lf 8191048000041778364428) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 140752253861950) (lf 128108474179749) (lf 128108474179749)) (lf 3408231))) (node (node (node (lf 1384601) (lf 9060483100) (lf 1384601) (lf 1384601)) (node (lf 24741897609229) (lf 86869875015710) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521035) (lf 8191048004439824875540) (lf 6107521035) (lf 6107521035)) (lf 811059)) (node (node (lf 10134659219) (lf 954865384510095418) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 102261024309302) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 1044956070164627482) (lf 53331750412365) (lf 53331750412365)) (lf 3211535)) (node (node (lf 102265185853578) (lf 1134993975837704220) (lf 102265185853578) (lf 102265185853578)) (node (lf 105016045559963) (lf 125351037239382) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311240331416) (lf 1153049059767681072) (lf 119311240331416) (lf 119311240331416)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 102263037575196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 466993) (lf 7674692288364302270476) (lf 466993) (lf 466993)) (node (lf 13282128667113555558440) (lf 1153043564893814872) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 116554273030172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412634141899923931268) (lf 6493929531958414721038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958059)) (node (node (lf 81000833945388945089052676) (lf 810742499852582956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 927836087681400876) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849541) (lf 990906277163565076) (lf 121509793849541) (lf 121509793849541)) (lf 1024123)) (node (node (lf 84022336846697872777953286) (lf 8926265430) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 954865382027067450) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 6936768496512700645414) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 4228112399) (lf 918829986595848220) (lf 4228112399) (lf 4228112399)) (node (lf 4094009373) (lf 138546921832544) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701903) (lf 140752253812792) (lf 69825498701903) (lf 69825498701903)) (lf 3342673))) (node (node (node (lf 303109) (lf 98965106622492) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 138546787336220) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 6936768483318561112078) (lf 4899528773) (lf 4899528773)) (lf 15906676909)) (node (node (lf 113810124955787) (lf 95666437799982) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 837765192095285294) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 7305739397988488773654) (lf 44535523139599) (lf 44535523139599)) (lf 139104060407996)) (node (node (lf 466969) (lf 8926396512) (lf 466969) (lf 466969)) (node (lf 103366442524836) (lf 112157703012428) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311307415701) (lf 7231970450385677025328) (lf 119311307415701) (lf 119311307415701)) (lf 3440941)) (node (node (lf 122608365592719) (lf 98962086723612) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341815) (lf 6936642381429482881036) (lf 4228341815) (lf 4228341815)) (node (lf 6510288977) (lf 1153049060572987452) (lf 6510288977) (lf 6510288977)) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 116557158711324) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 774706003769131038) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 8191291195521168441358) (lf 15638012101) (lf 15638012101)) (lf 16040714415)) (node (node (lf 663569) (lf 102263507337270) (lf 663569) (lf 663569)) (node (lf 131403384938639) (lf 837768493180338228) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 8191147086930162090010) (lf 122609439694991) (lf 122609439694991)) (lf 3178761)) (node (node (lf 50029859659795) (lf 783713199668314140) (lf 50029859659795) (lf 50029859659795)) (node (lf 3825655833) (lf 116555078352980) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1153029268558086192) (lf 1777753) (lf 1777753)) (lf 3473723)) (node (node (lf 794649) (lf 138546787041308) (lf 794649) (lf 794649)) (node (lf 69823216607263) (lf 8191093036038052151308) (lf 69823216607263) (lf 69823216607263)) (node (lf 129757741613220) (lf 140752253911108) (lf 129757741613220) (lf 129757741613220)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 9060532252) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 86868264484894) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 990882087907393556) (lf 13893198019) (lf 13893198019)) (lf 8389566549)) (node (node (lf 46732801122323) (lf 102263641866298) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703057) (lf 113256140750902) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 6789194542823244169252) (lf 62127843418185) (lf 62127843418185)) (lf 3178773)) (node (node (lf 4093878299) (lf 94561624227868) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844155546) (lf 8456503382) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696388194831515674) (lf 8191201146618365050936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211591)) (node (node (lf 125906229436579) (lf 112156629106716) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 990896381021896716) (lf 13356277955) (lf 13356277955)) (lf 909421) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 112158642372636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 990906276626694156) (lf 55531042086981) (lf 55531042086981)) (lf 1007727)) (node (node (lf 10403029131) (lf 138547391594524) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 783720899605282860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 6936804515414115024916) (lf 42336231399437) (lf 42336231399437)) (lf 2105577)) (node (node (lf 83418980840614172431630340) (lf 112159112298572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318457409680) (lf 6443188278) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901283135817486237712) (lf 8560081973902582349860) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162391)) (node (node (lf 4093878293) (lf 94563771711516) (lf 4093878293) (lf 4093878293)) (node (lf 4094124077) (lf 7516979290) (lf 4094124077) (lf 4094124077)) (node (lf 16913244372) (lf 990899682509619256) (lf 16913244372) (lf 16913244372)) (lf 3391821))) (node (node (node (lf 1597575) (lf 86870478536732) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 116556688949276) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 8191029986742780477454) (lf 47834058006599) (lf 47834058006599)) (lf 8389533805)) (node (node (lf 774698310208405636) (lf 94566926172204) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 94565516886060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 1153043560330412052) (lf 121510062301325) (lf 121510062301325)) (lf 1711436586065756268)) (node (node (lf 711652314142883974) (lf 138547391594582) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638464533) (lf 1026922976333529146) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 1153025969352065062) (lf 48933972369429) (lf 48933972369429)) (lf 3391779)) (node (node (lf 34636696870927) (lf 95663954444316) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 140749300326448) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938719) (lf 1153025970828460092) (lf 52232909938719) (lf 52232909938719)) (lf 3424599))) (node (node (node (lf 1613957) (lf 102258473926661) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 138546787385372) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 7674674275065304383502) (lf 5973286981) (lf 5973286981)) (lf 1957999)) (node (node (lf 7600842263877932630150) (lf 1135002772535476270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 918829987938271278) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 990906277297782806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 14093884496544365527102)) (node (node (lf 14563877015) (lf 138546787385351) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 113256140816462) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761551593620) (lf 8191201142220318539824) (lf 118761551593620) (lf 118761551593620)) (lf 3457327)) (node (node (lf 999903581552427150) (lf 1135006070465789980) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 7674521151578461880332) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 8191291221909447508030) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 1187973) (lf 5771591687) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 9297996769550045495326) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1153043559927758862) (lf 1663051) (lf 1663051)) (lf 13577312605488510795824)) (node (node (lf 11879456909) (lf 8926216246) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 98962489688116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 990895282449776666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 927828389891653660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716906541208) (lf 1135023662652194900) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 1153035865627951152) (lf 53332287332425) (lf 53332287332425)) (lf 3408193)) (node (node (lf 87650737709102135901454371) (lf 102260353220636) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228358201) (lf 8191147079233580695564) (lf 4228358201) (lf 4228358201)) (node (lf 1908841) (lf 990910679236673616) (lf 1908841) (lf 1908841)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 113256140750876) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 140752253452300) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 811051)) (node (node (lf 13624270987) (lf 8926511132) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 810742497369554988) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 990895282047123476) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1908921)) (node (node (lf 810731505810817156) (lf 113258758144078) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 138546787385398) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199944) (lf 8560118002699601379364) (lf 114912791199944) (lf 114912791199944)) (lf 3293463)) (node (node (lf 2080595991) (lf 94564845453340) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 8456634458) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 7969930289725995352120) (lf 53332690034775) (lf 53332690034775)) (lf 3408207))) (node (node (node (lf 1335443) (lf 95660598853637) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 6845808668) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 7010456380421731205134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693645)) (node (node (lf 1171471) (lf 94566926385196) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 94566456442924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 7010456384819777716246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 14020088513050675347516)) (node (node (lf 1677910037) (lf 125353386082394) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 102263037886522) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623812) (lf 6936804530807277813808) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309861)) (node (node (lf 122606218076311) (lf 95665967710236) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 17181671523) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 8191291220809935880252) (lf 69825364418591) (lf 69825364418591)) (lf 3227993))) (node (node (node (lf 581639) (lf 112159112134684) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 7517028380) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1153024868229808142) (lf 7047159881) (lf 7047159881)) (lf 7584210991)) (node (node (lf 139279) (lf 927840488210939956) (lf 139279) (lf 139279)) (node (lf 131404458762415) (lf 95665028595758) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945543) (lf 1153040261929697302) (lf 122609573945543) (lf 122609573945543)) (lf 3227907)) (node (node (lf 972878684850667668) (lf 8456503303) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11437260579666835947558) (lf 113258154115150) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 52232775721031) (lf 7969849220534656024624) (lf 52232775721031) (lf 52232775721031)) (lf 3408183)) (node (node (lf 253969) (lf 113254932594716) (lf 253969) (lf 253969)) (node (lf 34638576148527) (lf 7010456379322219577356) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 8560262132181328658494) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391845))) (node (node (node (lf 1253521) (lf 9060433948) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 954849988864278558) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 6936669407425293664276) (lf 6107553867) (lf 6107553867)) (lf 958547)) (node (node (lf 1543675923) (lf 8926396470) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 98963563479092) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125265038) (lf 1153035864151556122) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3260685)) (node (node (lf 837756402512576650) (lf 1026907583170199580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550600218) (lf 125351037190230) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210304249880) (lf 999920075367235632) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178821)) (node (node (lf 29140078370853) (lf 102261426962460) (lf 29140078370853) (lf 29140078370853)) (node (lf 516145) (lf 8191183108030599725068) (lf 516145) (lf 516145)) (node (lf 62129454243881) (lf 1153043564356943952) (lf 62129454243881) (lf 62129454243881)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1135020364117164060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 8191020979543525720078) (lf 125907840344261) (lf 125907840344261)) (lf 1941707)) (node (node (lf 1155085) (lf 86870479077406) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 9297996777246626889772) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 8191210134026410508308) (lf 114912724082885) (lf 114912724082885)) (lf 17248755897)) (node (node (lf 1237015) (lf 116557158940756) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 918836586081779770) (lf 3691405331) (lf 3691405331)) (node (lf 114912791167120) (lf 1044956070835716132) (lf 114912791167120) (lf 114912791167120)) (lf 3244315)) (node (node (lf 2080563215) (lf 810743593928343580) (lf 2080563215) (lf 2080563215)) (node (lf 4094074925) (lf 8456552544) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 8191327247407931654200) (lf 53332690001999) (lf 53332690001999)) (lf 3211601))) (node (node (node (lf 1089541) (lf 98959536390149) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 6443188252) (lf 7046832169) (lf 7046832169)) (node (lf 113263121064070) (lf 6494001589552452780046) (lf 113263121064070) (lf 113263121064070)) (lf 7315497005)) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 94566456492076) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 7010555464011580047382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140754468831452)) (node (node (lf 204821) (lf 125353386082400) (lf 204821) (lf 204821)) (node (lf 101716973625493) (lf 112156629188684) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 8560118009296671146032) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3309863)) (node (node (lf 105014031999119) (lf 927840484519739420) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 5682263784414951669772) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690018385) (lf 999920076172542012) (lf 53332690018385) (lf 53332690018385)) (lf 3391835))) (node (node (node (lf 1630343) (lf 113254932381703) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 8456634396) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1153029266276384782) (lf 15638012103) (lf 15638012103)) (lf 8523735119)) (node (node (lf 3288473613) (lf 1026919680013271092) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 1135002771931398190) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945487) (lf 6936768489915630878746) (lf 122609573945487) (lf 122609573945487)) (lf 3514795)) (node (node (lf 50029725442067) (lf 8926396518) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515577) (lf 113258154295374) (lf 1515577) (lf 1515577)) (node (lf 12617996333166656897094) (lf 7674728336952530599984) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3359035)) (node (node (lf 237585) (lf 6442893340) (lf 237585) (lf 237585)) (node (lf 69823216705567) (lf 1153006176397639692) (lf 69823216705567) (lf 69823216705567)) (node (lf 129757943210180) (lf 1153043563148984382) (lf 129757943210180) (lf 129757943210180)) (lf 3424615))) (node (node (node (lf 1646745) (lf 125353251864604) (lf 1646745) (lf 1646745)) (node (lf 33538393350181) (lf 86867861782558) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 1153006176934510612) (lf 13893214411) (lf 13893214411)) (lf 679987)) (node (node (lf 10403094675) (lf 102261024309253) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 102263037575222) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434573) (lf 140752253567002) (lf 62127843434573) (lf 62127843434573)) (lf 3244303)) (node (node (lf 102264984453258) (lf 86869874556956) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 6845890646) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002698) (lf 7010609525898806263864) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 927853678659469340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969646010416) (lf 8191201122429109239820) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15638241481) (lf 140752388325470) (lf 15638241481) (lf 15638241481)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 116554675683356) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412670170696942895236) (lf 6789077437138304417806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1663147)) (node (node (lf 81000834017446539126980612) (lf 94566925910060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 954857685445673004) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 1153035863748902932) (lf 121509793849485) (lf 121509793849485)) (lf 1040507)) (node (node (lf 84023517438318590189256710) (lf 6443155463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 102260621885498) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 8560081975002093977638) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 6375596047) (lf 927837185984806940) (lf 6375596047) (lf 6375596047)) (node (lf 8389107757) (lf 846758100450377748) (lf 8389107757) (lf 8389107757)) (node (lf 53332689936415) (lf 8560289150480558047288) (lf 53332689936415) (lf 53332689936415)) (lf 3375445))) (node (node (node (lf 565253) (lf 3624108037) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 8456454172) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 7010555459613533536270) (lf 5436416071) (lf 5436416071)) (lf 16980484301)) (node (node (lf 113811198697611) (lf 95666437832750) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 95663954509870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 7969822184643240591382) (lf 52232238784583) (lf 52232238784583)) (lf 1720444884832075870)) (node (node (lf 729113) (lf 7516979207) (lf 729113) (lf 729113)) (node (lf 103366442524820) (lf 1135019264605683788) (lf 103366442524820) (lf 103366442524820)) (node (lf 121510330671253) (lf 7305757426680649449520) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 855771350710796430) (lf 98962489376796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 7010429357724455305228) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 8191246185913173721150) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539291))) (node (node (node (lf 1187975) (lf 116553869918215) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 783713203023888414) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1153035863346249742) (lf 14564335817) (lf 14564335817)) (lf 62129856716849)) (node (node (lf 5436219409) (lf 112159112134710) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 918833286473154612) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491847) (lf 1153018271965249562) (lf 131406606491847) (lf 131406606491847)) (lf 3211529)) (node (node (lf 50029859659787) (lf 810734797835190300) (lf 50029859659787) (lf 50029859659787)) (node (lf 3825639465) (lf 116554675732564) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 1153030368069730352) (lf 53332287348821) (lf 53332287348821)) (lf 3506491)) (node (node (lf 794641) (lf 8456159260) (lf 794641) (lf 794641)) (node (lf 105015911243935) (lf 1153011673955860492) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 1153043563551637572) (lf 57731273252903) (lf 57731273252903)) (lf 3391851))) (node (node (node (lf 1812045835) (lf 7516422149) (lf 1812045835) (lf 1812045835)) (node (lf 59926403915789) (lf 86868935573534) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 6789194534027151147028) (lf 13893197963) (lf 13893197963)) (lf 8389566517)) (node (node (lf 46732801155093) (lf 1026922978548154426) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 116554675683382) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192781) (lf 6936768495413189017636) (lf 62128917192781) (lf 62128917192781)) (lf 3195157)) (node (node (lf 15944730714125) (lf 837764092583575580) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366643761306) (lf 125352782102614) (lf 103366643761306) (lf 103366643761306)) (node (lf 104576584825607806998102042) (lf 1153024871048380472) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227975)) (node (node (lf 99517413531813) (lf 1026932871938015260) (lf 99517413531813) (lf 99517413531813)) (node (lf 111063963566275) (lf 8560145011103226118156) (lf 111063963566275) (lf 111063963566275)) (lf 893027) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 954876376337989660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 1153035863212032012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 909387)) (node (node (lf 11476770955) (lf 138546786828295) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 9297942734051098345516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 7231952420594004721684) (lf 44535388872717) (lf 44535388872717)) (lf 2105561)) (node (node (lf 83418980840616371656237060) (lf 1026932874152804428) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318457376912) (lf 7516930102) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461298454544) (lf 1153018272636338212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211543)) (node (node (lf 4093878285) (lf 94564040146972) (lf 4093878285) (lf 4093878285)) (node (lf 4094124061) (lf 138546787385434) (lf 4094124061) (lf 4094124061)) (node (lf 16913244364) (lf 1153029269094957112) (lf 16913244364) (lf 16913244364)) (lf 3457357))) (node (node (node (lf 1204363) (lf 94560953008133) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 6040502300) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 1153003977508569102) (lf 56630687948871) (lf 56630687948871)) (lf 7584194637)) (node (node (lf 918813498284261508) (lf 94566926204972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 94566456410156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1153049057888632852) (lf 130306155323533) (lf 130306155323533)) (lf 14020088513050675347516)) (node (node (lf 83573018345606) (lf 8926265434) (lf 83573018345606) (lf 83573018345606)) (node (lf 33538661720085) (lf 102261427273786) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 8191291208715307974694) (lf 46734814781461) (lf 46734814781461)) (lf 3178789)) (node (node (lf 52228882882575) (lf 1026916379263352860) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570745373) (lf 140749300523056) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451407) (lf 1153029269363392572) (lf 69825364451407) (lf 69825364451407)) (lf 3490135))) (node (node (node (lf 122887) (lf 102263507337244) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 8456503324) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 8191183109130111352846) (lf 7047028805) (lf 7047028805)) (lf 7584211047)) (node (node (lf 7600842271574514024582) (lf 98964972421172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 95663954772014) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 8191291199919214952470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105596)) (node (node (lf 12416393365) (lf 138547525812320) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930775) (lf 113258154082382) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960574849172) (lf 8560136023695180660784) (lf 120960574849172) (lf 120960574849172)) (lf 3375413)) (node (node (lf 253981) (lf 98964502642716) (lf 253981) (lf 253981)) (node (lf 8523341879) (lf 990874390789013516) (lf 8523341879) (lf 8523341879)) (node (lf 64328477483045) (lf 1153035866567475262) (lf 64328477483045) (lf 64328477483045)) (lf 3490145))) (node (node (node (lf 1253509) (lf 9060401180) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 837756400565698590) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 6789077440436839301140) (lf 5302231115) (lf 5302231115)) (lf 13577312605488242360368)) (node (node (lf 14026940557) (lf 8926265398) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 98964502954036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 1153024869035114522) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 954849988058529820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 116556689047636) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 990910677089189936) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3473729)) (node (node (lf 11208532131) (lf 102260621656092) (lf 11208532131) (lf 11208532131)) (node (lf 516157) (lf 1153018271025725452) (lf 516157) (lf 516157)) (node (lf 62129454243941) (lf 1153040265822011472) (lf 62129454243941) (lf 62129454243941)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 1026933971449659420) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289283) (lf 1153043559793541132) (lf 117111747289283) (lf 117111747289283)) (lf 614443)) (node (node (lf 11476885643) (lf 8455946247) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 954857684640120876) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 8191201126827155750932) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1777849)) (node (node (lf 954846693886673028) (lf 113258624057422) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557187619) (lf 8456503350) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 1153024869706203172) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326231)) (node (node (lf 2080595983) (lf 94565516541980) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 138546921832538) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034767) (lf 8191291218610912624696) (lf 53332690034767) (lf 53332690034767)) (lf 3457359))) (node (node (node (lf 1597587) (lf 95666437472284) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 7516897308) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 8191048001141289992206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315693613)) (node (node (lf 43432789811215) (lf 1135001673023848492) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488437388) (lf 1026915279752134700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 8191048005539336503318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141304224653533)) (node (node (lf 204823) (lf 8926396506) (lf 204823) (lf 204823)) (node (lf 93091568025198314593337364) (lf 927853679464792140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544182333624451366932) (lf 7010591507102250238000) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162407)) (node (node (lf 105014032031887) (lf 98959670804508) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 6936615359831718608908) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827022) (lf 1153035866433257532) (lf 1827022) (lf 1827022)) (lf 3277145))) (node (node (node (lf 1171591) (lf 112155286536199) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 138546787434524) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 990896381156114446) (lf 13490512069) (lf 13490512069)) (lf 8523735143)) (node (node (lf 3288473615) (lf 954862085975212084) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 1135002771931267118) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 140752253534230) (lf 131405666967751) (lf 131405666967751)) (lf 3260675)) (node (node (lf 1269787) (lf 9060728928) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 113257214640206) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 52232775720983) (lf 990896383437815856) (lf 52232775720983) (lf 52232775720983)) (lf 3424567)) (node (node (lf 6509813777) (lf 116553870131228) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705591) (lf 7674539165976971395084) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 1153040264614051902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424613))) (node (node (node (lf 1384593) (lf 6442680325) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 86867459096606) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 7010456383720266088468) (lf 5302214667) (lf 5302214667)) (lf 958515)) (node (node (lf 1812111379) (lf 138547391594550) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 1135006070466150452) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 1153040262198132762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326221)) (node (node (lf 86871821664394) (lf 86868263944220) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178115550791936065562) (lf 7516930134) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 140752253747248) (lf 14564368585) (lf 14564368585)) (lf 3195205)) (node (node (lf 55528894341157) (lf 102262098051100) (lf 55528894341157) (lf 55528894341157)) (node (lf 499769) (lf 1153022669072302092) (lf 499769) (lf 499769)) (node (lf 62129454227529) (lf 999920078051590232) (lf 62129454227529) (lf 62129454227529)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 113258154016796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 1153002877996924942) (lf 125908377247941) (lf 125908377247941)) (lf 1941675)) (node (node (lf 42334217805837) (lf 1134993976442454046) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 918828888426643500) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 990899680093700116) (lf 121510062301387) (lf 121510062301387)) (lf 15638143161)) (node (node (lf 47832446984211) (lf 1135023663256404052) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840803) (lf 927843784262795322) (lf 3959840803) (lf 3959840803)) (node (lf 114912656949392) (lf 1153043561404153892) (lf 114912656949392) (lf 114912656949392)) (lf 3277083)) (node (node (lf 4228112407) (lf 95661135872028) (lf 4228112407) (lf 4228112407)) (node (lf 4094074909) (lf 138546787516512) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701911) (lf 1153040264211398712) (lf 69825498701911) (lf 69825498701911)) (lf 3244369))) (node (node (node (lf 106501) (lf 98964972404764) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 125351037190172) (lf 7046897705) (lf 7046897705)) (node (lf 113263053914246) (lf 7674593210272011567118) (lf 113263053914246) (lf 113263053914246)) (lf 16980484325)) (node (node (lf 81605370723245044590043142) (lf 918829990421299246) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 1135001672419770412) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 7969786155846221561878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140754468831420)) (node (node (lf 3825410069) (lf 8926314592) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 112156629221452) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237829) (lf 1153022671488221232) (lf 121510599237829) (lf 121510599237829)) (lf 3375405)) (node (node (lf 122606218043535) (lf 954862082686615580) (lf 122606218043535) (lf 122606218043535)) (node (lf 138551150149804) (lf 6051198665889813790732) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338137) (lf 140752253845564) (lf 6510338137) (lf 6510338137)) (lf 3440987))) (node (node (node (lf 598033) (lf 113258757996572) (lf 598033) (lf 598033)) (node (lf 3154468875) (lf 138546921832476) (lf 3154468875) (lf 3154468875)) (node (lf 14027399365) (lf 1153030365788028942) (lf 14027399365) (lf 14027399365)) (lf 8523735087)) (node (node (lf 5435957261) (lf 98964972896308) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 95665968250926) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 7969786158045244817434) (lf 131405666967695) (lf 131405666967695)) (lf 3547567)) (node (node (lf 50029725442059) (lf 138547391594608) (lf 50029725442059) (lf 50029725442059)) (node (lf 3825655861) (lf 116554675699796) (lf 3825655861) (lf 3825655861)) (node (lf 12617996333166656897046) (lf 990899681972748336) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3391803)) (node (node (lf 6509797393) (lf 125351036895260) (lf 6509797393) (lf 6509797393)) (node (lf 69823216672815) (lf 6493992581253686394892) (lf 69823216672815) (lf 69823216672815)) (node (lf 129757943210148) (lf 8560181070686570725444) (lf 129757943210148) (lf 129757943210148)) (lf 3457383))) (node (node (node (lf 1646761) (lf 125353386082332) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 86869875048478) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 6789140490831622602772) (lf 13758980291) (lf 13758980291)) (lf 13651140117477859147826)) (node (node (lf 10403111059) (lf 102263507648570) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 112156629106742) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 1153043560733065242) (lf 53331750412361) (lf 53331750412361)) (lf 3260687)) (node (node (lf 1946378261) (lf 783720896249823260) (lf 1946378261) (lf 1946378261)) (node (lf 104466222637226) (lf 7516979286) (lf 104466222637226) (lf 104466222637226)) (node (lf 12765696389844703002650) (lf 7674692312553558081592) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3342661)) (node (node (lf 99517413499043) (lf 112155958018076) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1153024868095590412) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 140753059414120) (lf 15638241449) (lf 15638241449)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 116555078336540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412670172895966150788) (lf 7010438366023221690382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857723052202)) (node (node (lf 81000834017453136398098436) (lf 837764097616855084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 954857685848326188) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 999920073488187412) (lf 121510062301381) (lf 121510062301381)) (lf 1007707)) (node (node (lf 84023517546404981246148614) (lf 9060483158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661834773) (lf 102261024538682) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107586627) (lf 1153018272770555942) (lf 6107586627) (lf 6107586627)) (lf 3244321)) (node (node (lf 6375858207) (lf 954858784151683100) (lf 6375858207) (lf 6375858207)) (node (lf 8389107741) (lf 120956211978260) (lf 8389107741) (lf 8389107741)) (node (lf 69825498701855) (lf 1153043562746331192) (lf 69825498701855) (lf 69825498701855)) (lf 3424597))) (node (node (node (lf 1155205) (lf 8925921308) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 125351037239324) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 7674638246268285353998) (lf 5973286983) (lf 5973286983)) (lf 16980484269)) (node (node (lf 113811198828687) (lf 95666437881902) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 95665967775790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 8191183113528157863958) (lf 44535523106831) (lf 44535523106831)) (lf 1720444884832075838)) (node (node (lf 5973155865) (lf 9060614240) (lf 5973155865) (lf 5973155865)) (node (lf 101167217803412) (lf 112158642536524) (lf 101167217803412) (lf 101167217803412)) (node (lf 120960776315076) (lf 7674692308155511570480) (lf 120960776315076) (lf 120960776315076)) (lf 3522861)) (node (node (lf 999886538786652302) (lf 1026919677798285340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 990873291277369356) (lf 4228341791) (lf 4228341791)) (node (lf 827491) (lf 1153030369009254462) (lf 827491) (lf 827491)) (lf 3318163))) (node (node (node (lf 1253511) (lf 116557292929052) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 810734800788160542) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 990910674807488526) (lf 15638077641) (lf 15638077641)) (lf 62129454063665)) (node (node (lf 9731956877) (lf 113258623778870) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 98962087002164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 6936804518712649908250) (lf 122609439662223) (lf 122609439662223)) (lf 3227913)) (node (node (lf 50031738740763) (lf 86865042718748) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 1135023662652145748) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603545) (lf 990906279042613296) (lf 48934106603545) (lf 48934106603545)) (lf 3522875)) (node (node (lf 10625756948515482959888) (lf 918836583665713180) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12819316910) (lf 6789194529629104635916) (lf 12819316910) (lf 12819316910)) (node (lf 13208364209916567371846) (lf 990906280519008326) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3457387))) (node (node (node (lf 5033271307) (lf 8926396444) (lf 5033271307) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 1134993975838244894) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 927853687049044106) (lf 6936768486617095995412) (lf 927853687049044106) (lf 927853687049044106)) (lf 7852564565)) (node (node (lf 46732801187861) (lf 102263507779642) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526737) (lf 6443155510) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192777) (lf 7010555471708161441828) (lf 62128917192777) (lf 62128917192777)) (lf 3227925)) (node (node (lf 33537051025429) (lf 918828887084204060) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466155389082) (lf 8456634454) (lf 104466155389082) (lf 104466155389082)) (node (lf 139103053717709) (lf 990896383974686776) (lf 139103053717709) (lf 139103053717709)) (lf 3260743)) (node (node (lf 125905692598437) (lf 112157031759900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1153025967607234572) (lf 1613893) (lf 1613893)) (lf 893003) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p29555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e6878c91064a35f27a0c46d1c093cfe020804306813cf612a8eee8d531a6c3544e1184aa384279dc28b0c3d39ce28e85a30aed204e3538e7310251e3e3f6878e9e73168c35e4bcb82ee060c5e54f3790221b5c1fa4ebd8d363af43534f218a523c82170c20b05c11cee0f7873a9e6b09441c28eee8e771a042df862f05da093c1ca85cd05021f3c3ff873a9e5f0bb47974f3386160d5c1a64f1f8e8a1d6a719ce330ced027e02d8f1f013d3cc671487629e5f093c15e47d18fda1f42378c04710021bc40594f2d8c9e177a36fc7fd0dbe016a391c79b03be1d843914f2b8a0e3c16782805a9e531f3c3ff880a9e4f050c03c4f258f521c1640087049e471f5c3dc47f590121fd433b4f0f83be3c3c3844f219e42040c3d586fd90061bf2790c4450ad93c7e78686dc968f03b408e4b45968a16342c78591168d2d165a28b510b422dea5a2c5a30b4e2d1278ecb490b562daa5a6cb710b2a2d325a1c5970b362d0a78dc145024939a65cd8b870b462de2374ce690dd13c6621984ee9e2f0d3c40c874f8ffe1d3a78ac6810fef1ffc3fb86768f5b1ff43d64f138e363c4640086f09e1f1ff438f47958f2a3c3640186e89e17168c76d4b6d8b222db2496c92d125601e249ac933126a01e2784c05b03e61ca436e4f078ada1b8602d86e10f5d3c1636f87fd0f2d1cae3fe872a9e07038c03c4e019c020fd23ddc14b00f105ce2d1851d0aee1eec3e4875d103a0db430486c482e305cc01381709e03381433d85ff0d493bfe1b6875f0af93bf6319839d0d551d7e3af876b0f793bee35083cf0d813be6128825903e11b0e34f859107821b0a3d2c7ff0f493bde3e487909c7f1a840ac8e3e9deb1dac3af47d78fda1f5a741c6111d061d6a73ec6a1079e39f2779c2ed057d204e4098e969de338a44024eef8d420eec73e4eed8a3a16342ba4eeb8d42057c2c985789dd303a428b807706113a563148e948f1720543c54ee78c9e1af2772c4270bbd3b8e2f386629dc311d4256471190021c4276fc6e100b53b7628e85568db31b6439b4edb9cfe1af23efc7df0c21201e34d86c08da71b4c4034ed989ea199273fc69f1026205c36c86d3100a1ed473f85ff0d553a6e34f84690c623a6a76bc0bf09d53b5620b84ac9da71f1c35e4ec39d861e923d9c8150f653b4630386bc9d9f1a743614ecd8caa1b0a3e3c69b1026205c36c86d3100a1ed476646d58daa1f1a766c5790aee17fc33686a4825703dc0954ecb8c921af2764c5871be93b1e2ae85569d730f2470543058c663ae435e4301860a01bc1804ec58c623afa10ec21d05d11afe32b869d07ae1afa761c7ff10313b0623e847b00653afe34e86a51d7b3a3475dc69d0c9e1afa2f1c5c10bc53a7e23a8e9e9d733a3435547db8db21f6c30847dd8c220af43ee88090e813ade36a87ba9d6b18c4759c5a70d3a3acc35288050db2204c3b44eb38b4e11b432a869d0cda1af4289857488f320243da447788f211dc0194eb18d7a144e28987b49d5f0eb431f82a69d5b0bdc3314eab8bce1782754c7d510313a9e2d586bc9d4b20343c3c7ed0f0d3a8e40388090fcd3a866ff87e49d3f190472f4e9d88d21a7474dc8170da61ed440986d9100a1a9433685749d33192474bc69d0d7d3a5617b86649d2718e430f4e918c6e175a747c0bf04ce0f741724e8d9ce6204a742c69d049e3a123a1c7430fab1ffc3ea4e8b84aa0af2744c24f05de0af2703ce070c213a1e07283069d0b0f2417686c51ce20af2741c7ed0fbd3a060ac8e249cff1a7c2ba866d0d5139f618883689cf7095418883708d7b1a7435e4e798aea123c3d988150f0539de12a82f1057939d63d98e73902a20123a2c7ed0e8939c63a287ed103539be02d87530dc31f8c37042c980a60b2410f4e6d808608e40f38206814b00fc14d80a49cd71bf4734c8030e39399e020814700f1399622a80309cc7079c1024e61847608e41534e5f84c2187a72ec14b08c2396a018c0530061396e029823d00f1396607a810c9caf03d40a3810c9cab01c4037805d0063088401884329ca7114426685149ca3015422a80789c9f00fc7254e4d8542390a725c0f5066a0432724ce43014e391e32082a69c8b0dcc0b64e43807e0292394c8030e510076029801c9c8308e402981e704410076110801d00f11de640087788d5b1a6c3aa875d0db21b5440287bb0aee15e433685ff0d5938fe1b786750af538f631b86b69c771a741ec86c49c73117c03c4e359c6a1ab44028e378db21d543f983690c1a19da71ac5fd0c0219dc1b48e338fee1ffc3ac4e3180da15ca717c4231c5b14642ae85549c57196c2774e29902a1d52713c69d06220dc470986be9c3b38742de45138da6205a286c50d00e2144a712c69d07a6195c12a86c31c260db2711c0ff0a6129360ec8a4c9c43070416581be9c3f1c243fe86f48ed31a7432a86bc8daf1b5c3b44e1d9bfe1f0270dc6ab0c020da270cc4110065385e1008e15882e176a1d1c67d0c660e8c3534e13902e1d5e40487569c230c341b44e0f89e616f2706c69d0f661ed436c86d3100a205c35285fb0d791e4e37888010f25382e34e86c1102e1b4c3da84690c6a382c33885749c171a7432b824f1c131afc30888171c0f20243ee4e058d3e146c2ba4e0385da195c1e483f50d7e38063b18dff902a204a6fec6d5103937ee03680730611) (q (ReplayFast.packedGroup 6 0x3f7610083409fb707440e38a429dd711a47754fd98c1615d2569c65715a505ce0ac81729f1f19f47c74fd78c660e9c1404f738c623dca092c14102493f5610085d69fa7084c15e47c78f8e1b0273cc6591cf13f46136837a9f9f08042ed4fcd8cfa1aa27e5c6e310093f2636f86f49d8f14647634fc786220daa7e2c14502513f0e3a586769f8317942eb4fbf85da0fd27dec39f0d553eee03685169f73167c32a8eaf03363d627dbc2011f6b18ec2ed4fb387561aea7d8c38504a20db27d7c65b0c3d3eb613383e29e0b3c142824fab9d6e3ea640e86c09f4f205c36986a49f4b18ac33c86a49f4709841bb4fa1810e390a5a3c51b168d3e7e319839d0d4d383670685750bfe181c3528e8d0d793b4634187f6968f19ec5a38e0d0aea205c7684ec39d86155a7cecdff1da215d27cdceb70aed3e6674686a69f2f03fc1d285330d4e1e844074f9587f610c27c9c14706c93e4623c85749f1f0e943534f8d8cf63d9a3b0c4070ec2016a20ac639082a17527c5c7f5102d3e2613382e89f0f18dc2ea4f85811603027c1cdfb1f03091c1b24f7f8aaa1e943db4f7d84561b7a7bdc14702193de613383769eef0c341b540c78116031a7abcf571ae114b62968e489eeb080419d4f739cea1a9a7b8c6330d4d2d1e23c86d3168d3dbe38286ce9dab18e476a4f6d8c7a1ad27b5c08b01853da623487e09ecf18c43524f658c72105c2ea4f2d9cea1a9278dcef106d93c6631e86b69e0318f42bf86b49dff147477ec4690ae93be612485f89ddb11b42ba452d8a5a1e7c3db4e9d81ee0492744c4690af13a1612a83709cf71e942aa4e79849e1efa273c61909cd39ce1fd84329c971b243674e4988d2381204fc037013d38fe3508efe9c4f1a7c73c43058d360c1270dc69b1c69384634d8e1a9c07007c78c4dfd88d238fa0b9c6a102e52d1e34d8f00902b00fc72448098d3a380a401c6571d0920063128e9c8ed3169c3b447ff879e389a3fec4971bf91e462e087908ff706145e547f98d4238423f9c049168d1fb62e08f2c8fd71a7473947e380763be23f0c69f1dd91f7e34d8efc8fb3050c1b242658c9a3a2210ec26504391f3e1e68e7a8f9b051c725436d8d420db22e5c5bf0b95040601c81008bbf17042ef41f3807607ca0fac03b03e907c601d81f0881300f42044407807a101a205c03d0815027601b809c813300dc04c409b806e026a08fc049023d0476024811c82430124090411b8092046a082c039020902c602380b0816b011c05a40b3808e02ca05bc047016d085e02582168433012c10c421580960852083c039020d103601e840c8437012c10d41038072040a215c04d085510b6026842c88530134214442f809a10ba360c69d0d8117862e085e083cb20240f2473990121ce23c2c8090f091f2640487cc8dc7205437140178fc6005a3b9c7e30ee51cce3f187328ddb1f8c37647998fc61f6237bc7e30ded1dfe3f187988efb1f8c3bf46cd8ffa1b323b8c7fd0ee11cc63fe87308e131ff438446ff8ffa1bfa3b5c7fd0ef91d2e3b5874a8e7f1dac39f47a78f921e9a3d0c7c90f411e263e487888f7f1fb43ef47b18fda1faa3a4c7ff0e911e7e3ff879e8eef1ffc3e747618ec21dda3cdc7610f611e063b0879a8edf1d843c047358f7e1cd2396c7bf0e591b2e40186ca8e5f200c3b7471390061c4a364c8010d911c96400872e8cef1fec33b46e58ff219da371c7f30ced18463f0861083cb1c940f2405b8dca016a36ec6e300b51b6e36e805a8d9f1b6c02d40178d9e005a368c6d1002d1b3636680168d971b2c00b4eab8c8e17047554ecd8b520f540af836b0cea1a741b6860f0c123b3c3dac81710121ed42be4eaf8d3a3b321b4c6a106d10dc6350837086d71a841b5436f8d420dba352c69b0d491aae34d86aa8af31a7c2bc457d8d3e15f22bac69f0ae915de34f85768af71a7c2bd45cd8b7e17322e7c5bf0b9d0236027808c9d4f014478d42c984760b22052c0e501493a3e1308eae9ccb196c747412b80a204aa731c6551d4d396611c8e629caf010472b4e4f847e39925c7c0411cb12b560a38e4e843f014c10f422180a60882219c055086510de02a843688630154218443580aa10d2102c043040902a601f80a8814f00fc053411180820442087c041021d0436020810c818b013c06240c7809e031a093c051024d04a602881288183013c06040c3809e030a055c03f0155049602881248227010408942038086080a104c0430411081e02182068837011420d4419808a106220fc045083d1076022841c8843011421043a38d360e8a55bc69b171d09d613c827517b91b263648016950f2adc17882f7150d2ade56a82ed156d3d8e6d785bb1b653c8609c803d1e413d8668d8d2d069232ca7afcd7d07e6352223fc02f004e11fa6fec4c90a1d1e4632785e08d8b1a7432a84c70d8a37f43c84f5d85c63904154408d811a030a7adc62f03de0a025c7c69f0d3a2e3a7acc46709e6131a7abc3f31b3d349662982b71a493d4e7a983f31eab33740bc8be69ea732240bb8ce09e3300ac23e8f1899272fec0c18c9297a305dc0c18bd09ea3327c0c18c0a9e9f007c010816e9e9b17043298f4c90270f4c4094f4d84261782409c6570eab1a6c40946d98db21d527a5c6790c561a9e34d86a69e930f1c1e088da9e8f0f2c75e473d8fda1cf27a2c3c71139) (ReplayFast.packedGroup 6 0x254859848e81f7192485786bd10361cf43d8881708f21b4c84d89ab134e18f4866899f1346146c2bb814f06f20ee407d855d1341269e1c083ad075625dc4ca82f70c523ab433285e509e213e427e899d133618f423a89a705020a1c3078095096615fc4d18e05133d43362bf86baa1973bd440f8e969c970f1c74b431d8bce191c75640fb903a1b5440b875708f220643cf869d134a1044418882d219a16f486581d103b6077427f8e4b13460d741f7851b1dbe15d429885770e2e183c23980fb063a0da40b250cda15e2692865c81708f220643cf89a5082220c441681db1346146c2ba85310aee182c239847101de04043fb86fb132e0c4c3644e4b903a1b5440b847910321e7c40d87b10c921a744d28411106220b44d185910a36432c2de85750a62076c0ee84ff0bfe182c239847101f6198c3fb82f9061e392a865c81f0dae207436a881708f220643cf869d0b22146c2de85750a62197c30583f5063e1fda864ce970c120da2863c2f705013ab63148eac934f07ac0f785d7134d40e63ed87368dcb1efc3724fc3a0720c2c7e150c5848a0822208c4111349430e32483c11c1143061e08251208142fe2138e630b56206c3c784c4882310444d650bb9dda42e675b880f0d553cc679883f48823104433689a30b223bf475b881d1d9626a2859c469134542c6324862709fa1982850c3c11f9f09441b444118822205c4d48649216110464cd84790822267c85989a2882311e44cd866d0cf619fc34189ab134e265431e89a30b2210442ba8fcf0baa17fc30389771352179485086bc905f09444bb4411933619fc4d384110cf626ac31e8683132a1ce43ab84790cde19b42c885750aee183c2ff860708e6053c85d84a9105e38f48058381217120be0a7899b0cf626ac31e8683132a19fc4d3882f10661acc35e89a910361ec485f897705ee199433185010bca175c0f581fb05020a0c1c2809b13321b9c1be871104da00cc075816503163eb285fc2010bae0abc85ec5e505d6198a85dc66f0d760e041d590b993320f041b450b38da61d5c2c8866d217626ac859863d0d760e04780866f217226641e0836904a225dc1d789950d02269c3428f64a177426c4d450b98b2219b44d486490d7a206c40b87b108f242cc77e899b0c7a1aec1d683ab12ee265431482f70d02198c4d390b78bca3d9285ac3c7132d42ce2ba857f08d2266a858c6bd215f16444d14e178c82385a856c5e51d2e428617b90a1103542ae19b8540a1530d0419d8147021d429e3128fbca13f080431d82a6a1371894355839f213e426a400c6490b22200435e50a58c7212b425a85d501ce17dc2fa8078a14709841be50a18f62198a84fc381073a265c4bb83c704c20df40a787c713450e3633e838d0d4d427675086bca1370e244cc5099882e151a84bc3890d553f5631d8fd4972729345c950958a1a145c07184eea1270aec10a50918106037c72180a7208e0304847c4750cb641ea37cc76f0df1423629480ed020912de3098619096112be25b8615095d12ae255849d0c3d1c8e06d87230a05422e135837c820f177410b400781a600dc09a81070e021bb476f80070135422601b80d70d9d421e016802902e9421622f8516a107060c081508181de05dc08144ed8a520fe420344e789ce13b257ac3c9077a0f0c57a4f098b7637ca393c04b0076078c78482170e4a1c9c36785ef03e541fe0748516a0fb039c28a4ffd80e63ff2009c11b0026085283dc6411fc141e632f8df89e1300ec2f585e71e1141de03b806f0a291bc604086f09d4f03dc753507588821b7a839c0e90a2a01dc18350718c4a19f41cc86a6a0df18fc35d506d8932129c30f506b827203b42a8811ea0d304b407681a7020602cc833c6ff0de941962e9841ca0c703b408150618472087a82fc53b021d417607a810ea0b7038c288505981de05f40815057899a10c282ac085014d414e03d80b30136414678686f2a09f0404809811ca09b3c3404d40b580f602d2825c539021d412603e809902ce1c4437350478106037c06150459bfe3a5a704c6a11c12410e33990419d2e40fe7098368a07b039c053503b8486081281cc30b065b0d5c19647c78b221f1a81bc195025e40a407886f50e12047281ac3df017e0f825afc51d0a322d7a819cdb10b7236aa818c5970b462e02817c5fb1d2d40b671987f8a05703c408d5029810202ca813c70902352d8628e851916c13e5e33e8f968fdb3aec75487eca04b095415f4e73889e39ca0f8c1e303e12df61c18395072e25f25b6cb7d16da2dca811c26706f93eb61be8fad06f1408631986aaa03f0524089501d84c20dea80dce8d0d55406617582e2a02f3a3435450158202404e37e8706a02302140b7500f811605ba806c749065d402e1d586b70c2e0df2804c68306ae0c2c7fac0ff065d0f161e28ff4a00f08c476f4f71874e18b633d8f708b9f18b42e750058132400e3768700a0030c341c1836a9fff27bc7d8898e9ffb01b41834ffb88d212427fcc0ff0a653fce76f8ff29fef195c56647198f661c627fac11916313fce3d785688f2b18fc1d686b6813b1e5404e4b1986ae0c2c1a74b15963213cc58a4ff18c7e1ada7f7c60f06e13fb61c687f89fd7195c7674fe98cae02b415f4fe78cf61aa27f2c25d05553f8e12e82e49fc3097430f4fdf8a3615da2e7c4050b9d))) (q (q (ReplayFast.packedGroup 6 0x32cc07b8cd518fe46dc016802f02ee465c69d845b20ca174c8bd91270a46081c240831b000e435c5f0519798fe02bc65980f719aa05dc09a91d1236e03ac010801b005a476c8df8d3f08be01e40a281231a8214a48ee914301a603348cb8be0a3bb012c8d851bfa3b647440578cb301ee335463f91cf01b605dc09a91b701d6009c29485bb228639ac02680470316064c69e8c3b237e35128edcc7f015e32cc07b8cd502ee04d48e891b701d600bc03880c923b634fc3458d410a5216ec8a18e6b009a011c0c98d3d187645746a251db819203dc66a8177026a46dc07580e31876011c8a18529239d4746017843923a247662198d3ca3af30ec841c4d10861100603d818300ae3c3437e809b0802420a835c4d10a2902be0578d3d08aa04160178432815f31fc0968049007246dc075802d005e47448358d41015e34ec22d90650ba645ec2918207063604142a190d70e02127c5f08edf23ab035c69f40af8aa204b40248039236e03ac013802d07f214a48e9908d0636081c2e2840b0eda1cbc3bc8705015e1b6a8e9c551009246dc07580270df61c043bc87051dbe02be2149161019212e405791b5831646d2835d1d120d6045401682210d2e3d828e8c43f087635048938d3aa0d731fc83591cf9a82473634b86911ebd46e62528d42a24f00b42e982070d2e0cf2835c12d01d600b4017906b0e0e1bf48938d3b20ca174c291820706360412893d06b0e0e1bf40969127211a171418d820689db04b402491b7004e117c22d8d3f1a7642242768be0a36f46dc8dc8d2ca397387c08d51278a520fe4835912708154726381879b0ad1471e8778566a36f088c016868d236d47166a184a917c1470e3498d48a1d743ac0ef50578b7616dc69f8d4508a2415a8e0c17d234d46fe26f80c2a37b080c8798206a37712a405351b9844600b411491b0a36f351c11591b0a36b030c61d51b38902121c0538be0a363088468d51af832a063c65980f719a946b62918529083234ea8d5c3fb089e10628d4c4590ae5469e03e809aa34b10f42144f0f825e0634787811ca2b3092c03c5147825a45648a351a3847a0d928d0c61509dd467e03d80cb0165447e06980cd17c2447c61d519d88a610c28cdc1b1212146660c58195232f424461d519581ee049a8c9c08301be029a8c8c4b909a234f41fc8553085120560428814a09703d48255075809a41d28c7c01b004201e200cc019003e01e28c6c1ad1d4d462e2918572a31312a429b8418a30f01341fc8760a30b0664894518386663dea840c135210146061998e56810f021c044861ea2ff11748bec1450ae545ee2e9841aa2f313040ce80b2a0cb116c8325177857602c2873c23921cd45d625f80b2a2e70684814517180e604a28a1c039228545be01c81390892450a8b6c3f90bba10aa82fc1af1f09141607a905e89af037c721409d88860344243807b013a1412265c4cb09ae187a8b5c45d0a2d45a61c183bd0ff1459e1e09044a2cb0f1c1ab8e011d2d458e1d7906e858b0b14167861e89db10e4038876d09da12040534e9d835a3a728b0c55102390a1e0778325020109fe13f8601050d457e01d813300921134803408d89b60232825c1492095457626f84309c6301c471841f5844a078c0fa515b89be3daa8acd0130205455e3be8edf000a10a2735c1df1cd6040a8aac44f09be3e5271cc0e91c71454e163821f005203128a8c03d088a3b7a8a7c457093e14f420c4bb5810202c23fdc7fb176a05ec5dd47d3854e0ab407280a68f9317343e487d28fdb27a45208a47145228341e084270fd9453629c9138a2970c8c09b8100a29304b48a3c0ed0235451622e907ea2873b7c3808102a283037c04180c0a27f010c01f82aca27b034c89dc07d013144e60a080f3021d44de25280a6a26b03841658306a267020c0625131823a3c942b3512f81ea0442896c79b0ad944ae0bc912aa1e30504878512b81a601f40c680990dd31ba40ef5129825e0472893c7730e15449605380270219448e05c84eaa24307440ec8970a23f06ec88ec4d5208d446e2c6851d0aed44663ab8368a22f20dc41d8078a22b051c089511388ae039c2508516a223205c3ab836a95e70f04579510f829601e4123824305514436073850ea2171c9436751098486081a883c4a5220b039c28b4f1d968a3c72579c3c715e5440e0a98b20a20314e480f50ff8f7a3bd41b550fd88be43ee0748514984f168c2c88b1e963b2c742cb8b20806301240188c268dc31b842b350f98ad21df43d750f79cda439c879c63b0ba900c60258c39009a315c8798221005a00c409350f5828a049a879c04d18ae01dc0398433005e049a878c0f3021910761fd841ca1df1dcc3d750ed98860fcc62450eb8e3a1bf4080403180ea01cc01850e981e6050409350e783ce080a872c0e51c85438e1358376a1c3176c12285d4a1bf190415650dd82922e3a86dc51d0af943661cc8f4aa1af15142548542a1ab0eac35b50d38afa3adc40e8e629ee73dcc77f4f999f321af207dc0fb13513b962e08ee4a1a31ec475650cf8da641c2859cf9f1d463ab2857c30b0dc503ee07d89ac8e4f08c4393509b828604a207dc0fb1349381623384c4934f13c42f2866081f7192485786bd102e1b4c84d89ab08f2206c3d8873d0f0e269c07d899b09fa189c33282eb05ee25dc31f82610556) (ReplayFast.packedGroup 6 0x1b3c2068d3d01d603d466a80c117c2008400d80df083e35040a4845588a601e220fc0eb236e001c07a8cd501e632cc0178123025e012406d86cf081a34f40c68705023a153c6a284df086d103600380f3196603ac09780f519aa0634382811d02363c443bc82071a8e46dc017812301822f8406d8021003600b48b0908d0aa635046a28149064230ec06f807908b234ec1fc842b0972411c0dd8d39069646c2190c08122e9081e01780070246036c0798cb3025e03d466a818d009246dc07582070d9e1c141908d3d22c2473a103c007005a00bc01e803b1a7633f483285d30212081a190c45501d646dc00380f519aa03cc659802f024603045f080db025e0634010802d1e221c1408d822108623d8425c8e6722e6037c61d4123887210f48ec40c182f201f401b80db025e063402486cf0db614ac38287111e1a046c08e816702ca44f404d851d1e6a1d7c77e408d864240a203fc481234d001e2b6840d01ee33540038d47015e350404f8c7f01d605dc0918d3f0b7601fc7908d3a80ff16ec07b8cd502ee11348db80eb00fe450c735804d008e064c69e8c3b22aa351203fc5bb01ee33540bb844d007246dc013802f0a46435c038844f1a7a41d403f871f0f2e077c2818d49031606440c991af090234e46a28c3b083e0304061808d0d8e196c16a86370c3d435e6a185bb01ee33540bb844d007246dc01791ad207a12045f0807d01361bac37790750f02118e69e83210a05048e63f840d01ee33540bb856d000e351c0578d41089a027c01c91b701d600bc0918be100fa435c22b916f0db6450c7868463235945be017804d008e475c69e50d78ada001c6a380af1a82113404f8c7f236e03ac69d85292286151442e412398fe103407b8cd502ee15b40038d47015e3504226809f236e03ac01380210036039c86b8d3b0a52450c02680471a7a30ec22884d100f2048c06150d781ce435a2b6c0af1a8231fc017856d0a5234ec6a180db01a634fc5f084572079447606d80cd01a634fc61d8ba317c115b62b68d3d081a001c6a380af1a82113404f8c7f01d6449c06d80cd01a645bc69f8c3b17c215345d18d44a107033461d4ba3836e44722b6c0af1a8231fc017856d0a4614a469d8d43089e46ac81e849f23aa2f822b6c40d01ee335463f9081000e351c0578d41089a027c01787030f3615b2372c451210510360038d47015e3504226809f18fe46dc075802f196601242068ba31a7614a48a191990a9e15446a28d3d0dca11448bd5199889a45ba5d1c40d196601240038d47015e3504226809f18fe00e48db80eb233246d40818ba30df634fc38281d70fe546d622691b5233201248dd51b5a332012401c91b708ae34fc06d91b4a377350c2268039236e00bc8d6903d093e2f8469f80d3236b16ec8d9cedf0f5e15aa8ccc049007246dc075802f0a9e15446a28d3d089e10c437284b9099a1b7c8a18d3f0f2e15748d684810a05465e24f8d42a2df472408150d7804e1282846c5dd2361118e240809a881b32cc0248007015e350404f8c7f081a34f42a88462894312840534567a376350a231cd471a8211340138183055e159c5f08d4308c601c48dd440d9966009c082807108a2113c69f8d3b2366036c0578d4118fe14a402480071a8e113404f8039236e00b476f86db0e021cbc846840d063617142e4820719f92e8e06d8ba28acf00e48db8027005e05dc0c182af19aa2f846a18d3f0ace40f45d1c5bb0dc11b9621884cd22ba34fc0688c3a8a57036c2dc80490332149676f872103bd142620c84810942414c5f04321897210c20ebc18b03ad0abe0c18be11a8609f6073913683af009c0cc91af1a8a30ec26a80e3018502be3438d48813f31fc09c81371a821a3c696407f897212f425f8d45187606dc061400798fe04d403f8c7f005e001c29191cd1a8214a469d8d4308b612a420c4007a39e09f469d807f015e075c63f91b701d6001c8b791131a7d001e00381d70ab6027c03f427d98fe001c0eb80eb0206156c380807f015e46dc8a8809fa386032463f8cfd004e34b419c8325136e435c053407f98fe01fc09c91ce80ff2f840698be100fe075c0758c7f015e46dc01791430872027c21f91d8813f31fc0eb8be100fe027c24080af01d646dc8a18439005e350413e8d3b083214dc6a1427d887200bc21d91d8813f02bc07581030e021bb404d801100fa01ec66a8c3b01ee32cc8e780eb236e450c21c8103007200bc8b782af1a7e420c69e407f815e075c0038cfd18fe00e48db80eb005e2e8c5d08523239a350409c85290a56149469d8d4308b61064240849f1a7e035c2248edf0db61b7c04f87011e1a1e5c13e82730202026c190807f0b761b94284864b0a0513b624f841883af31fc0eb802f02ee060c66a8be11a8603dc65984ed239e40f629491ad095234ea0ebcc7f007246dc0758027224e32cc0968177030633545f08d4323321a2c6a081d71a7a159c8cb8449088a34fc69d849f2079465e0968049007246dc0178edf0f5e15b682b856c8acf032406d9055094a34fa0ebc049087e15448b0870b0e1e3b7c3cd81d70acd45ee06d8d3e855f10fc8e942a5854a185c157512781ee05dc66a44ed88c2350409c845b1a76115469e83f908be34fc21c807101d6009c2a884ed0ef21c148d29161097212fc8da40af805a4772003d1d1015e)) (q (ReplayFast.packedGroup 6 0x127c29b91aa8e0703a412483028943039c25046ef83ce4182374c4d520b51b768e384068adb119c244456785ee3e7c295cea30cc914261788662895b3e3c1858fca88c71144218440da2e603c48e542e79e221c14059800d02350b7e173861b05bd0b5e32682be85ab18dc35d41d786ee048e30b86ba8187207c76740af902e1d5c7e3405780ae12b204fc5511b5102360428e4280ff18941c640578c82390c257401581da451a003c12d20c500160578007013e015c65980f318fe00e407b8cd5000a01dc8db802f002a01fc0eb91ad0aba34fc2408d43207a2f8406b91c10dd61bbc36f8781009a118a00ac43f002901fe003809f00ae32cc0798c7f236e03ac03f8d3d009a15346a2808d223a450a03fc09f00ae32cc0798c7f01ee33548db80eb00fe030c61d804702ee450a061c02f000a01dc218809f00ae32cc0798c7f01d613448ae8d3f1a8a16d40468103225a1c0a046c057196603cc8938c7e80ff45ec017800500ee10c42689082800f001c00acd3d000a01dc0824007800e10fc220808c800f015c65980f318fe03dc66a817700ae32cc0798c7f000a001c68d823d1a5a08e467e804d013e00e407b8cd500e646dc14386fb0e021de476f807f1a8a030c21483f91a760b5461d80150251030e026800500de009c25c84c318760054061407f80ae32cc0798c7f013e00140038d1b047233f411e8d2d01ee33541438057196603cc63f8039236e013404f8701223a3b7a003c04d000e30ec00a8057196645c40024015813e015c65980f318fe00e407b8cd5000a01cc03b91b701d6062c0db8d4502ee350c00a8edf22861c8429181df0b6e15cc6a04015800a01bc01380db01a6048c69f400780ae32cc0798c7f01ee335400a84b902ee015c65980f719aa013404f80f318fe00e400291b7235e033436f86eb0dea001a00ac0571966013404f80f318fe00e48db807f002a10a43bc80cd0d9d01fe026809f00ae32cc0798c7f007203dc66a800500de46dc01382d7085e10a42ee83f91a8e34ec122824b19fa34b416a8edf0dba1c04396828700fe05f45f042d5800a01bc01380d101960b5216bc057196603dc66a8081009a027c0798c7f0072001403791b701d6009c3bd87790d961b3c1fc80d1019634ec16acd3f09422f8204fc057196603cc04f405780ae02be0578d4080af015c0028077005e15448ec42af8c7238520ebc00500ee00bc29491ad232e34ea091d13717c1047e1fc91a480ff0c940f8826f1c85015e0248115000a01bc8db80eb004e00bc097805719aa03d463f803900fe34fc06d81231dbe1b3c38587790fe6047c8c2818b032e46bc6a28d391876417c16b80c322b6346c7b084b91a7a092c2b3842e80ff015c66a80f518fe03ac0eb912900fe41dc002407f825e009c15780eb0e0e1bf408185230e161df40eb80390092001403b91b7005e12e403f8c3b019a142476f8d3b088a111c046cd410d16351a03fc4d11a7a01fc69d843b0ad901fe0028077005e465c20c405781d6053c0c691290e1a1c1c38587350dfa1df40468c3b00fe34fc295805705aa15b42068d3a85ab034c5f08115000a01bc8db8027018a0ac416a911f1a720fac696823d0486346c67e834b03c6085216ac027018a030c0e082dd05aa174e83680a68adb13548c88d448acf17746a3452b80fe34fc024812f01d60634894870b011a30ec38386fd000a46dc2068d3b007a3b7c21d8d3d09a241da206cd43000a01dc017849f229e106463f8523210101fe024812f01d60634894870b081a1c1c786800500ee46dc01780db1e1e16ec6a08d43083e34ec8c4853717c201fc20c441f807a110c76f440d800a01bc8db8027005e05e45f08d430ace029c69d84a5007a34fc06d840c811b03ac0c691290e1604bc024800500de46dc013802f019a02340bc8be11a86159c0538d3b094a00f469f840d82463b7a046c0cd206e12e4075818d22521c2c37b87071e1a001403b802f000e10c469e4007810201bc03b83211a7e143c240809b23722f82002c007000a34fc0468d41086e38c429c8d42811b14ac20f8c3b019a001469f800701e632cc09780f519aa063402491b7005e103469e8d43229e34ec01e84450d9e3c44046440d883e30ec066800701e632cc09780f519aa063402491b701d645843859151081a34ea295c41f187603340028d3f000e03cc659812f01ea33540c68049236e03ac228845d08ae34f46a08d3b22c24544385441f800a34fc071841f17c246e48c9441f800e001469f84371a82103469d80f3196604bc07a8cd5031a01248db80eb005e034c0bc841f03be4544385916120ae34f221bc0210036052422e8078883f103469d803d000e03cc659812f009246dc38f87210dbe454421c8d410292463a206c0051a7e001c017914f1a85081e374809a800b001c0798cb301ea33548db80eb004e00bc09180c117c2103401e8d3b000a037c2b34005881a00141038d47005e001c09180db01e632cc07a8cd5031a00b461d841f1a7a0c8425f86f50ed64234215441f881a00f469d8007005e113c20f84190a7a350a20fc40d007a34ec07591b7000e03d466a80f3196600bc09180c12389103601780070246036c0798cb3025e03d466a818d009246dc3678f11081a34f420f8c3b205212e421b441f800e03cc659812f009200bc09180db236e) (ReplayFast.packedGroup 6 0xe7c4c44e499d623922942c5230b054a0e2d68b6aa5033adc724527fa47a2ac493ec2ed1599496692c8adb07322caa93dc39f070e2caa93cd24715b549169228aef072e291293bc39d0736291293ac2130bc549ce2d38f40a4e31fdc937c4791fb119de34e8676a4db420c8bc52418d421d5c920526b8b462d1a934c5a31f561faa933c6571d2d45be324916ea32f0e6c1279196a4cb0e7c35452639f4a28fa404c395101149866418c7f0d66320292fc5131dd943263ac90c88cef410c33b87f71dea432640c90c8a0871834821525d8736202292dc3c9158149661c4838315dd495e0ce8c4ca4ab49545778395156549561cc839d1519405e32b83c9073e405c74b52539b66369c2948c90a4a318cc1ce8754a49f16a45a3524d8782492e1de8ad0a493328c0c18c0ca48f0e0c1c389bca48b0e7c1cc89bca48736e462681a719814896912837ea483488c3fa523f88ea12c2210c457084148f617b82f115094056076812d202948ee1d68fa2a473476439f87bca46f0e1c1c289889fc318fc7f0523585e2471a6d5cdab0d663792919c459084148c63598d38a45f0bc43268664a45b011402185daa457163c7a050eb82ee43aa3a5c74b10213efe1e18fbea4530fcc66f5227849e0bb48ec4e3587121a6c1dd83111c694886188867b2441489613083b6a3b7476c1b752238c1a19cc1b452218a32386a90fc6c90dcd48760af81511479486e17582a8a4331724204521788961b7a90ac5e507fe1752909c44b0a05484613383dd06f5483e09d85248583012c02382c09cdf39bc1af51fda05204ec8fe520d83d60a02905c25105ee3ec4904c1792371481e30e82a88e670854399870aa04b0bc432691f9031e4092902c71302c9442e234848e86a30f0c132c21304c90d3e1a783510626012c8858216a4073c4c0ef420780fa034c0bc8206a40318e42ea51ff81de040280ad015023543ae077813521d547f62258fc8a3f713d42b651f9877a09541b651f78c5e1f4439e91f7050a0ffc04a84aea3ef18bc2e551f5870e09448ec83ed1f6147ce1dd8fc6a3e31d7c1b651ef88f21d5c2bd91ed8c1e0db28f5c64b23d5473e0ac91ce8e33009c08741898e3206228f5c4f50cc13cc61c28f3107151d0e0ac8a768bc30af43a185e08e5b09541788f3106d11b4639686d0a3d3116420c51e78a3611b42bd51e58c2a187415651e3808600fc15251e18eca0fd2241c4830cc9477e1c383851321477623a84b2a09b413436d51db8ce61efa8ecc0970c6a0a128ebc14720b9475613083a906f9474e1d48fa29db3192c76c51d1812a46e28e7c51b239b11a42bd51cb810e029a6bacd7507e234ba3e9c7d3010a0ab28e4c0e50155048e091837ca38f193433151c587ba3de256bcbe102f233523c0c05b0f02140a55ccc8102ee3362544cad715122ae256bc2f705da2b5a6c4cd95197a154c6c451c38556464c7f151bf80a2013c0e251bb81d20c22544c2f1151146e63148284a36f1a7c28d87f49c3318e42ea85d703f638628dac5db21c2080a76bc65b1dad46c61e38e989bfb099c1ee837e8c2311a430887bf1dea1ee46fe4f919e7214742d18f91102d46be04280a8a35b1f6c3f2503ba35a03d41a0903b067946b6854820500e6090c087833c8ea30d3415e87450ea146962f28662828302e42734129a13604a40a0833ca33337fc7148e970c123bba8cbc62f05da05e414245098c9a14228c8c6410969462613082a6a30f19241ca82f722c945ee1278f5aa2f30e2435388051c520f0477786090ea9447e4028609223d45d62d486c09dc70bc477151738ca6179c284503985de093c81c82849fdb00a412f87d28f93188c2f387c91f9d3bc67ad873f10210e361c68ef11fd93f3e2f38f4c87170c341c58fcea2e318947d3516f8c4a1d528b6c45d1a851b7622286dc880304d420051578876461a893c04d22ad42ee2c790ba9c4f11a471350638706449a787c43f20c5159e31285668a131894284440d83421032613c0f11e1d030607880c0963b309c58e516181e6049285fc655217d457622b850ea087180c821452d8a3614b2143c137050d0c860688320a2b703448bc5153888e45b289ec13322c144ae097912aa0cb03848a950538196414a083c22b020d07962e181e49dcb039483241d78756075a282c1490a0907c611281f0933305e489e46518ca23b9205ac0cb01691fce09687f28f9f1a843e747cd80821f3226bc0fb1331113e04184d68063011c018441d889e1072899c0df2265433631e90cc9f2b113c7ca4e5980863962174c65b017e0ba2865c3cf219639f28a7c38305e2449a8a3c39905e23cdc8384fa79f4e3a5a89bc2011f6e12a486f512d829e0df2893c3bd1e6245a288fce2906d144760ac8578a1df0ebc35b50d78b4e15e2846c5131d9d420e2fd860120811eee12387baa0cb090414b8308a0c704cc1fc8551081643bc2b450618fea1d341a6505b81ce02aa82bc451099a10d281ec07700ea087c0168126a06f1754102407180ee01c41844f85845617240f9c1e303e53dae07184d503623daa790c61509d539ae32d84e89c7304fc36f4e1581ca02326a3c0e11f091e4e3c9850289df186c30e84ee9a8701b428a4d3d81ce129482a4d3b831e2ed221bc149086e043a61dc6130c360a9a378c6f10df509261248e3881230244047861e8ed7)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc9b35369809608ac36d5367826a040290ec2290692085255dc3c715751d0e90e874312e94d9603a807706c94d8e5c885e7173146860a391a0a6c3091c8dd535f8d661b1a88ac33322294d7600c8e42a6634cc45ca4f379e6e3d2a5a9c6470c962d4a5c5c58d17154d6e23085f8a6b3117428a4f0388ba3c0a9abc6251d654d561e482f11aa54d4e6b783ed1ba5489691283789e43184c790535185da0bdc46151a186660d926f1c6132341378662e84c31bc131966f68de3097e31929a7c467217d4d3640b86d31f491396229845d09c94d2e1d29340a4cb114c87a802f08612dbe5b785970b462e125b7cb770b222dba779c24f1de53fd61e38f329fdb0e7431983c92036499a0fcc63b03f23fb2762c9150cf6242476289548e9719f47fa874b24c94b361f883ed1b49115602a84549d3b050c74e442b87820e2a02dc42b00b54186185868306ae41821e6c653079940fe32b903ea53b1a7c28d868325393fbe0c18bf098a3063c62843718b4614749668fef06e2205c3048ecea69316b476751ed8cde1a9a794c5190ced3b4628d8ed09c370f042d1851d070e05642be92cd23d919ce1de8d528ce3201435544938ce219ac3398e1a8917124c2ff848a8b9f3e3479485cea68f19e48bc5345878240fe3aa8e970cde40fa9a1c3cf1d314d0631286a6a67f0e4431982510eba203c0ac86a70cde0dba78fceb7103a0f0436043cd879a3cf41098f1f05794cf6377821f047a0cea135c26b06fd439604380a49ec343945ff4125800a04947b052cb9982065462647dd849e0bb43ee52bf8f6637fc2bc86071d9d475e6ff87b30a3a168c9658f389f831ac47e086629c1b14742d18e0ca1af11b486b5147a25e0df27eec3c3228d3dd61d491d51fba3dd470b91d6a23f19d433683890782420c95f911f0d4d4cee0e0808b03894ce60218041067d448e2859122969b2d145a64dc18b72370299bc4fd0c4e48ba6a0cd410d66359a723c2610752391a99ac6750af939e62df8e789e5b18ac79653339ab61724683533183b22942997c3d722e14cb606c80d30509037606e80d705093e763d98f9c8ed348ac28987689cf318bc73c532b87960f1c4af43db87b60f5c4af50d1a1a2206a994c3c70d8139f61e48fea9c671a741888e331cf93a9631184051d4a3e32993c6491d9d4c962f386509d4b3a948fd53238bce4b8a990c55d1ad5178e026804b0bc542362d1908d0fd54c5e2369316a63f20343d88508a63b19242d686bca637114c2194ed985e23b6298cc6791f3d456622f9158a62f19547c853158c923e42989c635012e389a988c5971d95388e3418e22a61f16445a3530d86161a0c3fa4b2785e2093c8dc49ed93da2c9a7d5cfab0af127b60ec89eca617139427480bf0b61004e384873100254c2603d80b0a60f0a6c70a53059ad6320c2948d5aa6070eb48374ffb88d218d404b848f08863fea980c3ed1b054bfe05480ab235e4724013806d021a2ae20b7c267238a0df4048816ea5fb02a48d7826d06f94bee036810ca5f3005c38b8164a5ef099c7d752f58a3a168477650ab855e105c85552f38ede000c37052f1870e0e144c94ecd81da450a1eac3d51d99489e1cd9226a433111c90c51df8712477a2e7c67f0b9d12b633e84aca5df04d48a152ed88ba143a417c255105d4bae27884b2a5d311e43f052e78c6e48b2715c0bf1c554b9632584f90cc14b8e3238660a5c30ffc2f28f86a09f03b482752df84aa0da276cc6271db14b761c3838313753f1e1c38fc6a5b7097c10f52d9870e0e0c4e24fef8eae11e47f752d78ce23bf296ac4f90cc9485627e86270cc944c632486609c0b13cc702476f826644c2368c03b0da207d21a9c04b00920d4a215c76f085542f633092150919427e7ea90bd213d3fbe7f7857ca5a7082c16f41f783ee3fb2950c3110d42164428d92a0a5a30f7c0e1525fa582169c92f51c384ba470a877c63f21dd4b1632d92c4a033196c05f820b20314b3e32d8fe2a2eb113436f4ecd9d9a384c8ba52cd9dea207c3ae8eb70a3a168c76792cb8c0e15f2964c61d05c54b1e2c88efc9f8f05647e352c5817e0b8a707c59b1c1d4b0e2cd84f90b794b0632a85a71d9d49b618883cf24d91b8e12e82e285330a2414c861e8b87170c18986e2a57f420c3aa45fd8a3617f295ec65b1fc14aee12782ef05054ae61ff856ca56f0564564502f82b229d27d3c5c1172917f681785fd0c063e9a807c1b1201d1a9631286a4a56b091c73352b3868203d48544fcb8b7e3f2c7d252b181fe327a957c6490caa2d3a956c051009e06f2955c25121954aa628d851916d54a7607f86e325393f6640588050fee1ecc7ec52a788be143a8b8c64922e14a9612e909ea5470c4458252a19df649c440c86030fed4a7e1d583770c2e435294ec747065d40be34d87f50fee205c405902ea537195c94cc7eb252f144c79c52958c923ce2949c09102e949c634f86bd103249c440b51db871e094431491daa0830f4c32b825520814a461778662a51f1fdc3db8574a51b02fc0e24e7b9cf6206230dc61b055540be81786a48bc7193c2f1528b8b4629c2796cf2d1e813c6e78d86a8a0cb08ec8325289a2ce1cda911c7572446381a7e9c24f05da3f4a93ec2f724f94a1e6ff8736996b0f249334c3d996a065461e5277a4ee4a1a3eec5c10ca6084c3ee52879566) (ReplayFast.packedGroup 6 0xc9c06a91648bf3188c0208043008a31dc643832f0b920e0446682eb23c5177e00d804111ae255c4768357272221fc35980ff1911173e4468649236223bc9cc88db07823a5a00ec01b114a19fc446806700ca01a4035862b1f4a203440287d70f6237fc2e7825d0bf219248d888c7073223ac00e8ebf1e8e3b9c2f383b9112644c42ef82e9097a237a2fcc01b111a235c47683c7061617f449745cf914a234c7d288051bfe22342e788ac880b234c2fc888d080a226c4569071100a37fc2e7d1b11139101645285f90c56234c00d867f111a00fc021804504ba1014455892b0732190425786a7055212d4278880d05d611d43d885cf0c9219922e7c01b0cfe22344979387121d1016452801b008201142028c970b9e235c07f887e8b9f006c2fc8f8d100a37fc0208045114a101464b85cf111a019c03491b106ca231c1928d8492572234455890920e220146ff91b111b9233632486629157006c33f888d007e011444d88cb0c8212d423a88d127263cb44664879902e46dc49845f9914a1714034806b0bf222ac43c81d9126d22ae033806500d201ac455892b125a0e0c1cb8846925b24ac446801b114a19fc020892d12ae240431185e707820c3433b90c90eee172c2938ca0925b223432788d3114a019c01f804300d20d9449685e7115a23b412e863f27660aa2496c0411942006c07f8d9906ae20fa495c8d3114a019c034836706ca24b49cc93a512562272496c95711de24ae2f383571b31234e4828395114a07bc469801b0cfe16fc446869d00ce0104021804500d20d9447683571f8631dc2938d0891a709bc032804300d20bdc1848d0719fa4d7c68148ab9156234a482c8d300ce0194034806b1157076488b48a5803622340218045114a235497385d9065a236446b85e5113619ec32490b2914b223401f8043114a22ac454895104ba19244828953272218fc1c082a905d645944744905911a4ea483848ab80361a0c44692e7065a241445588af1e8a3afa452c88d114a24ac9738957230e23ba495c93303b221d2490c5911e3e4b1a488c88d0086011497385d912ae179443148a5808601141d1880d0fae1ec445286438bb618e432148a5911a25448c388e88c87185c30986a304de006c291888d00ca010c02280690612190c2ec85e510c63b144aa83b905c21e42431c6491d590cb602180451f69006e446806700ca01a4035801b065a218c45292e7124224b449593a1120e1474446884d909a3bf2431c88d008623a447182af10c52296196801b114a24444a8494385d63992488c88d00860abc491890912aa193c47ecbfd125d22960218045122222944a98fb5115d22964468625114a22a48d888170da641c446a9397212e23f2488c88d122246c4492c81712331b4c3ef49118c521924021804512a617641e390ac914b2234324804500860abc2ed863b114a22845fe88a6920b010c02289510bb618ec456490380923b32196c01b111a010c02288e1122624542ec85db0bca18ec45186491d5a3a848d8401ba75a006c196489788f23bf200dc01b111a238c7d288ef2742218e46e88e508d23e4432488ec8037223400d891b1f4a250c9d089051232249c234851d0aea213675b881d2651006e446806700360114020812712323d9c40b84791f4a225c2a393a11222240c4268f6910c5240e0208903029e00fc0bc81770ff61acc5e1491183b221a244bc931124a11e428e92f50aee2214488814f02b2054c480889707ba02fc0de4f67911a24649d749178cf23d9a196c88d11c24eac47093ad1032205c3a48757065a228c86c93b511e50cb61969319122d0cb679a93a703de0c2c3408395065943669cc9397122e436446753b5911a00fc0218f351146097448a86490c464d1c48b93910c7e0ebc1c082a9119e4ece1759164a75f4ca444653ad911a4eb44028dff275e4ec632489190d794ebe44688051bfe248c49d8597265124669d7891b0b2224629d7c5970b46249a9d6c8051bfe223447188ed0c923ce447253aba36224529d3c8cf274e3cfa9d4c8051bfe46c447453a7919e0eac47953a591fe4e644564bfd88d23e425fccbf90b922ff29d0c065007e0114035857f0c7a4e829cfd39f09693c562df8f14a74718843158625245a254285dc51d21754b6631286aaa1ff0e2496c49038aee15e428e84691205252e87f8576911b252c0ec888ca74312d4257939f88ea1452636c3ab1e7d2eee5dd817918d94e7647e92e712014e6e47492e711dd4e661d69390a72f0ea479f539580f6032c8289308925724842d1892a8fb716fc3ed87371eb54e4e46685a711a13afe3128ebea723097431f913ea71f462c8ab451181c61442835c0e320d54e360b48dfca0d71144835451188a2134428841a5834a2ed29c5d30f13cd4e261468fa0a70f169c79653858a5200529c1c31106e14e061fc84288e671ccc08d500381a642048019378a6ff10f476f42cb88823b7a070c0e10595309e0bc8c26a6fb1b6c7869378a6f7062c84d537982f2469a9bbc17701de450a9bac18f0641413e0c6904e8dc315443705203831e480c69d5373868e0052827c0f10edd3c76096904e9d9b04b47664e39887e38e25a1cb431e394dc63598586a0a3414404c536f823a1c3c3cd856aa6db1c6472151158a7244529b5caa3012e2cd282fcf0d22750b2e165905ea6cf)) (q (ReplayFast.packedGroup 6 0x3372310c041007e1acc649837315710e8e2fc834f05e2006c0328069060e0c0c02180450e7607bc1d193328bf3006c0328069060e0c0c973834f0cae1a7401f8043008a25442fc88ff18da3a3c46b88ad072a093c317873b03de4d449998bd71a0233f43ed86b30d62121423284b5121117e61a786570bf2235c8b48ef5103e24bc361893a8bf30c0c1a786570b9622b4476832d870a4aaa193c6230792195c7718ea11d750c0e181801b00ca010c0348327060e1b1c6834327854a255c178834e86070a944ab834f05e21b1c1528957069e006c03280410086011403483070792320c2fc88d906060c9c19288af07ea0cb43b389530f62188c99988cc8bf300fc00d806500d20c1c5f3804119060d3c152895726aa010c1ef834106e62214293c17d19b90c0e36382a512ae0d3c32b869d0036019401f804500d209bc127862903de0c0c4a98d5b17ce2e942fc85270fce242c2428e068bf3010c022922d0bb218848d245e3861a41021c6d16511b50d3e1c6834f00360a9446288c30c92172c44c85f90756178a2fccf3f0719178e45992ab1169172e00d806500d20ebc18391e2871b006c461801b11620a9446292e7118201940218069060e0e3444c81ef072a0bdc6838cfd07471acc681438d803601940348307054a2314324803f008618fc74791e3055222d41c0824d219622ca152c5e3071a0e8c3a582a50036172c45a88b3079e45c22e5c5cb0bc70e341d1874b0bc617e4393864311391d2e33d86790a4e244a393c2a50bf219241e492508c874cbc15245f9854a0e8c2f1838d0c92006c45c88b3113219ec1e392508bc7006c032803f008601a43208261060e0aa21d1c5e307920e8c1c682a50bf24e5c79f933907020d54321867b11c214cc4514643a2de0a922fcc5f90cfa45c415245e3854a006c45b838d11723e344028dff236222ca1d1c38d054a006c2e588b7117222d47c688051bfe0e8a2e5c38d054a172c47988db0cf64cba2e5c2a50c4a0f4c2e58393071a216c2f182a48bf30e3415288cf0bc719ec8b845cb87a6172a1d1d34311650e361d188051bfe006c1c685e3117d0e361c683a3100a37fc152801b117a1644765438d874620146ff82a526220e321d1c3a3054a189432480430d4a3e94355867d070217e440d87b10c860abc79f88d48c87006c0218045116e241c46585d91f6e179494888a08bf34ec415243a38bf20a9432486432622006c1d1464389fa189400d8043008a206c40b87b10da6198433289170d56179417583810bb2478c46082ef115117e6152864912362ff449345e38d7e239a1d1c8bb071b1afc47142a58036230c32b82a511fa248a152c2a50746178c02189151212235c45682af0c822544315838d0036230c1eb88ec871b19f400d88c30cae0e343aa88ff0702098489f45cb84aa40fa152c3a3003601940348909115a0c1c2f1891500860abc4a886792746006c461803f054a391c1c0881311fd0e8e2f1801b0082010c1d1891511862424157895106820e0499c82ed0792172a1d1c5e30036010c48a88c31212235c12782af07320e8c1768ef112a1178e2f188ec8be7084c7fa45e38bc617cc468839906ae0c2c3a588688be70f1c33d801b00ce0194034806b0bfa0c2c4589017222d178e00d867b0082010c1a083810d5220146ff8cb51185177e1858f14880b3b2c74686a48807239c27e88dc806b178c2f9401d90361ec4898401b80362234022801d006a3edc9cb8403080a23bc4ab8953120246c42df867f062221e2202c01d006a4e5c00d888d0cf64e8c20288ff22f223b2202c035003a22349cb8f4904ba006c20288050b9f37fc74c45cb86aa3cda202c67b007e010c9a08f8d07020e2486f88f0880700d400e83af272100d6202801d0036223401a867f0cf64e6c1a78403273a31b44ab933906aa14ca201c01d069e22349cd83c72556466432487e5122225421a7c3811e7d00d64468405006a007479f834f0702006c201888525ce31b443a88470b7e0944719851b10d1100e4468405003a4ce41aa8f3f070200d41a785330806255a299c3c705ee38048d845278086011431c85da8807007479f8381006a0d3c636888d078e149c82184028a4f076447b4403911a006c12892ab1c66192428d892e869f007400d888d11de31b446d883f11ca239c28d81590b223c7c2bb4035806a0e7444688e5078e45bc49740359f3e20343eb87b1069e0e74446803511d20f1c8b78950869f010c0228642806b006c446926b11c6006c446926b0a363e7c40886d7100a1ecc405874f0f3e0e74319801d06360ac401a83c70eaa4c3c9278ebd0c0e15ec99c835507ea0bd417990eb0a6614c4201813d069e01248d94405803a006c446889d078e1014457867b1e7e0e048b788ac880b0074636889f113a229c188801b25ce22a433f888d078e146c33b83871051007600d888d114a16fc33f88d3003a226c44e830b114e46dc40b91b1115903f67008ece803b007420288d3003622944468067008200fc03483650bbe173c40d8819102e1f443d887490e9e1d5c07e88ef118e4e649c8883f11b61acc07f83c1200205e45e140fd8eae2234033806500d201ac1e380fd11b24e6488b88c91f8e234207ec88d0c46192400d867f0b7e1a74158803f0086011418583571fea4c342fc852701fa34242e58beb0e4e) (ReplayFast.packedGroup 6 0x29bc2cf85990b262dc2537ca6f14ee16345394a6f8b2e164453744e589ca2d0a64bc5b90b6e379a5ecc03d007600dc5ec4c87990e492c5964c87a4b60f4c1e78abc98f7056494c430387fe0c0a5a2c23701812d0e5a28b4298f314dc91940198032463c0ba4c77995e06546174b4d80ee01cc2b94b4396862d345c4436f8eae11e40ac911d0aee183c1b741238756048a636c39722c92fae2ff866d0ae92f5e7f78c8a976f183c2ba4ad38a364182557c30d07060da24c5c98b03b22aba057c0af2685255e036836492ab05a41bc49538ca649d24a8c1871779120e324825105ee0f041c29167121238243f28482914f0f1c1c48311114e420c402909692771a0c1868f28926f0e741289344926b01d47dd49339f6e2e42498c62709fa4b8a497c63121723da2496c3c11d2e384c800492b8c9e192456943318662080a493c07d03020592491c25d25b50a4607382910ba7021c2e9491b82664dba48ac0d72381180e3038603251d068607881a102cd1cce48585911f3502c648585912501004e2c886c0801f18ec2eb400d844e004c37a80b1001a003c399491381e2153c08e4911838240d40df490f87a63faa305c90b1d6e164434e851b0aea181c3058ecf261a205a485c5911f512426128864905ee4a248dc4907a3e2479a408d2050de50f461de838907a112ee2db8d6a8927387c8cf43d18926095434d86250c9a0bc4355880d100a20443a287b10f7e38a436b82d7057a48bc91a91f907a20fd406884bb045647f2482c2ef238d240620981090065105607490fd082a145247fc10d005a080a47ec037007600f401c8c7b176e12a463c48f78bfe15d2471c62911c523ce01b803b05ee09fa478c24306c923be1c483c11d2e205c3ab86d30d5219bc708472d877a1cb2246c037007a119c31384f5091923b63288ea91cc523a62d681191d8623a2475d2c91cd523a62d68e3a86df19d41b748e78d5639d497a48e58c7609841d491d504023dd43e948e3806e00ec95d48e1801a000c0688fc90165068e07881a302c9006e00d8f0288ab006c22a48df803638623ddc01b0f75092600d824891bb006c88748db8036429246cc01b1d8111de00d847691af006c72d48d580363972469c01b1ca100ce00d803280f3006c03c46e182661b82468c6572119233e5f18d5f090e355a465cbf704ee343a3fac5bf0d020c2c3fa48c98262046a458c64d116122660268898834f11240d348c78d3e3b42462c04d1c711b4602586d0915f19e445748ab8c4622aa310c4f50c41230e3159346918319f49a548bf88ea448a44ec12d113921d60778874917b10ec9c048bb82ee4d9a049c47d0125041622981049173033469d48b781964c2245ac38f24150f461e8902491671a848ed48b18c5240e2256c69b09591b460f186d0915f1a6c7e545fd8cf617f2456c69f1fb122ae3238ee2915318a486348a7878e4662452c03d22ad228e1dd8fc69143189c8fd489fa2b616e4789874a913b03b4080489b852e385244cc0db26fd224e2438642834f16d40d3488d87d635f23bec39f0ef922161c98f1a90ff0eb416a44e98c2618542744879829214e42b942a3851e0a8c271c4e309b6187a43ac17f22950a1e0bb828690d3020406681930df61bf478887110e3a40a40b3858f0e95216e77b87ee908f147492f483f8036456241bc03726f904760c6811c90530334901477d87320e744bc40118dee1df40598011085108f611e87d890270fe421d840a8fb7110c01e80db02761b6a3a5c19d03bd128601b80cb0d9d09f6250827d0a811cee29d814923511c9e26f90468d87006c6fd82488d6302fc32d83dd1f11190e06993788c5f110c2258dd68c43119c32584c48c23022c70145f98c52093c17782808b9732440c18bf68a6b00ac01781748a5f0fcc9804403888a101a1e6c64104c6028415443a3811605d21c6ca8114c20f3c53142698076401a05ec1330239024e13480bd01250d3e27e84f5162d0cb66b791c918190c0e29a866d0a5d0a962ff86aa84f73f1c3af91cc834f04e42a781a70ad63c943f941ef803601447934105820a43d2035d31f20e101a6177917a80cf14742bd40659a922f9c13d8d06808b060c0bb8bc880871ad431f83b0808309541e6401b8036223201fc69f0c21006e032806906064b9c033806b003621d40ec893480370d3c02082550792195c00d806500d20c1c0f791e3070241143f290cb007e010c181863f055218742fc8623245e13c4201803f008a18f425841ef80820d9c1a785f905e20f2400d806500d20c1c18192e70cae0a94021804507be33fc6a581ef0fca0e34454832d27350e3631185c9246907be020834f0cae459a020c34f0bf20bc41e4801b00ca01a418383030cae0a940218045008231b42e5939d113e0f7c46d8cff1a961afc2e490d080830d3c2fc82f10036019403483070606195c021804123c63a3c1c0838d0c5d0106020834f0bf20bc432b889b03de459444e41ef872e20a2020c06500d2019c035804107360e5488b40418bf20d3c178801b00ca01a41838043008233f41d181ef12090e8e18185f925ce0a9446a9187273501061a785f905e20f2400d806500d20c1c18192e7054a010401f862f07464e7431088748c5f0d3c2fc82f10792006c0328069060e0c0c020803f119220dc310c62119062f9c9aa817d06e6))) (q (q (ReplayFast.packedGroup 6 0x3196252850c898313046f08c649fdf0ed41d982a1067d3fae06a80d71ac9010e02183b29fb318943138a029fa338c49ac4fcb830e06145e14cb19962066467b4fc983d2187a7e3cc070306329a793cd531972347c7938c8280b713e427f805a9f77060c5f34fa980de0d927bfd1df12fa0e744f84f5f82ee061467342938c820a4c30f4e6b88ea39aa5becb7d1ae53cee5398f3b02ee3dfa7a2c3eb1a6d34be3208f450a6e12c264dc17d02fe2fda5becd1f0bba3572545cb7d07362a2a622c229193530de1a4834b1a5d308e6118c45069230da781c35720c537de7818f5f07de34da608cdb702f633d2603cbe71822197c6034ca79906329c32f8c9c9bd737ac6b7865f1bed3e7e14d91c89f134ccc6b94c299852063c0c68c1a9eff320c32f8ca699130fcc6444d9b87e6366a7bacca302ee33d279dca7302ee32726cccd991905376e1bf83b499370fcc68f4c7f990605dc66e4c059936060c6024c1388ea3b525dccc131772061c63f4d3588ba15ca2c0c4750b0134162f3898c99f711d431e84b2826304c40064c13830606145f04a95870e0e7c1cd8a9494f74cec0ba81c0808b29ec022817917712ece5d98c1299032f8c0c18c808efb1df44c883951389103e23b840f056533ae87189551bb5337e1b983b4801b0d240064bdf97c20fbc5ef4c8582924172610c049184131ae64d817719d50a7614e8f3a846734141198cfb046234d25e8cc05272a31625dfcbd118e205e45df48e78c4a239a53dc04518d529961c3839f14c929e60e38a7b0bce29e263ecc7d07e60fc46424c6999be05dc6424bc7978e060c6344be987e62fa27b3c47523213d264b184fd12d53d1e17883bd070e34e25b8c4f910ad22560e381d9112927d602b80a68c37184c30d445396e2328427c89f4886b114c21a4f458c8212ca5d9c18317653cfe8ca81c49aa30fcc1f58d5096a719245a94f37805208821fec615240d0ace1fe803284e309c415993949cdb05148ca4137826e450a6ccc13526ed35de33e9340984301346104d15a0ee46ea682c2331a09342e68a8d0a9a63439c8798e6c9833067460c44a1894235dc1f88d309ab3139c23d84328c5f036c0ef871f0e421b7c44c862e987f036461f4d55858a0c02686c18d032e06646744c7d98fa0fbc63f4c67826a319a119c235045a08cc68c8d0c9a7f34fc6aa4d059a0a346611190f71a3134fe221844b1ab1341611782371a0912861f783f31a7d02d62508f110169342e68582311b31345611782371a2933e6029823b00f1325e64b8cf89e5b419c45c4f298e021bb48e04d6399ba2f9c4498d5a9aab358c2238d54983f078c90e42b7856e307c0cd819718313c9e1a580148673090412383389763034c06d80cd17613afe75f86f498cf04ec0978c669e4b013c06f8078987f033406d8c3e8cd30904123833e8ccf19a42fd86669e3701f48024f09a73e145a781c2eb07e23d7a778c18f233d30860238c209dc741448cf46e180921b82165c04d05952b8e2cb858d1479002e09a908126ee1c040058773080d2b7e56f8ae29da3462c4814ecd8fe6404c0034761807a1d82762c6911d211be637c88bc9a43035c36786df1e221bac8cf84f30135347629e810e9a33347468c8235044e348268ccd1d1a3208ac69a4d1d845208dc1198d1c9d8747247218639010d3b060a284549d7f08dc90b42c7894624d210fc2c70476087a6edcfd1006536766998d8f0cbe36725ddc51b0e651fee5dd81870ff5122e04a848a87af2c2c1eb8acc97972df44d8838512f12eee5e58bba983f32b40ca8c2c856f06440c7818d183d003615b800c98af05e40bb8bc2984b063c0c681931849232e6f58c0d090e376a25fcc43097e3572260cc65098212f462b4275845e08cc683406580ca09d446545278a4e2f9a75ec591144d3aee35082550c9a46b491746d984a20e1479a86d91151103e20780329d5314744564e5d8a3a3dfc97a4e5b8722094431991ed06d1394617b8a829c73164499487f5102d122631387b10f0e122497086609c671a0c7fc4e1f8c76187a70ccfdf1cea18b2704c69f09fa11a433287e708f24b5c703401b809e006a701c241052a0c220f4c1e90405246e07884491235000602482e7016600043674dd78902400a6cbc0ed2309361678f8e1a9abf42fc32f88ec995304bc09e8556985330a40ca8ca89aaf157498885971c3931be32d930a86e305641b84bcd98de060c5e64a678e86299a573caa115ce2aa2556ca290b4628d2553cac70b462b22550caa70b22165c5504aa7955a16345534d4b837a070405f85ae99db16ec6764cfd869210320a8c15112d640bc531415182a2440c4f4415182a2057c51a45998b3233f45408b7b0b4a2e225edcd970b763642459cbc117da0c945ed465d812e18a41288469239e05643dc87bd0f0e1cf477a848f23b219744594d3b861649c211fc053047e01e2684c1771949340e857879c8843369c2108dae9a0338749934cff9e32160a573c5a315452b7e57385910b2e2b7a573cae50b462b82571caf115ce16345714cfd99fa4a0c53a4cfd8b524a2a5ebc513258125465eb818512a133e67848dec994313f42798a1296e3290c4fd84f514192c561eb84d696232fd40c18c8e94ef0b1c691434f869e2c54594434f869e2c4c27c8b1094e73374676865f19f129be3248bfc8b33) (ReplayFast.packedGroup 6 0x3d419b8175011e02141e682a91d92184c3088b4286c30ecc343856f06c24924042854702ea3fbc010869706c6028c6a1436187661a1c2b785711f5212dc2c38b431666142c00c836103fa0cfa7d4c3b30ade02142c3817501463fbc010836295432a8417b91589e7f24346f5c2f1154d2f060c38185178135ee7af8c91168314e46db46ef9a461bbc6874547968212948898546980f1aac4028dff1c520dac5968e99165129ce5398179180d2f5e79f81c2921b290c5cc915912192d3e5a1903114862ddc5cc8b29169e2e145eb8e1a9a873b242c38deb22b110d68188435169d34ce2c38d6e910b0e1c5944131819e04c2001cc87163a2ab45538b6d04aa000c33c888499d341146a983c9161d24365948b851d022b32260cb2b165a3b6c590405580aa13044864ab7a6c62e524a3c679170124fe4948947127e253c73f8eca8fff2adc3ff8a469987189480d4bed97120564596419b833635ec1f98d4497cb2f941f98bec98ef063c8294c51802a001c1e18c770df524d69b289351f52145a03ac0751a8530be1f883e71a9d2fee1c2913a816b313c05a8bfa83370fc41f78d328323066c0c88c50833733a40cd8c2e995f330c6868caf033e32b266ac0e921092fa69668d4907ce354a5efcbdf07e22fa2669d15b19aa0fbc669515b87e248a2661c191031a330a771c07b1dc545665b78b98954f2a9c568505b948a291c5148a3524d62872813cb5716ce168c5ae4f8b8a9a10fc2b54f139e2640a21c7c38f074e0e4c549438f95660e3c5954c4b97fa2cf25f8cb8716f22cac586815927051ffe5228a2913d227545218a35147e14741888ecb0b7e19e47c542e79896414c5f8400396562e6c5cb8b0d0c921ffa000c2e700021b3c37a8003204d32f6073915920b5317e09d812f1979316662c8c5ea2b33e848364c598b763162869c51d08da434a6b3cd6d0b6e359a8abcc0b0b6e3022742c3d31d092f4e2298bd2a297061c6065143830a328a89fd13f1ba1450631286291321105620a850c803b00749934b4181ce415215cc2b9168144fe2db8dc8a24737242dd8dc2952f2ac45548aa314de2a5a88fcb2116262c745948b1b0c923922887c2f7119d440e52189bd21ef461c4ea50df8d120cf286cc983139e26dc8c38a20a1a3048c0d981d6a18f076451250bd861a0e0c92050b983b2277a857c64714a127de0ec89f6a0ef192494c49218a3a24827bfc67b2681396e15c8b98926f18cc49b4df18782201c40b87570da6396a1b1c36320ed2a5654a8f7e9bcb37c42db85b91bc937c66f485bb1bdd36066f885b71be92046040902901e220423dac46d0f6a4b026b0d1d50366474a693c8a3161d34461c4838714892c7658e8b2c998f32546c083251a21328607192ec98b716e46e844eb889e02a482d808909d5003662d8d611b1e349c0068cc698e7464c042904697a732845004b55967e025c55a4b41968213cc5aa4183830631cc0bc8bc08307060c0bb8bd2995718e48da4c2b96520f045cc41959956065461545fd878e0c2c2fe40c39dea030a856c04f00aa139a354c4790da61aa2852c5851be92fae8b4875f24551aa63558beb0d5142760ec8a1aa0f307141b981be854b447c1e0859100263c7c40b85750da60a9283bc36100f1419e5b181d91441418e7ce87c086df0dbc1e09008a02339fc9945009902e004a697c3c91a4b0ef44f94c398b4e37a2599c4751a5d13d629c8ca485730ae427a84f9166512de6528183181d12ce30c8613096612dc29b858485870b0c166861e8a57189429592d8857313f427a42b59a4a0ad415c8c388a4f149c641489f8102227a7ddc0e322d510b61fc843b085931de78888b6984b3eec6414c19984a31dc0cc8c1880231fcc008870a823b03c408e4c3d8b2630f22cfc0f72021164e2c98a470b5228d22c9c5930b3e28f23a5c0cd0e95227e06d889e984f034c6134913827a244a482c6291209120e3138482823b04bc08e45f78c4a4b92112c397201107ce11281f28663090c198400f8bee003a830c6272179414609992f2906f034c41b47dd87861f7227acb5109ea2cfa61ec96912ea16444b54197987a066c0cb8c1a8527021c1495047838a46fc07b80329b3f3c048c94d17875e113a667c149203e0ebc9b64c63994a345c6cf4493981a328c6318ccf09261fca822cd5319720d1c69b4f45835634662978f451aa508ce68c82328b4f169c8218a170b22282a821c58f0b3628f22d3ca47141a169c51a41a18102068281fd0552491265e4cf92a1132d3ca6042808d075a05d268bc3251a2d035e06b8f2885270a4c721405788ea015a818cded20f235c26eccab505de2b4264ecc9d1b8e36449b98cc895cf10cc1fd854687d337546cf83e91ae12a865738aa1156935466f48c0b090e37625c5cd511a660fb46c04b6d96da40c45c58b90a073411c8a09193089e11d495e4ea19d323a84466502f967e2cdc2d18b34a04b04d408150179b5a0fbc6c74ebda1d206fa6dad0f5037d2b8e17f82fd00f12ab65568a4715c628ca556caad15c63af2672cdb502f633c2646cc8d19ca05ec6384ce5830a3236646817719c9404e6788177193d2ebe605817919e107fe06680d3175d003e0ff800ea00f427433250058c4618a44c54d059a0a262a658ccb1031a064c6684ff9981a05e467a4de1866e37da21ac4350981)) (q (ReplayFast.packedGroup 6 0x2e6401fcb85165230ac0b940198006015c00c803f067e15bc83f8361048318fc0c2c6870d6900fe0c280190ade15c400180570afe14dc29c907f215a0ce43fd824103060c0401f91588673039419c403fa05e1acc7cf8c57007d061600c856f0006015c05283e9030a3d4486e80f522c60c0405f865b067e41fc7908fb3252506161f48057000602940c243e980060cfc1f480190ade000c02b907f094641bc1fe86ba894700642b7805720fe42b41f4915900060d84817814f0ade15c498183af052a00fc29a80431d8a106a1f4c0190ade000c02b857f20fe1a1c1f48ff10d6e0ff618086151dad0fa600c856f00ae000c2bf907f215a40bc29b9159029e15c401f83618602090676b80bf1ab100fe1c08627075a2b8c14a8b1d154e3ed492691f904aa19345b68ef50b7e207c01f9267171100662b7800300ae2d0c120801901ca0ce46728f9f067f1a1c78043398afe029c8c980271b6909065a190fb029e02941208f510a0a12bc6a88b35166e2cfc8698b3084832d0c0c2d04b09de0f32052d30701ca433482a408b82924db200ccbaf0a72060a001c0570d8e000c00c8e31169a16141838f752272388200cc0570d8e000c02a83e922b22d0c00c8e69030a0e7c6bd808b1ff2029401380831b69022e175808b0a5613c427241858c92191c5ca408b8a7211d42b78ee5094a42b476b87bb06020a6c19f92451af501562c38ff91f3e304200cc0e901ca3fe427285868007015c00c8003168638c45a683fd060e423c184400380ae000c00cc6c7079a4c1c1b081848007015c2b780550d8e12cc1fe84b709ca000c924850521ba3d9c180830926c239b4946824119be0cea001c0570ade015436384b307fa12dc27284750ae2412c25180030b96491493d833925ee0c1a001c05700060dd4265808a8007053c00c83b505fa003c00144e588ea2ccc76b8300896f15bc02a85710d8e4c1c77284b71a864374347833a896f3b9498386c7209634f485680790f760ce49228f4315bd0ff63638ec922d641541fe44b381d203941e683fd096622fa1fec587205e492428288ca80ab1b1c87d8b4300aa0f349838ee501ca06143dd833b21b90f3625b8361a09637d2047cbcd02f205dc5de40898fb206fa042c88d1b49015e0478085169a156c02b8a47145228745218aad146a19249358e490d7a291440d8819102e1d143d28edd022a07040df83b901123d5c0a58697003640c2044c0ad13f618f450e8a290a32290c0c586950d22066c3598ca901120d847e884cb017e09344d282f1057d0d866ce8be507e6081c66d40899a2e113c4de93030d0642f44f44057811e0214343805701123db478c868b00ae18f45a68e3106c244e439d901f086e333c0e0900b247e0ee45a7436186c2342467b4361a2b22d0c79d8475094a13d402240899c62160c04486b50d7205243098615199e15cc2728bae80af2d347188585079a37d47ba8b430e7605240878437004e015a044c58315722efc80980a7011213d2047c14f06c2291c0478a2886c30d8434383fc86c30d840428c851c62409c8ac8b430d0e14bc7b684750a8e309427acb4309ea45622a3c08d1a7a43bc3458adf01fe329a297cc850b0640fa27ac2f115424af455344ef9ea21acc275cbc116210d86042905b0d8e021485280851c62321436383f10b0a2d0c6a193531ade0e0466f837306c10fc62c4903e810b0fc43438f01010a291c5148a43146a29bc4fd40858d0e02141fec68f1ead02161f886871e0202145a1902f07fa1cec29c86b50c2618fc55084eb119e43a47dd81be87fb02141f88b4322b21a1c780856f07fa13bc35a8ae71bc513be2b78b4322b206fc87a868b005a041479d84ef22d6441c037804504420bc49628aa687fb2d0c6cf80bf1bd601121f8c6c707fa291c5568a4514863b2c7ab8ec91ae2205c34b83f10da63d9421acf4b147d0ff6363808507d20ff46bd839f1cd10ff604283e9079a1b1c1fe8f751ff21cec34591590d8e3d945b68435076e2a8419b8f88886b3d945b68b4305423e24178908f154d0ff604283cd07d22d0c23a91590d8e14e41fe8c7f05e22a9c05f865b1c56393c3718aa087fb14e48ac86c70ade3cec883868f1ea50fa63638cf71bea05dc27a43cd8d8e3b242c38d3316863dd405f8ebc80ab013c02a4085810a05065238a29029e023e5218649253228d2045ce6d20f10216343808f1e02021435c8ff120960502042c687011e3c0404291af01160eac86e868b1cda1a3c83c8fbb1f8e45647ab408b9e0215bc29a8141209603d435a81750d16184c30a808b2636184484a8b43086905068d784b715423092042c3810d0e023c87790dd010a1e5484384b71686050495e825d258a0ff411c822082833cfc6124085a1de43743ca8535210e3c042b780850a8e029c639868b077210cc0a08b4e811f1a1c0479277079a35245508db8879b023c34383cd0769023e343808f07d214bc6a190dd238a34cc72387cd1bed34ce7648d331bd64562297c2610ade15c48258587030a19045a19189055637dc69e80a304860d94856836287d3023c34383cd86e605a434790f507d22d0c2978e6519d22a9a047c687011e0f346a180f502ea02148a58db69a87450c6db43cd811e1a1c825818516862c742c38d111a920d868478f3e830b36e40c28ca4811f1a1c2b783b306c2) (ReplayFast.packedGroup 6 0x162c2ad8301247a0d8c08a81bd2326011429c83758d0e3fe2047c03f00aa000c2d7856f0ae2162c04783b903764c9c40d8819102e1cf43a784790eae02e434390ef07be196c95e825d08ca447457283e9160a0b8c1058ff481732c7c5898eff1641023e02a863f007e192400185af0ade15c4000858b0ab64ab434383750d6a43bc29c808f037a045405c8b6b163e3a04563408fa55a0dd48c98c87011d00fe01f8b7686c719241b08b3509062c7a1b0c6bd1032205c3d287571dba155c5908675214102e635e88190f4a3b745908ac90bc62b9202ac00309ca1b1c001856f0002162c2ad893f1af601541eb8b79172e2e1c3248f3910321e9476e811501720ee41ee8acf161a0bc463680fd15de0d246b08803156502e636385af06c206f46a583b7150e0c0405c8acf06c633a21ebc58b07ae0ee41ee81411d9e205c73f86d325b22e121ebc58b06c2376c13381411db602921b0cd612449015600086c71af6000c2c5893f0b5e15bc2b883b50766015470b836116f22e1c6c28b2a86c30d841ba83b90d82205c73f86d3096d0dd605f84f486c324340a086251db6251c7cc40559af60ecc2c380551eea35bc1998d9a848319f48b741418c923fda064cd771db62b92000c001028102360a79298800300046428b4d1c62000c0a7858b0ab609045bd8b9916ce2e245b08fdf0f6e1ef475b879f0e923bd44078d27165a03245cd8361156a023418482f717720eac7118af086c335845788225161d03267b886251f1e0322120c0030b5e00046428b4d1c6206cc1b0824106ea02341848c931cca0f5c6404375a6061b1c9248d43260e4d4a120c361000616bc0008c851c6206cc120808d15e6324a120cc851c62090436383f11ba6423c6434361800616bc0008c85169a38c40d985850b0618f423a83fd25ee0c1c282808d06ea13ac1c0836086eb0dd4275436186c22dda275cbb912a20f5e91e83d686eb11d431e814f0d660dd4345861f1256134c7e38b8507ae42321fec14f0b160ff42758513870e0e6c54944eb867219242758b2125322c7a275c3a51e3e19d4188857716090ff62d7858308ea16145a68e31257a0c1c1fe43a5878244447674183966e2aa45648e7d250e489a052cac91fda2aa2000c0030b5e0e940008b77173202941c38397073613aa052c4b9029e162c0528b290a0a0cfc5c291d70f061cdc558851d127224f459d93131ff64a640e981d51e56182417991d8814b36145c24001874a000c2d7800116f62e2428e80a5070e0e5c1cd8b2d01932bc46b08ab4814b2e240d881b3029e162c0648b2d0a0a2ad431482f70a261824307824f0afa2b443dc8e650d621e1c39e87b1014a08ec8dd81830cc612462f28ab5167e2d5413f849103d617241ff85d91721144e0a7858b09251416343879489eb196c5718fe281932e240a780c9156a094417b8493867e2e242bb9239167d0ff6343868f1a3103264a7856f0ae2053c06482eb014a2b8c568924d0c9a09548fc8e3f0eb617fc23487b10cca2cfc172c4f1030715fc67d40c9a59e2b4492681831e8e0bc43598d5280030e940a780030b1600041c380c9163e2dac1cb8ae10a0a4342064c14f0c920e1c0648381219a0e5c1cd8a971ac2075e94c8ae48193192494c8b2080030e9400185af0ade15c48c681b10366162c0c583fd16d6247c1728b1f06c2029427a86b115c608ec67c91bb01922a8c48e84b9029e14140eb8cfb21ba2b848738b3509262f1c6028bb3230e1a5434881d31a1613ec00045058afe2cd42348aff0af2144c8d844f583660c042828ac686c3399456382f107920d849188d5285cb247c324814f078238947678ac71036205c32d873d0eae0b9445a8ae315450ff6001858b036606c42b8856f0b5e0e941fe8649029e1af440d873d0f6213d494c80a505d615bc2b881b312522c842958ae31552218c2f2852f03ae2b942a3d187160914be2bf8537166e3e1c04b8b05170209fc1e38bf88a5706cc1808ac90a0b35841d683c921ba254227ac649029e4a640d98b211cca2b2417883c906c2354c69c857f26e10ff6324814f0d7a389440d88170e7a11e43ab80570cb60b9470d83e992522b8c1e088b515510b960a782e5049a0f041b643a58006053c1f48b7717322e5c5c287eb1d6e0ff41c983a5074e13ae5948aed1ac22ac21fec81d101e2e5c5cc80030b161af42fd86aa87d3000c0a7858b07d20ff45bd8b2d17362e24312851d0aee3adc4078f8f15e2358455a83a725b10ff600183fd09cb491493b8d6124f50ff6001858b029e0f341fe44b79e962e02259c41711b50fa61f48b7b17362e241c9851d0aee128e75b880f25b10ff632483fc87d319241f483fd96d63b4c5bc43e98c924a641e68393170d0f3632492990d7a330c5c3436185e20f246a7418395a249341788d4e80af47cc55e4019921e384c742400380ae000c5148aad146a00642ad8a4705d6290c3248f39103620643a287a51dba04540e081bf1c420ee405689a505ae183c7c840198282000e02b80191c622d340018309060e388412e913906c2423c5a18183202612ac16682cf03850d862c18bbf1f3e3232001ce6d003238c402b8b4d06120c1c12e8003190a0d848378583211e2d0c27584ab059a0b3c0e24361800600647188057169a0c2431f8307260e1a1c35a8583211e2d0c1e6433996ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c5855b14861924022807f1312022c86891028117290c52386490d7a206c3d889890c520bdc3328ead0896205c3ab89e904a20f0491b890906da03f45a2836080ff00045238a29001e290c32480450006162c35e88170eae20643a7856f0ae221cc981906f22c627a41c089bd07821fe455789a5049a2b8c2d792c504163fd44ea40458afe28d45fe89fa801f000482d80010006003c2c58045148501567068a34808b26245228a47124a3b2a007c00100062914523858b14863b2c40b86d3001e358483889bc801f162c5238a29148a290c76588170da619244f4807f137a28d45fe89fb1c2e1ffa000c00100aa022c7188b4d01462ad40078b9906120bdc55c8149086e4db4343868b14e5003e000800f01160614282805501462ad45a68e3117320c2417b80450156390c25484a5030600a479d900b19564d6a0c2c0550146022c007800100062ad4596825107362d9c5a68e310b162e6418482f70b5e160c5c48bed0c7a3f7c28987b9008a1cf48e840a380aa022c5b3800f0002000c29581850146458c57880ff17da31c20c2cb4d1c6206142d740a3811601540018b2d070e2d9c2c585af0b062e245f6908f1fbe2b443de8ef523f1022e02a800f0002000c2c5857101162ad4051818921a20cfc55a8b9905ee2d5497f8bbf17c604349c6830083132dec5c4851d156a2e6417b839b165a09445f6849281472dec2bf8b89167e147477e87b90f7a1cf477a922715a237f45968bed23e9022e02a800f16f60004001858b01464c0c5c48bed011614747cd875c81472dec2c585390afe2e2459f851d1dfa1ef477a808b1ac21e541d68af1161e1a541cb835718d1022e5c48d271659003e02a8b7b0002000c2ad8b9b001e2d9c33d85190b0a028c55a83a70c5a202c3cf853101f2323404583b48147156c2c28b670a322e6c33d869b01462cb46b08af1203e03fc5878b9f1a0614c2051c393161e0eec91040a186221fda007c00f0ae201545cd8b7b0002000c2c58b9901422ad41d385af1712028c1ba82330a3a2ad4312894f012a062423a84b317223d2c40688050e7a1ecc5db828484670bac7328dd88313025455a869b167e47247b984691cca19ac4588ad081472e6c5c4851d0145028602a8b99001e2e6c0008003014235843638af1248a3dd46bb867d161e03e4405835706164032050c00f00aa2dec000800301422efc39d81891ece16ba0c4c00300aa2dec5cd8b2d0726162c59f8b891ee619f433c8af117221a2c7ea40a18ade15c45cd858b014202545cd8b2d07262e642b7858b167e441411980f917122fb40c48efe84673234635829b1572197c5f68f750d2233ca007c055001e2e6c001858b0b0e2e24119868b1ec908ce5bd8b0f0a3a2ad41d3855b172219e47a5880b115a1e9476e868b0d0e1a3c1a18ab71b41028e5c48b2d17da3e6c99f400f80aa2e6c001800f1ac22bc433e8b0f06162dec2c58b9920e23aa45c4400f80aa2e6c00180a30b0e2cb41c9856f0ae22dec4a7858b0b5e2fb45c48b330a3a142c2bb80791d6e003c4078f4b1721028e02a8b9b0ade15c45bd80030b16161c050cb2d0726253c0518bed171201e428e800f0aee2e4475b880f1e95023e648817719cd015602a808f0002000c0508505169a38c42d781850612399493f8ab918fe000c00080a11c622d342d7818506c618f424083091cca141425c86950d221acc1fe908b067a1294254844f1f42080c61f823307ae0dec47e84dd03723084633927f094234fc3c041858a0a35843ca83ad260613d434883fd2116484474f84a9237a0c1c61d40a18b0a022e71880a10d8e3dd40458ff881433584363901f1ee9023e04780030b5e01545a68e3100020284184836308ea18f428981850d762efc55c8381067248f432d82928a272d34718873b029210dc9b6923e830b023c0008055000602841b1863d169a38c418485af0b16061432d83d70ff601141c0833905ee0fb45498aa902e62a8a1ebc0871c850616289818486c738c42c180ab06e902862d78b4d1c62162c050908f060e14ac1b18c8d15720e041eb833886c714ac2d7858b0142423c0c283811e321a541cb833d24f106165a68e31060e0ce41b182f1030914ae80f868721dd061663f81838d2a1acc0c140a18c7e160c0c2408f800616bc02a8b4d1c6200042c2808f0d8e11d47ba8ff90e76052421b936d014227d2282d01f0d0e402a27acd61203e1e541d6869107fa422c90880a71d0e00ac74791e923790ff65df86b30ff5060e63e817719a5023e36385891ff23dd405381490e3101560008055011e0e04001858b219a060c1cd84eb152d060e4428649070e2c7c59092970171023e02a833f011e015400180010b160ff41dc83dd0282000c2c5855b1d9e206c40c88170e7a1e9423c84eb152e060c93e80fd09ea3b7428e8efd158a2bdc1a4880289eb2cd49138ac689d70eb485144e595922b9458284b785e231b21fec3f11bfa156c54b814103060ff459a8eb9158d0ff628e8f391036206440b87450f4a11e476e8efd022a2b140de83c9015a3bca1f8c3ad2039023e02a833f011d0fa645a8aa31c362aa21ebc2f106c72b045648d85158d023e01f80030b16023c54b836307724c9c40d88170e7a11e43ab88b501710d8e2ad80030b1600fc0478a9706c604540008d4b0002023c54b803f0006) (ReplayFast.packedGroup 6 0x97e0008003017205cc324827b001e053c12f427b8c924b644028dff1e7246c45824173a3a635848ea83a907720f740d5814f0d8e05ca05cc0b916f22b840208b5716d617f457f40c9972e2d8c9358b84817302e492a80410b0a1b1c1db8db6808303240208b7716f22a8c1d392d9014b20146ff91b115fd01060648041172e2dbc5588633074e2e1428e8f9d0ce1010600180c924ee02946fe814f02d601041e681d587ba099c2c58b431cca11d41748ed7047646ea052c0010192192493b85230d8e0c0493f8d6b014a25044a28b0d15660f1c29986291d420d641ad81d5089a3c1a052cf0b0149097e1d38241a5322aa20e9caa3230e2bfa020c6490b0e2a5c0548041166e025c3638c0c8193000c00080c923a635848ea83a907720f740a781ab0d8e050474b88170da605cc5bb90a716f105ce0ac839f159e23445c341599b6633042a78db8819349140ac80b916f22bfc57083c7048102e692281590d8e000c05c83dd019105665cb8b6f170a404458540c9a48a19240ac908f168616bc35e8dd5102e0f1c36980c9161905662c380411ba60f1c58240b9828202e42d18edb172e2c3457784b7159d02e60a084e5170901062d18edb189500fe1ab929c8007000c12f8b2d01722c7c0c58b290c922c8488f929902f62c845968b1f0c923e442368b1708ca17fc3078b1d0d7a206c3d8873d0c7a0a3c95e8a9305ee218c45491b90cca17940f5809509e23a44258841d18dd000e05c800316ce2e641c38b8904be00fc55a865d0c520bdc1288bed16f62d844a68949161e0eec45191ef120e0dac3ae81d503a61d9475b83f50af60d643038ead0cca112c3c0403f97120e1c5f68b7b16c200fc8b18583161e0c441dd894b06c2010201fcb6716f62d841a08af08007000c1c383c106723a641e0881b102e1cf423c875707d1000e00183c1067d000e12f803f017205648b183af070e0f040b98b5d2552000c12e9137170219fc951867680070f041c3800282b30e1c19c815906f500fe12f80b90b060e1c01f836d152e0f0413d890886db458c1e0837b067e05661e086491d3224b440b815903122d721b5c7e70eae1ce445a4041961e2b44178804117290d061c386a1161e0eec1a041898a32028a05cc1890002097c5968b1d163e2c840c58b290c921af440d88170fae1ec423c80b9219a15fc1c0828f06d62a4c1d8886321562c942f389ec86d72cb458f908f162e27b499288ed216e2c92147cb2d0c921af440b847910321e9440d87b10e8a147447a88f91582321c1788ca901fa07542ba860f0bfe11b423982bf245e48d475f80b284f74dac04b8173166d06261c381888087010c35c418984be1a84000818916f62e64587831107760a3c5f68b8923e614743ad87590eba09ec3d88eb7167e43342bf90ab075e2e4455a85bf0db21fdc03385c70c0e3ab2147c25f03122c3c1dd8b7b06222e643508af106ae1cb45688bed171247cc28e87591c523c5413d874f0ec62e4459f8f3307ea43341578f6504160bac99883b1051e1794962838e8313097c579818900060cfc1ba86491d32206c40b873d0fae1ec423c87571c360fa45828b8304ba0ebc1889083213e2e042f393251d563a8480c8b48867f2ddc57f8b6b1d32384c451400382823a5c40b875700060dac0ac92a283132bcc19f839306da0c340c483711709062618690c90e9e192474c892d102e05643ab8b05170606245578c6d1fea097430782eb0416357c9628b4887272ddc5708b6b0c920564496433f95e6050474b88170eae0cfc55e831106d50e3e5bd8b890a3a2d445a1846d0ca23c8c2be437b95c20db65728adf1b090dae82092b706d50d061888683044a38dc3a3433f9e7a1fe456c425f867e097c5cd8b990c4a2cb41c983b9161e0c445f68c0684bf0cfc1dc836d165223ec59586490c4a3a5c40d88170f621b4c4608adb25b21a947d28381071e19ec592909f1f6e080458d825f04c624041a0436d867e0ee45f8836d16ee0dd65c9864f18f62e121b6c393067e0ee46618e9886c713c4333433f86c6162c19f8b2d17360e4c5878bed17121ab4451433f86da2ca4324927b067d0db61b1858b06da2e5c5c983930c9e3b6c5c2436d86c60db42c586490d7a205c369839325b10db658683cf17e10d8e000927b0d8e0d8c5bd8b2d17362c3c1dd8da51baa373c1da83b30a9a15246df8e351ce619e449943638d8e49ec5798dd517e2456432486251d321d5440b866f0eae1b4c708833e86c3423c5a1433f963a13020c4cb0525562aa20c2c8170da6429a0c1cb9b11ce2d4203fd0b7147d015e0de84d50381003e92291d524ed000e8fc805680030004514807f143a146452380030b16156c52186490d7a20643d28557001e262452182f7025e291c324858b0d7a206c3d886290cca3ab4225818b0b5e28d425c8e490e45022e32486bd102e1d5c40c87a504a20f0491b848312120db46548206801f000c2c5855b000228a403f8a1d0a32291c5218649001e1af440c87a50aae022c4f48d61137a27543418d3b1469022e5238a290b16290c32486bd102e287428c83c10116458c4de80a38d0642f2045ca47078228a42c58a430c921af440d87b10e8a2874438886f0b5e28d42c184b9211e39247c889a50c1e17fc17892351cee48bc16b812f089608ac068878080ff00040078a29148e)) (q (ReplayFast.packedGroup 6 0x32401f83ab238a2b445cc82f1000247548458ab506024cf4587839b01ba346a000c005000600fc06483ab238a2b4405c863d21aa43345cc864d05e22dec5b08b671712253c000814f02d205ac95981eb01fe2ad4180839b1a8217e439b873f0f661fc42bb8ead0a9e179465988df0356438c81d40ff83d6471456888e517222c3c33f87c9172900fe0028003019200fc2758ab517320bdc5788b0f06160d5c6fe8ad1049e0f0c326875101bb084c5ca403f800a000c05c80c9007e2ad45cc82f715e20e5c31e80dd16ce44bc07f814108ea4bdc1809260828303fc1cb8b430b5e4ac464786b31949037600280030172032401f8ab517320bdc31e8f01219a15fc1b980dd08ea4bdc56883011a9e0f0c58740dd968616bc6b68dfb1c2a2e3c277403f97122bc41cb83ad219a2d9c8978b0f01fe2e74185803e81930014001800101ba03240aa8ab51bfa2b441278b9b074e18cc5cc8dd925b2203439e87b1050a3f5c04a81eb028105560028b7b000602e406e80c902d605a40a78b8917362ad41d38633129e2e6496c8183101a201411987b10f66019c30386630bca237c55b4141956a2b441768b9b17321b1c180850900ca149c2f283330d3103260028b9b01ba2ad431980b916f6000c5788b890a3a3e3c40287b325ea2d4406481411731032630680c8828311d45cd8ab50c663e3c406873d074e08cc8dc8f5b1fae02545c881eb0c720abc2c28b67096a0ffc7cb40dd800a2e6c00180dd15e223941d491c517222b443158679073e1a9c40687b1173245cc5ca40dd800a2dec5c48b0f0a3a2e6c5cc86251f4e12b205cc00516f6000c0008b991712147406e8141156a2d541cd82f70172055c0aa8b890d3e2cfc2348b55156a0e6c6fe8b99156a0bdc5688301174a22c20aacb99029e055205cc3ab238a4bf405c415781ba000c0028b9900022dec0a08ab505ee0e6c5aa8b3f171211a428e869f02aa053c0ab86b325fe2f8c6fe830082af2e6455a82f724222b441808ba11161055655a82f707362cfc5c484690c4e47343dc87870e7a1ec48ec860909223ab20a0cb890a3a2e6459f83ad0c7e1aec587858302822bc48ea88e5238a053c5c88ad1239a1ee43eb8fcf172905061308b0f17120e5c1ab837d04c22c3c185869f167e253c0a7816902d61f4c8e681eb0f6e1d2478a832b172203e40fc80330826151206ec00500062e245cc8b3f16f6161c06e8ab516aa1b1c17b832c81bb2e6c28e8b990c4e1b1c5d6839f1b6e0ea457880c9895a2c3a05cc30117c1025e6078c0b0d662fd2020c3571011003e20b91b4800b000c0078041000a2ddc5b783ab238a2b340a0831b0d7a206c40b873d0e8a11e41e48b850a3a3bf459d90cd16c63f7c7c8814f02ae055430785ff08e24754558927f07363cbc8cb86d105010016001800f00820eac8e2814101720c0493f80970902433406e8ac715460e6c00290a903d6032206ed1c50636062c06e837d06f2422c126933d07723a6440d88170e7a1d143d8847902fa4a647c892f502ae05542ff84711d42199422581d305ae2a14565839b0bce346c36888a883a703443c9902882fb2b245548b0506a22e0a06ec14f25664a6412081eb15920e6c064c5f9250e32d204bc0b90006010400783ab238a49fc18092fd152e0e6c5f08097205e2b146a283c924ba34e41aa81790366334a05cc003001e01041d591c5028247540a788e501724a645638b73064e2dd205ccac917020c9c5c140a59032205c93788c6808302945708003001e2ddc0e98ae10d3a0eb41308aff061602e45ab914725520e5c02091b081730eb41308aff061618fc32490cd23620f1c1ab8c6d10320bac178874f05562b1c1a6919307ba4b4a052c003014a2dbc0078aed170a147405c8ab10742032431e80dd255e05040b9c47525ed03765588b8516de1af440c874f011a2c2c1e38c6d163249f408a83dd1a9503265c2851d16763e7423487371f22182495781411286476205cc69d16160c2c05c8b630d06180c69d40b9875a2c2c866884d1675029632480a50172032456f8a8d15ca1af41cd82f710364a647c8873d0c1e4822064c6490192037428e8f391036206439e87b10f3e1d240b983a1230e0bdc7568afd0bca38cc7c883ff0c1e48047ad8b0882e72a741128a908173029432480b915be2a3457286bd0a3a206c40b87b108f2218c77e85e515ba3d94574831d15d502e605c8003001e029406490cd070237f4324927f18da13945488abd1e7218a412783c910363a8439e85e51eb63d9458440c98c922a5c8c38af717fa037205cc649029e075c0a78003001e029432480b9019218f40ea86bd102e11e406e851d0afa119423692f71536461c57d40dd8a8e2aa2064c14f014a192454b918725322c1205cc14f0c924a6427240a58c92003c00183ad04c202948a380b9225a4a6205cc64916ba2b9458284e501fe0e5c1e383dd19150296001800f075a192486680a5242213947c8846915ee2b7425b8ac4814b19240a79299238a1392020c8190d0603fc5ce87f6801f01040078b7716f22d5c33d80a50d49003e02080c90002000c02080b902e619242c2825f128225145af8ab316ca39a45c386291c923e7494c8f91167a1cdc3ce87e5029e183c236800f1bfa2b3c17785f9120a19948dc823109e2112c06e809502fa1e04257855f0605) (ReplayFast.packedGroup 6 0x1a0c0c18117f6249a2f0c0f10696046a282c07b008e034c01b84c10a490db632982130bc10aae1b682ab0a09135e26b8a6d095b071c50e42e589060b92052c4ad014917661c48f7e8afb18a417b873d0f6215f226bc2411439104617b897f0822000417b81c714b1104617b81d912fd0cbe2de87c50f861ec423c88f7245d0b963248629070a094427282f71f6222a41fa8665045e112c09d883684b3053c5dd416f8cb605bc07a90de83f316440fc416393ee2cd20b0c9a300ab135c4d689a50822265c02a899d135226844d689a50b22135c1e0932710361ec440b864912163adc15289ab082214747b490bd133626542bf916312ee18a417b84e50cca02541724055935a269426b82a513560f044858eb7097248ac4cf85e30b66062c2ec90cd09ae26b44d2859108da19541c0805502c605841e08eaf102e1d5c4858eb724560a944d58411106220b42ba86750a3e0da412c882f0d921b2c1d786f3132a1bec75788190e9207740ed908111720cbc362835d09ee1b3a2ecc5d9135a26942c884d70782242c75b922b0caa3bdc36a899b1c0a3d6470790d703ba076c21f8bb50dea1eb42b445e389ae26b41e089a512163adc915899f0b2211b432a8ef7054a26ac07d85e313363bac7ac8fab12b602b40a792d08bc70f042bf83df1ba1176626b89ad078226944858eb725e914c62c6851d1d8e157480a853084bf097c27e84f9165d01fe16f8af500fd168e79c85a30a3a39ea2bec8a903d63f0203fc07f0af9174e2a8854f1b15054e3a189f302a62c8a2e4cfc5196116862a38d2513590cfe4f983bb13b9067e657819f067d15f655f83bb158515ee1788e508abf053c7d6437b86f6023a1ecc3d9263a27422abc6252261152635f89d2814b029471d4547879242d22a2c3cf16290f661ec8e988067438c019452f81ea403a0a9c15314cd02a605591c900de02a2295c3c11391149e4ae839912e50cfe65781931a1a32b20cecea323d502a68c980a91e6e0b7a0c8c19d033e06420cec19103260674616429fa3920a7c19f451387822582284c67b22dd141614f91c88187195c06140ff8cae03fa27ac3c31fa513ce0bc8c7689df032c77142a587120a92177c2ef17950ef632683bc89cb0e1448444dd9d363b2a26dc03d271d13060238d2080b7140402d44b78d3e38e2259c6271c1112c62569270895f411c0e1400980122382256c6050c0512ae21f86e08927168472e43bd877a39da248c0e908ba1eea21bca6512e60e244b04435969a0c2220fc1b9213510761e389ce88271b6c397881287fb04f47f943d78cb623aa05dc4db01760f5a13bcbff1a2609dc6a943e99b8e16ec6e743d789be0aca0a0c14115ad06560ca818f031a30721e9cced19dd0f3622883a686e309040b8408f811e3d7c1b843a7894a44321d2c13d18bd0e86014802d25f6029a0bdc06f00e64492051c17b01450e5e0f48e93041100ce675816b00650e4e01c803d193105ee0bd818717a90e3e06d841e86f734f41bacfcb0b950dc60bd8c7486df105c2a2417f994633d40bf8db6857f195c15f42b5856a354c68f82bb18850db607282ab23950dae07385d286c30fcc69c43519fc2397c1ef417da06616dc0be43418092414219fc0e5059a472a19cc3c71e2e392a196c32d02f6061c5e7432d97e605e4671407f878201fa195c5bb123508ce1198cd285730ae472d431da1c6421a181c4510a290bbe1c38a8a855703949c484aa851f01bc4ab4281a18a091431c8fc884f7052c2b9425f967213cc5a5424183b20002119c17917bd037632980dc83f30e1c1b741d78c7a05ca0eacee71499074e6d58de6830713e46ab417d8b7636b2061c3d301864b7a0abc3b71a9105567b289a71825044632084ab055500160148027000a04420a0c17b030e2f2207fc3c924ce39c479740dd84260f0c18583570ea103261e0893a8173430c332809508ca4baa051cbf702f2339a045cffd049101fe1e48aba808b146402240559e3e4cd41d240458d420c34341902c807f1d7c3e7400f8fd248d2002c639001d000e1ab8fdc800300140018001148e28a45218649008a0eac8e289a5155a28d435e803f103626243a289d506a22902022c0010006290c5238649000a28a44de8aad146a015435e88170a3a1a744ea830b0fea28fc43f8045014a287202ad1031311001600089e9000628a4523818b148600141e08aad146a147402a808b1311015651a851d1d32205c23c881b0f621d143249163008a1fac97a85750b06283430785ff08d2423c4d282f1245e48d416b844b03a5001600089e9137a0c345238a430c9228a434e8aad146a1af428e8819102e3c543ab8a3f078210ac8b480a31312269450e80051eca423c2f287ec800b00045238a430c9228a455686bd102e1d5c4de89e9000628d428e881907822abc30787a5248e32a4215892d061a1a7478a8a3f0c6e1d3c40d87b10f0e21c4437818b13f627548b28b1905f60be4895852509f64182001c005000600045228a471452290c3248aad146a3b2c5a38bfd1036205c50e89fb0f621b4c01f898924ee3ab47a5807e807f02348ea40058002291452389e9000a26245568df0800b00044f48003148a28a45238aad146a34441e08f1f100e49ac77f8817143a27ec3698e170869000e0008a45137a19f40008a4700aa28a2000c003000a))) (q (q (ReplayFast.packedGroup 6 0x16340b3402b988600c45f3802709020024083822300de062c09d84f3040e20dc25c84f706063592013c14f0012041c111806f00ee062c0558031188604ec06680270a1e441425c84cd17ce3d548cf8d71006e18b437a86f30b6e1b7c6b78d6b10f20302013c0cd0276053c111807300de01dc6b2811f026e029c0158027097240a437a86df007200f46b78c831a3a356a09bcbe71eaa1412015c0a7005610c208fc4430892356c6b591ab0a6e35ba055c0090a2235948c98be7020e088c0c5811f0b7235c40db80aa823f464c0a78f55027614445f38feb006e359410388710a4a13ec52140c18ed6320c6ad80ef080102ae65c8603018100260f18cdd023e35740838355044601bc03b818b00122f9c7aa80ab188604dc6b2843d0182055c65c413780ee01bc08f8516815704ec05585171ac902ae21e8504801335bc083813b023e357411180770316441c8c985871aca310c055843d097e0022055c11f1aba0134083822300de01dc05591072326160c8778d65187e148c120817b087a04dc64141e39ade078c08f8d5d00de41545f382151ae206cc0fa421581a600dc65c81070446062c2a981f5035e310c261919f0dea1c244628d971ad6412c64141f5820e07ce1aa8d1883c7041c1aa8f4482af06d468c411f9ade047c5f384811aba0134083822300e604ec06981571aca127c6ad843b114a20dc2918cdd20ba2d34982415781a600dc6ae804d031610f441b908919ba3c440ab8781233e16e43358c4282af357425f84bd0cd5047e2408d5d009a041c1aa8223094a12a46b28d5b088600f409d80db02ae047c3678d07097212fc25e8725048a08e48998d711a3e2df415881bb036e411410d41579aba0fe401e8443009a041c111807300de01dc09d80db0fb61b3c3978725243235cc11f8d1f03c6047c25c84bf22660ac40ab411f809a110c01e82230d9e1de4452807300ee047c3c084db2641055e0838223243a085465c8345036a354a083c07300de01dc69b88d70486092c68f8d071ae6078c10b86130bfa35940ab8d5d03e612046b784a91ab63e241fc84090eea1db439a8779020e454c15884b9226612fa0f9cd650496184c1218d0700de01dc03988d71a3e35bc111806f20aa33740f9812f027a04d465c8d6b229a320a0f9c0db0076012c3678f1126ea18520abcd370bfa359406d824b042e184c1218d07007601bc03b807311ae347c025822307f61b6c3948d6f02ae415466e81f3235614f42918d9883e735cc6838d5b1f0a09bc05541579a6e090c12582171ade35cc0ab84a92665055e69b824b042e184c1218d07007601bc03b807311ae347c02585fd1aca036c11183fb0db61ca40c581f50636090429285bb1ad609ec0f983951e0209bc0ab45fd842e01dc2fe46139ae6112c2238d652226356a10bcd370486341c01d806f00ee01cc46b8d1f0096092c6b98be7042e0fec0c3864f1ae206e40d981bb1972337462186530896111c2208d651ab6184c6ae465381a6088c03780770d9e030441b8f111aca120477884b90a1d061e5f38c251eaa061c8c08d488c9f34dc5f380d30486341c01d806f00ee01cc46b8d1f0096092c6b98223031619d46b5864f0896111c2208d651ab635743b58d6e8c9f062c1118d37049635cc037807700e6235c68f804b0486341c01d8be701a619d46b5821707f60ee476f86db0e021c5c7868d6f0c9e33740d5904b19723b44641464f97ce34dc03e899900ca445464180ef11763cc40b243fb825e04f409a865d1971085e5f380d30486341c01d806f00ee01cc46b8d1f03c6012c1258d730446062c6a982171886193c32f8cb9036e06a46b88cdd1eaa19d46b583fb0cee04d432943fb8896111c2208d651ab6357426883fb233919de10b8c4301a6347c02586cf106e149439284810b720f0c10c8d650a222df233ac13d089a16dc292465f8316088c037807700e6235c12582431a0e347c0f1803b17ce354c10b8c4301a635cc097834b0cbe35ac8af870b02421784338c54f19ba19ae0d88d708cbf04bc08a8d5317ce034c1258d7300de01dc03988d71a3e090c111865f184a3c9c291827a8cbf341c01d804b0e76356c2238edf0db61c2c39485e11f0a33748c080648c9f354c5f380d30486341c01d806f00ee01cc46b8d1f03c6012c1258d730446062c3278cb9025e0d2c10a87250e6a1b3c386844d088e45246b58d5b0e76320a327c18b044601bc03b807311ae092c1218d071a3e078c01d8be71aa6085c62181a91eaa193c09e81350cbb35ac329cc830ca345346b7464f8316088c037807700e6235c12582431a0e347c0f1803b1aa6085c62181a919ba06dc6b880d31ae6193c38f86eb03be190c2db85b9090235ac8b58d648c9f012c36f9075089a35740828d6a842f034c68f804b1ae601ec15d91770dea1cc4849821706962df465c81051ad6191e09e91748273320c21c845d08ae11446b58d5b260a357409c83f909861534214877b0dfa0904081462d819a3c4c3a542cb846e0b2a315c13502ee227a30ad1931885184e2668f948c2308c4306ce411a0d181606d80cd1aca006c6214603887a110c6ae91551ab517f68838d6e8bf3092c469409d9b222fbc6c3809d1891174e2e98d888bc716ec6ca40458b7216dc6c64007810203b438d871d1e221c1438886fd176a1fcc0b2889d008a) (ReplayFast.packedGroup 6 0x310c0d781bb19ba31fc6b88d6f00fe144424084a517ce190c08f86ea80ff001c62180e3005632e4004818b1aba154c3f98f1d0e1a1c1c18d8323064a1cd47868d491a0e055c8738209040607a468f8c45005207841a48219243a2df415885d109960312015c02b190619446b58007188606dc00bc0171ae100ae0038c43036e35c407c802b01b6034c6b28be70106444c03f8d6b260a16dc13e84d680ff00240a28604805700ac0038c43035233740bb8135036e35c40da80090316077c68c85b70b72050c6b5801b1ac900ae09a80f9000e310c0db8d71035233740c5871d0e3e1bf43d690810a4600ac6b593050b6e35bc7c58d5d23561204254820717cd00ae0038c43036e35c40048145003602ca003c00700561a3c6fb40078056001c66e807f1cda32e203fc00719ba00ac6b7904b190609040568009031604fc6b881b31aa604e40d38be703c616147188f29005a05a4110807e83c7001c66e802b1ade412c64181150482062c29180150d1e41120d3d05309024a14628413f822a00040038cdd005635bc8258c83048202b40c5858b0b7241e46b28d3d17ce410c8cf84ef0dea09bc37f83b106362272015c00719ba00ac6b881b317d2001c66e8d6f026e359469e8be7005635c40d98d53035a32e4120818b1a3246046418c510a464c1424f8582827312e42d74137808e35aa059cd65010316e400040478b760002015cd6b002f16dc0004007802e001c65c814f015a06fc12080f100560ac404080cd031616bc25c90290de61c4c0b2836707bd001e00380171ade04fc0004017800e053c05690e90379001e0158081029e062c6418c7f026a03bc0038cb9002e1bec43487111ae205940dc8672802f001c65c8c8301de04d40a78c7f019a062c84091ff0a460c6c00b9029008e3c440dc871b1ae2077c31585b71aca35ac09c917c802f320c09a814f18fe47fc18d90810a46001c65c80cd0316005c0ef8047037235c431584c30b6e35946ae8d6b08a245f2023c0090fb2346200bc4b9190604d40a78c7f23fe02b400b83b90b5e070a00bc14f18fe062c0408c8301de1c6c388816708da00ac0b282550e3a3c3432c84b9000e32e45d38ba51aa606e46b8862b098635946ae8d6f079a2f9c32189990c6a3a0c1c54007990603bc09a8039029e31fc0158081019a011c056818b174a04540de83b9026e1c6c38e87211e221c1438886fd0166047406081650cb2001c188801704aa21d43a84137990603bc09a814f18fe00ac04080cd0316077c08f86f50e2a02cc0b28167026e1c1c37e908117d647fa09bc02b04aa19640a780ad022a06f41dc80ef026a00e404080cd008e062c08e80c106223c0c45d8701002e3a2c3a8874107de446200bc4b9041a083c76f8017087210941fb84311ab9047e6418135029e31fc0c586ff0e1242048ff811d0182148c2ae831b06ae35ac69b803b82964d942b9402b829e02b40c58ba7174a22e437a86f30dfe1c24389802b0416047c65c81bd025e03041dc803b190631fc84091ff15a6068201dc241026e34dc45c86f31e1a00ac1f78d49030209d4683811f1972062c37a870901820d0c08e814f015a06f41dc81bf0b1603c40978713010203340238829034205941ab851d0075060619b90e702af09bc150899917cd00ee395803b0fc61b7c1b485610eb235ac3d2873b0aaa10ec6ad4137831622e437a8709023e32e4078812f029e02b40df8f110de61c4c78680cd008e090409b8829066a0ccc6838d49007606040ab869717ce35cc30982310d9d055e0c58d6b227a35742dd90571ac9047e874814f18fe22e464181350dea1bfc8ff831b005600243ec8d37050e1832015c8b90de61c4c37a86ff0102053c0568009031600ac16f8157190631fc09a80ef23fe20a40b3831b023e32e40dc87d91ae234dc2c6859106ae2c0a08fc14f18fe062c64181350dea1bfc8ff86f30e2603bc0b2838321021a0c0b3851b0e122e9c5d29149023e3f0a0abcd1f11721bcc38986f50e5602040c5824102ae34dc09b833306360cd46a48d0703e243a465c80f1070a05920abcd1f048202b401582df11721bd4384814f031604ec4148157197206e4079813f1b6a36020abc349018104fe0dc914d097635c209bc14700120d9208fc6f30e261bd437f814f03162e9c5d28c8318fe04d4077908123fe0a1c0b281670a360e0c98683bb23c1041e0a388f0818304bc815402b84820582013c24114a900260fa802b1906041c0138d6b027e002466e818b035606cc0d78cb91ae235bc621854f0b6e03340d38d971aca1c1469e871b184a077a015c0271ad6002466e822300e6062c0fa81ab036606bc65c8d711ade310c2a785b720ba14f406685231ab611141a04027820e07cc0048cdd035e310c06681b31ae2009c65c81071ade412c641818b00022d3429185b91aca34f45f38c2500f6005483483570b2a3c72013c0091cda3372004c02b004e0024005c4a51add00260048c43019a00ac01380011aca120411185bb1ade35ac2548d5b169a110c29185390016320a004c1070056009c004835500de113c320811f018244cc27082931bed047e24e8d6e8183041c1aa907b05ba3462055c4a5095235941c78d5a8057009c240814f020e0d540c58be700fa00ac7aa813b0c86081c37586e70e121c4468c81b5037632e46b880f12252)) (q (ReplayFast.packedGroup 6 0x445c027805110860d941ab81948253029c00b888907560f82053c0a70042007c0ba804f00a20adc9568824814f029c41291bf255a053c43688910b1604a442b86551d62435a094c0530d62058494d8866814f013c0288129056d005e02e8021003e013c02880611122220400b8825014e0f2c99388170da641c441d8137056e05b48e9882b06120bdc0cb4137802e0f8400b8f4f1102029c4488017104a0f2c99388170da641c441d805d009e014403091d510560c2417b8c28814f005c41288910b5221b200bc8810d46029c0b086c7002d029e053884b10da2204312889100a61ac47598856814f210c44088912362205c369907110761d5c40d87b10c92189402e801f126e0e2446185d910563bbc43b885f049a18ec7ea82011c2e1794053921b119904a60c58f4e802f017403082b105e2005a092c5f710b61882090c5511bbd047e32592d48233163c77640f9a4ae36e2079c3011512001a075c2ed131d037e178816081a30f0c0b0400f85e23d341b687d50c02003a00cc3110031031640d86c081731644059c81b1d9502ae324862905ee09448b3838509ca1f9405c409383a20292043c087012502960238a29000202944f483bf015626f44ea83c50e9a1d5c0a890008157029405590ef131227a44ea8f351dea207c52391b1148502be1808006814b291c5148a35008e169405580af13f618f478090d5014a12b2057ca35000216c405580011452011c2d289d5023202bc4de83ab02523342057ca290a3a011c2d283c5112e1d32052c9bd13aa1a0c28d830b014902ae00080af146a01fc5218a4701660e0435983d513d2048c05540b380fe164c52383cb264e205c23c881b0f621d143248a3510e221bc0628481219a02cc256815102ba056c7a0851b0aea183c2ff8471204626941789235057e48bc15e80d124261e5c52082110d99031603f8593148e28d40628fad02a1031603f83cb13f611a4993881708f215e2057ca3500fe053c5218a470b260f2c993881708f202bc0598e8913f502ce8668fdf095902be0b883ab01570eb44de90f71311020e1d58fac80ff01fc52d80ab01060eb431f8a7514c229f44b58795150219248d88819102e1d2423c80af14be089426b90cd14d22ff453840af950247548e9814f07c6435c0b78a6a8107298453e896b14fe18947de88051bfe020a055ca7d12d6298c1c38a81071a05440578a6080ff29f44b5839b00fe298c1288a611dde3bd440f8083a3622a0203fc07f14c229f417b896b04de0c0400386c7150229741e4839b230e0f8c52f83ab1a7101fe540807f14c229fc53e896b030a46c203fca8104ce29f44b5839b0c520bdc1378a610a66461c1e3835514be3a841d58a790bca0cec16a837d067a18dc2ea8e4101ea049429e8dfb021d012e32483c105ca3ab2023c00112d500ae22f806d0ffa01d416384d30c3d006e0798126802f0c1c003400980963df2003c007001216646b8400b8dd6002c38480c080171bac37f8357117500262d88007803635ac0038c43001233740d880168013001c621800b1aca038c0048be701a600dc03f87131e1a006c6b5802b197204bc024818b01e201f40bc864302ca12042888d5d087e154489e8c270e1616dc76f8d71037613543748be91aa64a9c22b83bb1ae6356c9c282690456320c68381811a3d002e00d81368013006c6b58047000e310c004801b1ad600ac65c85511aba002c2884009800e310c8c9801b1ad600ac65c818b00123374195800b1ac90026004870f0f361c2c00d8d6b005632e40978049000e310c0d88d6f1ae202ac2db80590ad500260038c4301be006c6b5802b197200240c58083018a02f43f9811d1aa641141a580eb1906337468f918315aa2054491844e80ff006c6b5802b1972001c621818b0e0e01fc06f80b301f202f43f9811d01d6320c66e90551cae2b541d18e47089d03e638380831aa600ac65c80c50696347c03f801b1ad6001c621854f0aa235c46ae84df22660b4c16d80f9008f011c6b240f9a0da1442062c01b1ad600ac65c812f000e310c0c580c10ce20482059c7071a32020e00d8d6b005632e40038c43035e06ec66e89131ae101fe38e8be701a601fc120801b1ad600ac65c812f000e310c0c581df1a3216dc0dd8d7080ff2f9c06987070e3a006c6b5802b197204bc0038c430012062c0c381df0b6e35c40d881bb19ba354c5f480c100fa0eec8d080b2803700ac65c812f000e310c0c58001003635942dc8d6f1ae206c40dd8cdd1aa603c403f8707023641140418be71eaa01f45f483bb222a02ce0d1811f0e29020e0038c430002006c6b285b91ae206ec0158cb903623374078818b025e01fc383811b208a052c6a985e11a3e180c06d80490012037c79288d508b235cc6ad803d0c221b6a03fc0071886000400d8d650b7235c40dd80090e5e020c0a480b301be3c9422a845908c235746ad8d7307f201fc5f440b381063c340038c430002006c6b285b91ae206c439d8d6281071c4c37e8f0d005632e40038c430002006c6b285b91ae206c466e80f10ab6062c6418c7f210222ec341831b01062f9c03e8915112614b40b34083800e310c000801b1aca16e46b881bb1aa60fac69b814b00124d94792407f8106037c8c98e4d09024864683401b8002001c6218009003605240a58d371a32320c0158cb9000e) (ReplayFast.packedGroup 6 0x28620f0c59107724c9c40d87450c92078454182bd151e084c54f41e18b224c9c40d87b10e8a242c3d386490c523ab474a81d9023e14044cf8a1f14320b5c15e84f50bba14740ed840d0ab1077e83b8b58836b2a945558bfd153105e60bc8598834f074404140af85ee02ba02ec1c700b9068e4dd89e725ba1fe20cbc26308fa187a087c10f257902c631384fd245e1f9c23c82f10c9a11a42598efd0af2074412982570a3e148497c401d8c4e19247c8859109fa02c400e41958f621e1c313848f0cca02541758fe4803b242c680801d1d6e1e2409e844d0ad207742bc910b20be1eaa0c3d3951eb106165b78b8d0b1a2dfa0c0c98310ba012c4f1417984822ab20bac609155d05be0ec84d6818b19bc1c290c08157427426b4083987a020c4b9897502ea20146ff932912bd020e0558161010625744ba8c3d018a2584061c30d0706030a062c9750156058432b808312ba03140a7816f07c60fc2062c9750156058403f83db018a259c5dd8968818b25d405581610cae30f41ed8ecf10361ec4041895d018a05be4ac839505da45944af40c580fe25d405581610cae0eb4866897112c60bc490a40ab987a03144ac80ab12c2020c4ae8975078210ac77a881f264e25c2062cc3d12e225d4324816f04ba02ac041895d018a144c76788190e9e257c1f082e11fe9031603f89750c9202ac4b0808312ba0bac28980c51d9e1ec440b92150eae258c557908f0c02047c4b2416f815619144b7865b12ca25c44ba807f0b361af440b875710321d3c40d87b10f1e13e4041895d12c20c344af83cf07062abc7fa90830c1e4b942ee84c4815701fc4ba80ab12b218fc1d6895f265605bc43f8e3d12e246c440d878702f2186432d89650b3613e40c08fe518ca128434990f307fe12a44508962830318fc16184150b6637120bcc0ab12b20eb44af808312ba0c2c1ab8975265605bc4b891b110321d3c1a6820b10361ec43248e3d10fe01fc1338e1f02f20bac90a896309361a147c341798c7e3f9481c82e282df25b44b8808312ba1a040558959075a257c4ba863f0c4646c440d87d10d7605bc07e81eb0b9a179c4b7416f815648ec4ac40ab92ea020c4ae895f230e25c2041c97512e2192405589610a26020c0b0825505e2257c8d8881b0e8a0af4109896e810725d40558513010625644b8807f075e18fc410882312be0f848d8881b103a1ec436a8969187a05e44b285b309f21da40b78dc512ce25b470b850c82f325d4324865b211e470c4b182eb242905be31192c325ca047c3b49317089a04f42f882fb1fe502ae041895921de25c41d7863f12ea474c8ea814f12be0f8c8d8816f102e259423c90d712d1020e03f826f12ea020c4b189710c920bdc90a87e51bfe46c44af408392b218f4041857f015625c2041c959010605e44b3807f12c225d44b492a112bd05e64ba83ab219a01fc4b3896902f20ee41ed8f7902c105e64ba855f1775020e4ba818502f20e041c289610302433403f896712d24cac12c8082830306140c08970830b18a44b8417992e219b44ba864905ee05e405581810afe259c4b48c3d0cfe3e74765896d0e6e1f9440b8ead08f217942ba85d70c1e48320c0c2f712ea3d2461e804e82f30bdc4ba86491042208c30b863d0c6e258c4b6848312c20eac1bb83b91d2e3a8440d881f0b8e17c42f7873d0f621b5c13f921507ea034c90740ab92ea3ecc4b080ab0906258a0bac17902ea1f7c4ac41758302258c3188175212e25820c0c6a30fbe3e944ac896d02f2385c4728967086e3f9a0bcc6a312ba149c7e64177a11e05820bac8e51f4a25b20b6c0a720f500ce1788006802f005c0194167802e124205dc0170175022e00b808a82bb005c95a415b802e2b8a0abc0170565054600b840e8293005c361413f802e20fa09cc01711bd04de00b82488253005c46e410f802e2362053c01708ed01e600b8e6680cb005c03c4045808a178c6c7406380c6372c2dd8dc480c716dc6e0406198b6370a028cccd0b76332200bc01700a2014a02fc37b1a8501760ec8052802f062c44a801680a7000403f405183b2005a027c649200d009683185bc8043387435e401f9a460d246be40179102210c02880a700be01740308063004a224443991b10c9220643a78021222e21ec2f98833002e0bac8b281d1070620941ee884a802f21cc03280171112007c31f805100a6013c0318fe50dc6441c32d8b71094103f612e82a7055a0b34155402180a2019400b888900be008419e810f219a21444368bfd10cd019600f80171112017c030836500471a24877401f80a2005c444805d003e008c030882b1c8603f471e82050612019207ec843112220ac02880a70772220417b8629230e3a8441d85e50d12005c444805f0042008c030833d0676043c10282d50c6e14f42ea4025802e2224440805d003e009403080630d760b54837863d1056390c18488510836145c8874051825204dc4258381014e0ee400b888900be0174029804f00a201840318843062204fc41583af222e0d5c44883df0272097440b875706d24004304860f029e06fc2c5888101fa0bac962885710ce357c43d413f908604dc4258f351dea207c09cc843112246c44404137802e222402f805d00c2018c1d683ab1122210c4159117230e2202094c0a70042007c722882502520174031805f00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x12c3f38785091a1a8c1008ebb016228f2049c04b090214342d385af1bd102364c380351479016e50b8a110096189c324805b142a080c40d87b10cc2179433282eb245e05843c38035130218fc9918a0f0baa0ffc04683ad13c20f0402d8a15006a2604025820310361e1c31387b1245e0584324866505d619842f2863f2646283c2ea83ff011a0eb44f08fd5136a17ac17d82f9102e1d5c42a8853155e183c12d906101321bac36f81db1419023631f848b1fc9016e35184810b0e016c240850d009630e202dc58b1416137450b404b8902114a023d071040a201201ac035102e080a01ac919006a020c00080471462048c0ef816113a21d141e482651459011e0498035008e4c4440d88170e7a1ec43ab81cd00b60234443804b13e1023601a80470c520bdc2cb804f09fa4c4440d873d0f62205c3ab808d09f2082440c87a509e2020c13780ff012a02bc78080bf1cd638bc0c040ff806a011c31482f70b2e013c27e931110361cf43d888170eae023440c87a50f3e09bc32490cd01fe06041e0838504a20314865838b0a61025631e84750c520e043598cfb012a0a14593824d1f5e058207fc845006a011c31482f70b2e013c27e931110361cf43d888170eae023427c820908ea147423c88190f4a1404103844b09e209bc86681811c5a3b1c3f0857703b6108c078847318de05940b08715001203fa046c9df109e012a02dc1cd006a011c988881708f220643d2881b0e8a1cf431482f70b2e013c27e84f9040e09bc324808d02c202bc1e4824f01fe238c77982c10d8e414c142828307020e540f5805b039226ca02dc22b219a05bc71687e103b61774238805a811b073401a80830c920f74133808d06fd073601a80472622205c3ab881b0f621d1439e862905ee165c02784fd09f2024c0e68161041628ec4fc81d71415082e4f3886b0095082642a804b13c1073601a804709fa13e431482f704de192415883c9049e3bcc0579053050a0a0c1c0839503d626ec0e4c6890675024e1028762806b0f2c01a85cf0ec500d60498035146224941ec4035879600d48c382090422074410540358126081c4ed83cb0c924d2440b86d310361f5c39e862905ee16b4027844b073a41c47a583f511e607240e6823706be1d4c3cc80351dbd08461ce8508841f18e40b9420b879619249a4881b0e7a081c31482f70b5a013c225839d22de0fd4479866d0cde07240e6823704162104737420ba69220643a788e906a63c1a104c18b034e0802103c62905ee23343f282059bfe080e8d889d1252a274a100c0a5148907d606d84bd224d078e51981e3145d048e09181de83e7255400b41f183c6474c0f883dd034e28a20f8c1e311ca28ac0b083271459078e4f281e11462229c4e841e193ca28a40ef89d10e8a048c0b083bd042628b20b1c9b913a206d440d81e11462048c2a281610f6219241789165242a0e040b190cd1432182c51341e1836a433c40b41df903606d68d889d08247274409181df0fae28b43c8820b0f6242c40b1878f034e19248478a0909f2166c97286670d7a18042ff862305d6205c2638a2b0eae02b416f83b907ba27947778aaf07024a944dc412393a228b40d385e50bce28ac09191b102c6205c40f8f650eae1b5c50c81b5130a423c5048769144d077e4c28aad034e27447658817103e1d5c36b81b58f621cf4432804b230e27944dc814187564712091c7b10c9213f474a89d1078e0074513411789fa189c32487c10fca20142de86650cc23e34226813d01b203ee11a8ff281bb1f946ff878b1f7102a600189dc80df179c528406980aa010412080692422433452a8a3d140a1a7c3138469214603ec4ee89930fba2942034c24114aa37f403483ab048203ec06f824f138e277406e8a5080d309041d689928083015408b8dfd00820eb40378241031603ec1c080df015218a432483c9015e01a441a89af236214cc750881b06b20d6c39e87450f622c9c779922f014a01ec22584c080d3093c3248381230e274c05285911cfa206c39e857d00d2275a054c64912f245944bd404180de0eb4120898f138627641e38357008226a41ee938d04d602a43598d7f0d2a3dec2a140a99e02360c05483311f0609da08bc05500de090490881171352270c4ec86bf10321d3c2f98b92822f4844120811702c10076234801c822f0f2402a806f04820d9c02a90cd014a048c08b88190e9e206c3d89337136617cc4ff412393a621044e5883d0b2202c208bc0130a9101be1d591d506f2402c09191c5219a422c1be830107721abc97e90df0d0a1a2430e826d0a7a042419d800102ae40dc2ea892b1d2e108c03b806f1036145c3d88117036a050427e9215065a037a0a0c14113fa22ac4ff414185e205020dac16102820cb427e8410822f24ac74b881b0fae0c040da8b6f1726045c11989a8822f254c5838e0b15f1015683381df02de18fc1d680ab06ce1aec2c1805d144a26dc42e8859139e192420e8e4b06ae0c2c40c83390e9e3fd450c931724d20f147c88117140e11c423992f9211e083c02a41df82de0eb405591d323aa239426b83b9029e4acc0f581df218e188c2c8873324d24afc33687cb0b9a179c5ad41df83be2da20b7c1e303c205bc86c41e1815607840f1d0c709ad078626b81e1029e078a0f0c3ab06f20df412682670af607840f1d07703b2) (ReplayFast.packedGroup 6 0x26204fc02d1b6e14e40188f631b6614f46d3844517ee034c291801b00123304097804901d2027c2a88da9099a114487e843102ba143c6dd83f71afa120411b8760813f2fdc01b8ce700fa0024660818d01e2028c08e87070e2605941b381e2806f00b46db853900623d8c29e8da71b662fdc291801b001233042978c4d2596027c0738083036636941f68d4901d243f401b8e531b51027e0048cc1099a027c06b40e783b200c206bc4b9099a467c37c8da88063006c00480310146012a018c52f005f4b2c029402d9b6e33fc2c2401b9b72006c2dc85b71b5e36dc6d9845d10f1007e0048cc10d2e393c00f401b801233046dc819900a5002600d800900024582004c01b001200b404780d701f2014a016c04b003700246dc8db70b6e36cc2dc8daf08ba05142b98539192204d429b83930196006c736812719ce00bc345868f210210cc6dd8d7d0e020b2c6d4401b801236e4291801b0b7216dc6d7917f1b65006e2918031001236e407d8db3028a039c0808e31169a15cc760845908ba11846d48da71b5e36ec026803d1cda049c00d8ce7005a18bc3168235045631346a4821f1a4504060048db90316064c7538ce681cf39b407340fb827a156c2918031001236e487492531b6e39cc6d4843f0a9a3e2c3d487af0ef21dfc217842907ee02946d780db0a06141c0fa84810bda106422d8dba81af06a48b0909106e9032e06980d717ed006e0a2813500363242018c0cb0002032c0048db90b7216dc6d78db308ba05142b985230061032e87480091b72032c2dc859d1b5e017c04140cb801236e403f81930256339a018d0e9192212e40048db90b7216dc6d78db71b6611741d3803117ee31340d48ca11bae339a05cc0d901a603346a48bf7189a464c8998499094e0b12052c45709d902168838c9a806300246dc84b9098649946d4400981f6045c05281011b663d8c6db80cb010a3a7420f8ce71b4a4dec08d8143027a00c462683ed1a92091c05c80e9026e07bc6d38dbb007a04140d286f50012191c69182311c82343a082c2b1057640f46914085810a041407d8082820b07440524101820206dc7e24101a31a339c0a280fb189a063c0828da921d2324409a80ef024a107c6d283ed1a92059c6d783210dea1bfc080831b1f0104968c68ce7189a063c07d888d1b4a06e4041411b836e020a052d0e9022e03ec648811b1d3a339c9bd90eb06360292057c26f015d046e19e80a4822f036c06980cd1b5e2fdc5d18c4c810b06e404240fba1d2023c1ba81ad0b3d039e6bd9139011d038624f8c790a6e035671e85888197111421f85b71b4e36a46dc849f099a143201bcda71e1e01246dd8da70aa204cc22090f901aa35242208037085a22f42ee85e90972348c7f990650196313206ac441006e035407d40d781b603640668daf1a9231348c9844f0c82126414684cb058a44ca045cd7d027600e436d86fd0d9e1c140a28cc101da22746608d7d027637dc44683571b4a046c07092ca80f3467c626406d8116052466a908f21f9019606b9058802f05a40d980168057117c2858064800b00147b2868b06dd00160148005055e3d9422f8639082e43842858065021607a403c847505021a14015865b02f21c0c7ab4005882e00a4157863921c248fc00288ff1eca15fc03680e50d8e0cd46f0406d8bea4d72002c06d0216001472140298c72105c8708f6508ea12d477080e71c86117c9ae80290ae246d4085854081ff08d406c89028173091c22b80e903dd012e5218a470c92012c4f488ef0401029610089bd0cfa012c052925913d2291c93689d48097291c0258989006a290a025ca430402291c05c91d3009502e65238a430402012c5238a430c920ee474b88170da608044729262812701fc0ec808280b7448c0d98de48097011c4de40218042012c10180b90126016c40b84790da63e349398a3a81730084049805b14463ad450d404b8126012c02d864b0c4e295c512867b1d4a3e340b78567149620342f289930f0e0602010c0b900b6012c01085a7148e03fc06ec0dd146503fe233864b0c4e1314092878d0f1617943c286d30fca228424789170d5619941ff8a4b04f243cc4c940dd884e2942010c0b90a46016c02580dd269e290431385ab009e398c40d87b10aae08d4233864b0f1e131c06784c5084a01343c3848d102e1b4c01089171142158c20940dd8172016c43288611452166c0da8dff022d02e604984810a1a016c0258a5704021a742cd81871756037407f80b9147503762cd8883110e148c325862701ba42c43328235004211340e781cb1fe64d3c52741878902161a0c0d2b921e505be313819d1f19048e01a898281ff119c32586270f0e1e3c3d887bf091e3d64138811e8127024c2d386a30402016c233864b0096189c07f8123006a080c0e8881b0f0e1e3c0c3848e82471a8c10084670c96189c44581230f061e243d9878b0fde3d647028661023e03340ed823520ea1bd445c85791479048e351820108ce189c2478123149628f4037869f0b7e119c325862725ca1fa43f387e50eee11e4703878b02323d640e8866d272a09cc2e641238c4e15b41ff8467091e1a8c100864b090217147c385e503a24b943f2878b1eb2381445b86f50ee24a1440940ff80b63b643f28dff040603fc2e0933081ff016c76c87e51bfe080c447862708ce)) (q (ReplayFast.packedGroup 6 0x2144d889c71376012c2c889b90a3a01e47ce88050d463e942c3820f137d023e4e389bb009616444dc851d00f23e7440286571f223ce4234881b13661f5c2bf89c51f4a26fc7b289c10bca3d344d74085938e26ec0258085054a2712042c04b138e26ec2c88085136611d44dc851d00f23e743e0857f136e15742de84f10116108c6378161121e206c3a289af1382270c10983bc811715742c88e2d0b461e8c30392e8810b26ec02589c7137214742c88efd1d6e207477d89ae80f3012c4e189c700f226c404389c5010a26ea043c9c3138e00d4981897880f3270c4e389bb0096021c4e28203006a0f0440b89790eae18fc35d8381003a26cc8478078810f271c4dd89c3009602162c886490c4a13744d980b30f62021433d8679136e05544df40859376271c040c591080901f61018e8d212d01ee99489ae80f3058479e89ae80cb43fc004405f8b62067a02cc2c30601014e5e28c030aa2300201bc301000e00be0b080df01d500b635080a0801f0f0c007401f822a174a00dc091010d00560c680c080230a4c8e5400b852232f2004c0cb0016007c7b180531b521144008802f189a007c0058db30012330400d8c9101da01245d4802d2596017c01b9025002a15846db86fb0e023e5421892ef079a3c4437687731b4e0fdc1ac8bf7233e101c205807b090a22dc04c8e790ece3efa029c02f001636cc0048cc10aa200b401bc01b1922002466092cb00be3b32016c4f1001636cc00d8c910a46494c2948db7093e03542104011805e00240058db3198200dc6d485510972313400d8c91005a4b2c0084037897200bc626800b1b660024660801b192203b422884cd02b2490c05e8db70e161bdc8cf910717ed00b6017801f001636cc00d8c91001233042b0843f0aca00b46d48ecd099a490a017c00b1b66007c01785b71b7100be00f800b005e36a47b1800b1b66002466085511ed6038c26a8ce70016006c64880091982017c0c68db71d9a494c24f915c805f007c005801b1922002466084df005e00dc7b18f6b01c611442878db719ce127c0c692531d9900f62438064806f00bc26f800b1b660024660801b192203b4096855d22aa369c08187010ee63d8c07184510dca143c1fb8481080500be00580371ec5007e005801b0012012c00f8159005e172c8cd808e806f3dac2288036805f0024017401f8096002c6d980091982006c64880ed005a007c3b792cb031600f2016c00b1b66006c224805f1b5d002e0168db9001636bc040802d1b72002c6d78009198206642dc807e805b014c016801f001636bc0048cc100363244076812d007201640c592cb1a8e031c01e800709be040c6d487011132089c11686ee80b3016412085b080b3014c016801f0012330400d8c91002a020c0d9805880a700b400f800b1b5e156c0048cc100363244673808f031a420476680150df63c443888053189a020c0dd805981a23692029c18d01b64dd40d08493205100f600d90910b9500b6158801f003632440048cc1005a016401e805319ce023c0c6801506b235f434b8dbb01fe08ac53b8d4880a70ac4016803d036216c201ec01f0012006c6488c4d259600f467380530366024a029c01f003632440048cc11b4a2fa444686971b7608c4687889b17ee0dd4628403d9e5a4202018c1d1009500b60058daf01b6007c0048cc1003632440768049005a0174977402d887a110c6d48e731b4d007e291802c8017007c673845d1b6e441c5fb80370012330400d8c9101da04b40c6800b0a46040c80186fb09023c44018400b88ba007c01b80cb19ce0024660818d1b6e441c5fb807d0036324413d8e311afa002c04d848122d500de673801b192202140bf403188ba44142868fbb17ee12e403c401f8036017c00f80311b7232440048cc10d723c6469e850d1f7645ac5fb84b9189a07fc718807b0a4641a200fc01f00633dac22e80092596020c0d98da50062148c13d888c806336940048cc10036324400a83471afa059c5f4401f9b6e03846d3804b1a7a2fdc6dc80091982006c64880ed025a00c401b81991b5216342ca801f0a46040c37d8f11233e31342688a0a803f1dac6d38d3d17ee034c22e801b192200246608d35169a09ec6be803d1b76007c8b683f3202a1604267800706363d0c14c839719a900f66be801b192200246608049088e08dc045403781a60024660819908ba006c64880ed025a00e402491851d9a3c74382852304f635f46fb835d00da1b3c2238dba8063034c0048cc10332117400d8c9101da04b401c8553230a3b34385852304f635f46fb82cb00da36ea00dc02d00362d046d9401b805a006c6d3853d1b6d006e2ad801b013e00c401685230012330409783ff088a00dc6a480e5007a014c6be8147014617e409f8da91ec615441fc904f0dba339c2409054814736ec118822b1a1e348c19a8d30813f036c0668daf189a135405c40538062039411782291a1e348c14b81e705923b0c72c403781b200dc01ec55b006200b4291801b00123304097804922a21c2c01e8f631b6e34f4673910701e20634228913d1b5100f60048cc1007a12ac0298da903161c9c9654037845a089c6878e411a4500c6016801b00123304097804917ee034c6db85390a7a36cc6d380311ec600dc67380a301e2063403e809f000e415c6d4913d0e0e1c2c786915105e6) (ReplayFast.packedGroup 6 0xf7c847865b0b0614f406f8f9f05fa0a545d88bd91f26176c1d2869917b63be41ab835d119210e47b740df84ba0b8c72082a902f60e8411040d9817616c41d68023063643c402e804b00661acc06c8d4b0b42448a06cc5b1031616bc025831b04de06ec1ef82b1257a423c08f84d9053e05ec1d0822107ad02ee1d6805d009600cc04980bb1bca1acc64b40bb80460c6c87881c100ba035401983df017e036403a850d0246044a011c05d0045002e31f8c650cb6002a011c0150176008c06f91390222017c08c81c08223475405d802301be44e48b18583075e18fc1ef80fd211e07f42d78110823302ec2d785b10046037c89c83af0c7e06f4271811905120cea08cc3af0121044606a81110382017a088c3df05ba44d412e811081b318fc1ef82dd06a102ee8778689075e18fc8b1857f03ee4754556804b01be14f408490e9017616bc2868119202d02ee08783df00be070405d81bc80bf017c041409d8096279c4f984b7139100e65568038807700ec502409181b20fbc1f58360807b078c01e80c9070627ba01ec04b09f2028c50b89cd140e182c50540338d0e00ca01dc0c313bd00e652a80c313dd00ce02e90ef0f2a03b4021801503c600e42d7803b0b0638c45a6908f060e03240198160807700e42d784b900ba04bc0c590ef002a1e5402191011fe22ab4025863f04de148c2bf85710ade14dc34781db03ba00ec099829b0516056c8a284e302c2027404884ef18ba305c618803d18a90276096809c8267062c0038d1907e632240dd8ce118921bc4840403b897209bc14a82a10546001c87683f309de2fba01cc05d21de00543ca804322023fc4556804b19ee329409a81dd007204c434b814b1bf200ec29185372102377437e844726d2468c695403ba1de00ea098cf57052a318a097c05d010616c42e4412da29e277c4f38849108a02c2095d303018e160a092c29f07bd048e2bf84950a7d047e08f939518b1047e60485bb17a104762318de48027146c02585911216182c0098eb7102e15d43ab860f155e272208dc04b14721ccc52a4119869e097c15c81f90199045e718843481bb037450b410584a20e14350864b09f20bdc74a86290fce1d5c39c92231f620da48dc846708d611bc18c8317243e190a081ca2f01c7038c51941019b9e16dc6ea40c994aa27bc0648a2081ff27cc78189dc81f7062c04940f99dd2001a076c3811fe20bba075cd790d66364a073c3c713990396074806d05aa380c74840e3806a2612010c021019503860918a208197281401a897e8127032c018c0310125037e1d7833c81b73804360409ba456026a059ca950165007e00f8d89197e153465d40d99aea0f9c1f68d2c81ab306406a40d78a1a41cc24b82c481ab06fc04140d387ca05f2068c587010a1612006c3a5008a00345a18d6918c234a40988cca801b30fc00685b5094100a60148982819f03d419e400d8b760032066cbd3009500b66238c15064a30ca015c02d00563b52065c1c70125031e29180688183042429d8156817b325c00040b9878e2762059c3b5001101961d9806481470cfc1e3852a814305842a383c313b9027e16f82b502c1026e312846d0c96163c2fb84f9023e4bd426384c50b7a08d4067844107f90266120801481232f0c1928bdc811f06440e18082805300a44c9402d9eca105c31c8ed5096a117c83e4029811600a42c8804a8053263c04580291322450401680051d662602016c98b0052264433c8405131d00a64c78649010a18f486683810052262c016866f0d021af400a881b102e3ecc3d8875712fa012c1e0904106d20584126808f130211d47d7408fa00a3414972402d8052262c2df898f0c7a022c042804b040620640478fb312fa078428e802c811f00544c2898b0116147425b897a805b00b44bd4029931a3d942f280850052260447689848117023451c4087947200d44c34085810e021451e4087810a2774042808706ce022c4c98a330a3a18cc445888f0d3e012c3ef839d100a42ec3d98a1722361f84002847308e2292c33c88af0b860c540e892f8811715fc0428a56810f02142bf8a570116021c025857f0902078c28e808f101a201439e87b10f6604643f089810c1e17fc30384730722214c42a898103b64cb450982f711523ab474a91b9046213fc826408f952a408496c898e811702144f94087810a264c04289dd000a021452580850afe2a547a588051c523cd44f94085810e012c042808f01222604002808b131502469ab898e811f021c04286331d66023c00280351425023e0258085010e022c2c88a2b073a01ea045c5910cf23e9420288051bfe0752043c085130e2ab4043839d0609021e3248a38810b15fc4c8803514a501ee28e8f9d100a1aac2fd85ff1f21005600a89b500f226c44e389bb0782211c4dc407980f601e44e280850afe021a042c015136a26ec4e389b724e6270c75b881d040501e64e389bb002a01e44da407b802a26cc01089c280f34d5c4e140159376271c41a883900f2012c2c889b90a3a3e743e08085136201ec4db85850b061574045863d0b7a10f40b981d103ba076c0b08657079232d494d8f911216206423984710f4e1d3c76380f102ca4be438a87090dbe0054106835906260d3203dc9bb1372147402589c70b2201e40478161012227142bf89b31dfa11e440b807a8123))) (q (q (ReplayFast.packedGroup 6 0x53c005800d075a05e402e804b02c2006400f8017219a01542ae85190236008c1f181b3035e00cc51e911b065e1edc27884f90f4a00b450b403391a24c446ab8183103213c450587a5005b38bc2734023a476003200fc05d0016028200cca33145e07c40b14017801601740b0804b02f2005c51e8a3913f20bc427e8627009d005e005805d02c2012c0bc800d06ce00740a7851d24d2046c447888b01622812009c0010125003600e8171000200340ec8aac801b00341b8801c801b00740b880010016053c0f181611a5e0034009851d0e66446c01f89dc802728f400c89d2801b27cc46889e680170074005800d003e004c1d79365051e005c82a86890d1e423c28a80bc802f005c00f800b00260ebc147936507ba003412e863f025200b415482c30046010c05e849720fd00b600b801f00260ebc00e83dd0a6a421c006800b048644240118043017a1a348de8935082e0292011c6890015007e005801d02e21a243ca4017812600340058179002e1a246ea83ed000d005e31f8013075a0ebc00e9087001a14d401980010016005c0e28a7b058a1a2423f868f0086125c64b401785fa0ebc3ec800a8027002c31f86890d6d003612e801d0c7e16c42d784e303664af417492cf08f608ec01183ad002d002e12e801d0c7e007c00585b10b5e06cc95e82e908f639840f980228017007400f800b063a003407b810f012600048ca8e6d00ea018c0698044801b024c00e801f00160c7431f86bb038a4a345a1800d0132090404882cf01ae405c06690cd02da255401e400d8126002c00f801d0282033c53d400b812618fc00f86bb01fa1adc00e818b000206bc0d58013059a196c30d82d900161a1c0064013803a0f7484381ab035e000431f801f0d7603f41dc86b725261a1c34280f521be39040a6809904821b8c0ad801305fa0e0c8de845702f9007e158801d0c7e09bc1d783ad02f205c40c580990482007c17e829b052a008c01c81af059a4a4c07a802c80730eb400f82fd00460a5414d83af003a05c41208099031605e4158826f00720b3c0e290f1005b22cc9ca802c8073007431f929301ea028c66340338cb602fc0cb84ae80470074843817104ba16bc0d9822105d1007e00e83ad02e2097431f801f0b5e138c0d992ce803f0eb400e81710482078c000853502f2097431f8b8b1eae0ee40d781ab0d661a1c02d801f06d63d7200fcd670cb604741f9801e803b008c0bc805d009600e41dc801d0b6216bc01980510256078c3608819102e1d3c23c87570076058412e92bd08ca014c4f38a3913a60e0c3248ff520324592029c1e30fc2012a01dc31b00763da40d14051803a16bc02b8038806700742d7803900ae017400e85b10066008c01c805114aa18fc51e8a330772012c0958a0513e6017c7b4846909fa05843dc87bd032a3bd40ba40518b6216bc51981b900960e041d680510d66295402f8161211e4af450284c909b213f4662812103a501461d689f3070216bc5198051140a3c0484780c900be0582028ca33147a147434f83b900963da423487b90f6e1ef477a8aaf0c12277452a85df09fa1224525401d80460c6c00e8795008601740f180330096325c0768ff100a205e41378df30262329467b809303ba157484087010dda44ec04b84a52326441c03b8088803b13ac01c83b900a20174025802302f200cc0f18013070600742ae8db10d6637ba00ec0230066017402880390772004c18683830096077404981e302f209bc00e8a3d144a14740298de519e215048898c9f22ae3c6c8404053944a295451e804b04de1acc2bf894b191e05f4502908109e2189c78d8e26803b0ee40098383009607740c581e302f218fc13780c30d82058440b87571eee2abc304860f003a1acc7c88c8f01fa05f4077800b20922fd200ec3b9002605e40f186c1102e1d5c557860f1e3e150c055851d0ae9004e0f1804b04de279c4f989ef0a3a00744ef809d002627ac4f184170afe150201cc05100ba012c011803307e200e40478053009601cc051806280e7078c025817920d6028c89f8dcb192a36f4359854b1b460e0c194831f13ce12c44f940538146040201cc3f100ba012c011831b006616c42d78053022a06dc01c8ff100e6058469783e909a6132414e8d19047a027a039c5af00964af426480a307d100e62d8818b0b5e012c31f826f0072058412e92bd211e196c96782e909920bfc8e5811f0d6639048f2403982f234bc01c805f0d82030c40c874f1632272202fc2f101fd014e2d785b107e2017401181790c7e06f46a5807280a30174011831b02f218fc878805100a6407402f81c1037a352c2d78073815a138c0b0824d1a5e00e417882d70e821d143ab881b22d239f44f9405381260174011831b21e2014c06a805100e643348c9863f018e0f7c7108fe480e718fc35b81790d12044c0cd80732269014e2d7805300af423c27583de80a716c42d784b9031606ec31f80510d76008c18d90f100ba012c0bc803304de04ac0f183df01fa4af432d810708ca132426c80df1c820bac092805314aa28e44f789211401014e0298a05262a27e2029c4fd0c4e014c02784ef18462772028c023063643c431f80bb0b6216bc02884d309920d4402b4051817616c40c585af075a008c18d90f100ba012c019863f01b2010c1e98051009203c405183e90376) (ReplayFast.packedGroup 6 0x27c2011c007149d00860038a14803f001c501401d800e294a00dc00714ad00660038a48802f001c1db400b8166001e02e80070016040a008c3c7160100363d8836323ed001e04980070146001c050800d1cca2ab4003804b0016006c0468b53002e11b427c80111326037474a885b0989004685f8010802f039c50b401180162e4c01a898c801b003400383b90096002c1808dfb0146099c34486871ef20dfc1c086b307562e3c2a180550aba0fac075400d80160c040038011001a3ba431e81730145003600583010022001c00b85b1017e062c6fd83b9009600642748e6b001a028c94f938d0d6a3e0409385830a46006c08684fd1939006e05c8a548033004400b85b10032002c6fd830101461ac472a8cf88033002c0384017801637ec18083b9012602fc5eb4011955a002c02585af1a2a37b464b80cd1e020092003c00b0116012c0058007001a3da43dc8eb70f62242c52a899309fa42bc74a400d80160062003c51d00961634006800b090218f4003890b1d6e1e9c01080170ab6158c2b0855d01c20074866801b1a9e0c04891913f262e1f8415891bb1a2a03a426a84650446196c00880b48037002c003804b002e157428e890b09021634360801d004600a401a85610ac6156c40b87570f4e0084006802f05ea0bb417986cf1e22024c0e8801b227e4c5c0db80b7189d005e003804b0b1a1b0440b87570a3a242c3d3800d00163b7408a80170052038401a90cd0702007c00d802e803f00d408a86c1102e1d5c40d87450016036c1aa801b02c20c0432b8f2f186e276200dc0930c7a002c6a5814f1ffe1ed40b98a12802f012c2c686c110361d144858eb7001a002c5dd87e1029e024c3078d4b037a05840178fe8800f18f4240800700961634006800b14aa264c17b80170036007c18080251b9616bc2d881d10972196c0b980bf13e6372415583850d660b9a012c00b022d007e6a78d4d0d661a54048401b80361a1c6a6401ba19a002c042863d00960c0400d80610b5e196c87291dc8037002c18090cd010a295431e91bb1a2a039403680e900ee11d432d8173149600447848a511aaa006c1d88e730bce087433480c11b99005e005899314aa0bdc31e804b001a156c2ae8a25010a43346a78301227e448c2d784d309aa13348dd81730036150c10e83b102120542003c04b0016001c2ae80171e020384512401780160064006804b00163da475b890b14aa264c27e82f701f2371a003c00d001600dc025858d1baa16bc2d880bf18a6062c00f801713260bdc003802501963ba427e8dc6804b196c25c800b090218f4829801b1ec1005e00f800d001600dc025858d1baa16bc2d880bf18a6062c32d84b91216192401a8eb70b4613bc7b4842317fe005c065401f801a002c01b804b0b1a37542d785b1017e314c0c5865b0972147452a890b1d6e1e9c7b4855520a628042118bff002f32f4735400d8096005c006890b1d6e3da43d3859700161b0440d8745003e00944c7897f005a192431e855d1fbe060c7168ec70fc21aec0ed8d0113020774211860f08ca0e042788c6f02c200bc16b82bd19fa036a012c00d002e1474025890b1d6e3da42cb86c1003e008c018818b102e1d5c3d38021006a280431e86bb070232a401c855d1fbe38b476392730fc200940ee80f10c1e11c42398033087a0d9c1ee8fb31e0a4be40b0807913b207b4106830f03c900e600f800d0096005c4858eb71ed200d4500863d0d760e042cb86c10062205c3ab803900660dcc02040338c1e00d401989ee80730034025801712163adc7b480351402007c31e86bb070200c42cb86c1102e1d5c86d814f00d227bc12880339dde2762016c02912fd008e0058827006a21f2010c04d0092156200fc017009600342cb890b1d6e14742ba84730c1e49a4018818b0d82206c3a28f690f4e002c00f8edd004a1554078802106ce0f740b28161005e1c5c15f86f726e90086006800b004225f401a89ee80430034025801712163adc7b485970d82205c3ab803103164bd428e8575003e1e9c0128555003a108c278860708ca1e8400581890042260463783de80433cd40628530803f012c2ae801d8016038404280198196280200bc00d0016021a006ca3d001a005c1ef804b0b1a002c4c9816105da053c00c83010126062c52a851d06ce01a42ae832f0a0213e400e81b903761a1c6208811196d00766b48d6d0d2a1acc0cd4019801603ca00bc2b1001600344c9804b14aa0bdc00b85af0b6206e40dd84b90cb6062c1ee89f313ba4bc41288f350db207743ad875d1c521cf475b876323723da41fa91a720a62814375863d08ea1cc430f805905a2306c60f8c34802f295400b83dd0125005e005800d13260bdc447888b029e012c2c689f302a64bc40af810504a2285c4ee90351e6a1d6c3ac875d12221cf43d28eb7022a43a48dc8ec71ed2414c8018c14801b1474025858d001615dc3de8ef5001a264c7d889f2801b012c28e801702c2003408d401787ba069a006c3670a3a012c2c685770f721ec43a2873d00160ac4326802f06020b040068055002e222c4c980b1006e3a5406584f1012a433200bc00b0b5e35b40428020801b0ac4025855d001a002c180802f19b2335c4c980af0d661a54669400d809615742c6800b056200bc180804b13260744057808303661a1c6b4400b803a)) (q (ReplayFast.packedGroup 5 0x80c40c874f0126001c017803b07ba00dc0b083270be600644728014800f024c0028011000e006c324820310361ec4006800b007e48d4331894302c1003600380290036004401088ed0045002e00380330036080c40d87b10c9200c40148011262e3e4401085ff211e0032003c011000a00ec003801304ce007c071801706fe053c046804f01962ab401289931c322894042800b003a292a00fc005000e474c00a8d77100a1ecc0238013003e053c01e401f947a00ac51940138022001401d8161006e01ac8e980148023001401d801f0026058401b91d30021004e0098381003e024c0028dfd029e009c8e980151aee011c4028a33147a1ecc015c04f140a2ab484790db08da285a013c005012637f40b5814f271a004c1c0801f0bca00ec0718017011a013c0658aad027200940378a4a804b00d45a3802c803f001400d803104c200a41bf814f20ee00ca009c00500763e8c7bc80368023005402380a8801f011c0268008801b48d40b0400b85ee001c7a5880d0cf2003430490b280033f6c02180270002004c0c2800f0016001c03d400b8002004c0c2800f0022002a009c01303b228e200ed099055e07ec7b282450212042c053802a801f00e40ec801c8013001c004400b800e1aa4804400780160e641cf838100f203ec04191c502c200944728007008a274c51b934d0d7d001e0058399073e01e401288e50702007c1be814f000e28cc525804b223639d47d2400780160e641cf807901f6020c0038381003e0df40a783b9001d00961c0839f001603ec041839d003e0df40a791c502c2261c4c9929b1309007e1cf80fb0106002c1ce8381238a058413089871326195c4c28bfd24d600b2003c381238a474c0038301185d003e3e3804a80170e7c002c03b000a0104012802f000a009400d83c103c6012c2cb86c110361ec40058023003a007c476800f0041007e2f285e71faa0062007c931001e05dc00f402580960124028800507121894012807d25b2222c4478045101a201440783d10f1e1ec43d986d502ee026c50b4051800a18941c4807d008a281449781e28093001452a82a51471009601d800a800b012c4f9802513de189400289e11d66279a002c02513ce00144008048800b014401289e713de014c4f58417000a3edc00a867d0101014e01285910cf21012028c0252716278a021d12100fd005e00b80430011013e23484a300cd01361d48014809342e45894045947a07645c44031806a00c2003c00701a1010e003877c8083001c032403f800e3f6201ec007244900ee00386c68073001c5cb4033800e28ea018c007132100be00389da8053001c5184025800e) (ReplayFast.packedGroup 1 0x174000803b000a024c00383dd02c200dc005800d13ba0024001804c801b002c002803b0126001c1ee800f006d002e01180050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29555 : (runProg 6 (evenMask 217) (s29555,get4 s29555 0) p29555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R (R Z4845 u78 78) u120 120),Z908,Z908⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,(R u53 Z2725 53)⟩,⟨⟨(R u1 Z186 1),(R (R Z4036 u78 78) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,(R (R Z5041 u112 112) u127 127),Z1098,Z1098⟩,⟨Z1924,(R Z7114 u46 46),Z1924,Z1924⟩,(R u57 Z2955 57)⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5477 u91 91) u107 107) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2050,Z7504,Z2050,Z2050⟩,Z3417⟩,⟨⟨Z660,(R Z4757 u78 78),Z660,Z660⟩,⟨Z1500,(R (R Z5817 u109 109) u112 112),Z1500,Z1500⟩,⟨(R (R Z2395 u109 109) u112 112),Z7702,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3973 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z4864 u78 78) u120 120),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1764,Z6910,Z1764,Z1764⟩,Z2753⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1119,(R (R Z5157 u107 107) u109 109),Z1119,Z1119⟩,⟨Z1963,(R Z7168 u46 46),Z1963,Z1963⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z518,(R Z4598 u107 107),Z518,Z518⟩,⟨Z1296,(R (R Z5559 u109 109) u112 112),Z1296,Z1296⟩,⟨(R u57 Z2102 57),Z7586,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3472⟩,⟨⟨Z716,(R (R Z4775 u78 78) u107 107),Z716,Z716⟩,⟨Z1517,Z6453,Z1517,Z1517⟩,⟨Z2412,(R Z7732 u64 64),Z2412,Z2412⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3991 u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4884 u78 78) u112 112) u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z6977,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2789 117)⟩,⟨⟨Z328,Z4230,Z328,Z328⟩,⟨Z1154,(R Z5228 u112 112),Z1154,Z1154⟩,⟨Z1986,(R Z7256 u64 64),Z1986,Z1986⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4665 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5704 u120 120) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R Z2184 u105 105),Z7647,(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3538⟩,⟨⟨(R Z754 u80 80),(R (R Z4794 u78 78) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1557 32),Z6745,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7782,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4013 u78 78) u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R Z4959 u91 91) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z7028,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4330 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,(R (R Z5383 u107 107) u112 112),Z1177,Z1177⟩,⟨Z2022,(R Z7352 u64 64),Z2022,Z2022⟩,Z3355⟩,⟨⟨Z618,(R Z4737 u78 78),Z618,Z618⟩,⟨(R u124 Z1435 124),(R (R Z5767 u109 109) u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2247,Z7675,Z2247,Z2247⟩,Z3613⟩,⟨⟨Z811,(R Z4815 u78 78),Z811,Z811⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6819,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R Z2635 u59 59),(R Z7822 u64 64),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R (R Z4850 u78 78) u107 107),Z916,Z916⟩,⟨Z1735,(R Z6874 u46 46),Z1735,Z1735⟩,(R u53 Z2729 53)⟩,⟨⟨(R u65 Z208 65),(R Z4044 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1103,(R Z5072 u127 127),Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z7127 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z476,(R Z4498 u120 120),Z476,Z476⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5488 u91 91) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2056,Z7514,Z2056,Z2056⟩,Z3425⟩,⟨⟨(R Z677 u46 46),(R (R Z4761 u78 78) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1504 32),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z7713,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3978 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z6920,Z1787,Z1787⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R (R Z5165 u109 109) u112 112),Z1125,Z1125⟩,⟨Z1968,Z7176,Z1968,Z1968⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4624 u109 109) u112 112),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1307,(R (R Z5568 u112 112) u120 120),Z1307,Z1307⟩,⟨Z2151,Z7624,Z2151,Z2151⟩,Z3489⟩,⟨⟨Z742,(R (R Z4780 u78 78) u120 120),Z742,Z742⟩,⟨Z1531,(R Z6567 u64 64),Z1531,Z1531⟩,⟨Z2417,(R Z7753 u64 64),Z2417,Z2417⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3995 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4892 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z6991 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨Z1162,(R (R Z5285 u109 109) u112 112),Z1162,Z1162⟩,⟨Z2005,(R Z7282 u64 64),Z2005,Z2005⟩,Z3317⟩,⟨⟨(R u68 Z587 68),(R (R Z4669 u112 112) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1349,(R (R Z5725 u109 109) u112 112),Z1349,Z1349⟩,⟨Z2190,(R Z7651 u64 64),Z2190,Z2190⟩,Z3566⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4799 u78 78) u91 91),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u32 Z1562 32),Z6767,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2576,(R Z7787 u46 46),Z2576,Z2576⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4018 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4995 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z7049 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4346 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R Z5397 u112 112),Z1181,Z1181⟩,⟨Z2026,Z7367,Z2026,Z2026⟩,Z3373⟩,⟨⟨Z637,(R (R Z4743 u78 78) u109 109),Z637,Z637⟩,⟨Z1469,(R Z5778 u127 127),Z1469,Z1469⟩,⟨(R Z2266 u60 60),Z7679,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1611 32),Z6829,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2670,(R Z7837 u46 46),Z2670,Z2670⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z930,(R (R Z4854 u78 78) u115 115),Z930,Z930⟩,⟨Z1744,(R Z6883 u64 64),Z1744,Z1744⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z219 65),(R (R Z4048 u78 78) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1108,(R (R Z5095 u91 91) u112 112),Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R Z7136 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z491 u78 78),Z4546,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1248 57),Z5521,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z7536,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3441⟩,⟨⟨(R u16 Z708 16),(R Z4766 u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1509,(R (R Z5842 u112 112) u127 127),Z1509,Z1509⟩,⟨Z2404,(R Z7722 u64 64),Z2404,Z2404⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3983 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z4874 u78 78) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1813 u107 107),(R Z6931 u64 64),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u53 Z2761 53)⟩,⟨⟨Z302,Z4190,Z302,Z302⟩,⟨Z1129,(R (R Z5174 u112 112) u120 120),Z1129,Z1129⟩,⟨Z1973,(R Z7187 u64 64),Z1973,Z1973⟩,Z3199⟩,⟨⟨(R u4 Z554 4),(R Z4642 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1325,(R Z5656 u112 112),Z1325,Z1325⟩,⟨(R Z2159 u46 46),Z7637,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3501⟩,⟨⟨Z746,(R Z4785 u78 78),Z746,Z746⟩,⟨(R (R Z1547 u78 78) u96 96),Z6725,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z7760,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z7006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z341 4),(R Z4282 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R (R Z5297 u112 112) u127 127),Z1166,Z1166⟩,⟨Z2010,(R Z7291 u64 64),Z2010,Z2010⟩,Z3325⟩,⟨⟨Z602,(R Z4678 u120 120),Z602,Z602⟩,⟨(R Z1366 u59 59),(R (R Z5737 u112 112) u127 127),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2198,Z7657,Z2198,Z2198⟩,Z3577⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R (R Z4804 u78 78) u91 91) u107 107),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1567,(R Z6775 u46 46),Z1567,Z1567⟩,⟨Z2599,(R Z7791 u46 46),Z2599,Z2599⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4023 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1079,(R (R Z5022 u107 107) u112 112),Z1079,Z1079⟩,⟨(R u53 Z1888 53),(R Z7064 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1191 32),(R (R Z5402 u112 112) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2030,(R Z7392 u46 46),Z2030,Z2030⟩,Z3382⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4747 u78 78) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1473,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1473,Z1473⟩,⟨(R u124 Z2284 124),(R Z7686 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3635⟩,⟨⟨Z885,(R Z4824 u78 78),Z885,Z885⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6839,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2679,(R (R Z7845 u46 46) u64 64),Z2679,Z2679⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z4859 u78 78) u107 107),Z941,Z941⟩,⟨Z1760,Z6901,Z1760,Z1760⟩,(R u117 Z2744 117)⟩,⟨⟨Z249,Z4122,Z249,Z249⟩,⟨Z1115,(R Z5134 u120 120),Z1115,Z1115⟩,⟨Z1954,(R Z7151 u64 64),Z1954,Z1954⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z512,(R (R Z4590 u107 107) u109 109),Z512,Z512⟩,⟨(R u57 Z1254 57),(R Z5538 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),Z7567,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451⟩,⟨⟨(R u16 Z712 16),(R Z4770 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 Z1513 32),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2408,(R Z7728 u46 46),Z2408,Z2408⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z6970 u64 64),Z1818,Z1818⟩,(R u117 Z2785 117)⟩,⟨⟨Z316,Z4214,Z316,Z316⟩,⟨Z1137,(R (R Z5189 u120 120) u127 127),Z1137,Z1137⟩,⟨Z1977,(R Z7237 u64 64),Z1977,Z1977⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u4 Z561 4),(R (R Z4657 u112 112) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1335 u89 89),(R (R Z5683 u109 109) u120 120),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2175,Z7643,Z2175,Z2175⟩,Z3528⟩,⟨⟨Z750,(R (R Z4790 u78 78) u107 107),Z750,Z750⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,⟨(R u16 Z2463 16),(R Z7767 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4009 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4909,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z7023 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4306,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1173,(R (R Z5320 u91 91) u112 112),Z1173,Z1173⟩,⟨Z2014,(R Z7339 u46 46),Z2014,Z2014⟩,Z3341⟩,⟨⟨Z609,(R Z4733 u78 78),Z609,Z609⟩,⟨(R u32 Z1399 32),(R Z5755 u107 107),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2215 u59 59),Z7665,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3593⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1572,Z6798,Z1572,Z1572⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7812 u46 46),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4030 u78 78) u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1090,(R Z5036 u112 112),Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z7087,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2951 57)⟩,⟨⟨Z440,(R Z4395 u112 112),Z440,Z440⟩,⟨(R u32 Z1200 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R Z7397 u64 64),Z2038,Z2038⟩,Z3390⟩,⟨⟨(R u16 Z654 16),(R Z4752 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5800 u107 107) u112 112),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2319 u46 46),Z7692,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3642⟩,⟨⟨Z897,(R (R Z4841 u78 78) u109 109),Z897,Z897⟩,⟨(R u1 Z1663 1),Z6848,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7852 u64 64),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R Z4847 u78 78),Z911,Z911⟩,⟨Z1726,Z6869,Z1726,Z1726⟩,(R u53 Z2726 53)⟩,⟨⟨(R u65 Z202 65),(R Z4041 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1099,Z5063,Z1099,Z1099⟩,⟨Z1928,(R Z7117 u64 64),Z1928,Z1928⟩,(R u57 Z2956 57)⟩,⟨⟨Z462,(R Z4478 u107 107),Z462,Z462⟩,⟨(R Z1231 u120 120),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2052,(R Z7508 u46 46),Z2052,Z2052⟩,Z3420⟩,⟨⟨(R u16 Z663 16),(R Z4758 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u32 Z1501 32),(R (R (R Z5818 u109 109) u112 112) u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7704 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3975 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z4866 u78 78),Z970,Z970⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,(R u53 Z2754 53)⟩,⟨⟨Z270,Z4150,Z270,Z270⟩,⟨Z1120,(R (R Z5158 u107 107) u112 112),Z1120,Z1120⟩,⟨Z1964,(R (R Z7169 u46 46) u64 64),Z1964,Z1964⟩,Z3158⟩,⟨⟨Z520,(R (R Z4606 u107 107) u120 120),Z520,Z520⟩,⟨Z1300,(R (R Z5565 u109 109) u127 127),Z1300,Z1300⟩,⟨Z2136,(R Z7596 u64 64),Z2136,Z2136⟩,Z3475⟩,⟨⟨Z717,(R (R Z4776 u78 78) u109 109),Z717,Z717⟩,⟨Z1518,Z6455,Z1518,Z1518⟩,⟨Z2413,Z7738,Z2413,Z2413⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z6981 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2805 u120 120)⟩,⟨⟨Z329,(R Z4238 u120 120),Z329,Z329⟩,⟨Z1157,(R Z5234 u127 127),Z1157,Z1157⟩,⟨Z1995,Z7262,Z1995,Z1995⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4666 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1344,(R (R Z5717 u107 107) u109 109),Z1344,Z1344⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7648 u46 46),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3539⟩,⟨⟨(R Z755 u80 80),(R (R Z4795 u78 78) u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1558 32),(R Z6747 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7783 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4014 u78 78) u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z4972 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1865,(R (R Z7033 u46 46) u64 64),Z1865,Z1865⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z4334 u91 91) u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,(R (R Z5389 u107 107) u127 127),Z1178,Z1178⟩,⟨Z2023,Z7356,Z2023,Z2023⟩,Z3357⟩,⟨⟨Z619,(R Z4739 u78 78),Z619,Z619⟩,⟨(R u124 Z1436 124),(R (R Z5770 u112 112) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2249,Z7676,Z2249,Z2249⟩,Z3614⟩,⟨⟨(R u1 Z814 1),(R Z4816 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6825 u46 46),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R Z2639 u59 59),(R Z7831 u64 64),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R Z4851 u78 78) u109 109),Z917,Z917⟩,⟨Z1736,(R Z6878 u46 46),Z1736,Z1736⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4045 u78 78) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1104,Z5074,Z1104,Z1104⟩,⟨(R Z1946 u46 46),Z7128,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z482,Z4506,Z482,Z482⟩,⟨(R u57 Z1239 57),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,(R Z7518 u46 46),Z2060,Z2060⟩,Z3427⟩,⟨⟨Z705,(R Z4762 u78 78),Z705,Z705⟩,⟨Z1505,(R (R Z5827 u109 109) u127 127),Z1505,Z1505⟩,⟨Z2401,Z7715,Z2401,Z2401⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3980 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4870 u78 78) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1788,Z6921,Z1788,Z1788⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z280 u78 78),(R Z4170 u115 115),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R (R Z5168 u109 109) u120 120),Z1126,Z1126⟩,⟨Z1970,Z7177,Z1970,Z1970⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4626 u109 109),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1309,(R Z5570 u112 112),Z1309,Z1309⟩,⟨Z2152,(R Z7631 u64 64),Z2152,Z2152⟩,Z3491⟩,⟨⟨Z743,(R Z4782 u78 78),Z743,Z743⟩,⟨Z1533,(R Z6657 u46 46),Z1533,Z1533⟩,⟨Z2418,Z7754,Z2418,Z2418⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4893 u78 78) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z6992,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z335 4),Z4266,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R (R Z5293 u112 112) u115 115),Z1163,Z1163⟩,⟨Z2007,Z7284,Z2007,Z2007⟩,Z3319⟩,⟨⟨(R u68 Z592 68),(R (R Z4670 u112 112) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R (R Z5728 u109 109) u120 120),Z1358,Z1358⟩,⟨Z2191,Z7652,Z2191,Z2191⟩,Z3570⟩,⟨⟨(R u16 Z765 16),(R (R Z4801 u78 78) u91 91),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u32 Z1563 32),Z6769,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2581,Z7788,Z2581,Z2581⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4019 u78 78) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z5005 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1883 53),Z7056,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2916 57)⟩,⟨⟨Z387,(R (R Z4350 u91 91) u115 115),Z387,Z387⟩,⟨Z1182,(R (R Z5398 u112 112) u115 115),Z1182,Z1182⟩,⟨Z2027,(R Z7384 u46 46),Z2027,Z2027⟩,Z3375⟩,⟨⟨Z639,(R (R Z4744 u78 78) u112 112),Z639,Z639⟩,⟨Z1470,(R (R (R Z5789 u107 107) u109 109) u112 112),Z1470,Z1470⟩,⟨(R Z2267 u60 60),(R Z7681 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3620⟩,⟨⟨Z864,(R Z4820 u78 78),Z864,Z864⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6831,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2672,(R (R Z7839 u46 46) u64 64),Z2672,Z2672⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z4855 u78 78) u120 120),Z935,Z935⟩,⟨Z1746,(R Z6897 u46 46),Z1746,Z1746⟩,(R u117 Z2737 117)⟩,⟨⟨Z225,(R Z4062 u91 91),Z225,Z225⟩,⟨Z1110,(R Z5108 u112 112),Z1110,Z1110⟩,⟨(R Z1950 u46 46),(R Z7141 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z492 u78 78),Z4566,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1250 57),(R Z5525 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7538 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R u16 Z709 16),(R (R Z4767 u78 78) u127 127),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1510,(R (R (R Z5843 u112 112) u115 115) u120 120),Z1510,Z1510⟩,⟨Z2405,(R Z7723 u46 46),Z2405,Z2405⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6956,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u53 Z2762 53)⟩,⟨⟨Z303,(R Z4194 u91 91),Z303,Z303⟩,⟨Z1132,(R Z5176 u112 112),Z1132,Z1132⟩,⟨Z1974,Z7228,Z1974,Z1974⟩,Z3200⟩,⟨⟨(R u4 Z555 4),(R Z4650 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1326,(R Z5662 u127 127),Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z7640,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3503⟩,⟨⟨Z747,(R Z4787 u78 78),Z747,Z747⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6727 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z7762 u64 64),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4005 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z4899 u78 78) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R Z7008 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4286 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1167,(R (R Z5303 u115 115) u120 120),Z1167,Z1167⟩,⟨Z2011,Z7332,Z2011,Z2011⟩,Z3331⟩,⟨⟨Z603,Z4686,Z603,Z603⟩,⟨(R Z1367 u59 59),(R (R Z5746 u115 115) u127 127),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2207,(R Z7659 u64 64),Z2207,Z2207⟩,Z3585⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1568,Z6776,Z1568,Z1568⟩,⟨Z2602,(R (R Z7793 u46 46) u64 64),Z2602,Z2602⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4024 u78 78) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1082,(R (R Z5028 u107 107) u127 127),Z1082,Z1082⟩,⟨(R u53 Z1891 53),Z7065,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2032,(R Z7393 u46 46),Z2032,Z2032⟩,Z3384⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4749 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1476,(R (R Z5796 u107 107) u112 112),Z1476,Z1476⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z7687 u64 64),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3637⟩,⟨⟨Z887,(R (R Z4825 u78 78) u127 127),Z887,Z887⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6842,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2690 u60 60),(R Z7847 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z4860 u78 78) u109 109),Z942,Z942⟩,⟨Z1761,Z6905,Z1761,Z1761⟩,(R u117 Z2745 117)⟩,⟨⟨Z250,Z4126,Z250,Z250⟩,⟨Z1116,(R Z5141 u112 112),Z1116,Z1116⟩,⟨Z1955,(R Z7159 u46 46),Z1955,Z1955⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z514,(R (R Z4594 u107 107) u112 112),Z514,Z514⟩,⟨Z1288,(R Z5544 u112 112),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z7568,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨(R u16 Z713 16),(R Z4772 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1514 32),(R (R Z5852 u112 112) u127 127),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2409,(R (R Z7729 u46 46) u64 64),Z2409,Z2409⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z6972,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2786 117)⟩,⟨⟨Z322,(R Z4218 u107 107),Z322,Z322⟩,⟨Z1146,(R Z5208 u91 91),Z1146,Z1146⟩,⟨Z1981,Z7241,Z1981,Z1981⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4658 u112 112) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5689 u112 112) u120 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2177,Z7644,Z2177,Z2177⟩,Z3530⟩,⟨⟨Z751,(R (R Z4791 u78 78) u109 109),Z751,Z751⟩,⟨(R u32 Z1554 32),Z6738,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u16 Z2472 16),(R Z7768 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4010 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4914 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z7024,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4314 u91 91),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1174,(R Z5333 u112 112),Z1174,Z1174⟩,⟨Z2018,Z7340,Z2018,Z2018⟩,Z3351⟩,⟨⟨Z612,(R Z4734 u78 78),Z612,Z612⟩,⟨(R u32 Z1400 32),(R (R Z5756 u107 107) u115 115),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2242,(R Z7666 u64 64),Z2242,Z2242⟩,Z3594⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4811 u78 78) u91 91),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1573,Z6803,Z1573,Z1573⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7814 u46 46) u64 64),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4032 u78 78) u115 115),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,(R (R Z5037 u112 112) u115 115),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R Z7091 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2952 57)⟩,⟨⟨Z450,(R Z4396 u112 112),Z450,Z450⟩,⟨(R u32 Z1202 32),(R (R Z5457 u91 91) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,Z7501,Z2042,Z2042⟩,Z3412⟩,⟨⟨(R u16 Z655 16),(R (R Z4753 u78 78) u91 91),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R Z1497 u125 125),(R (R (R Z5801 u107 107) u112 112) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2320 u46 46),Z7694,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3644⟩,⟨⟨Z899,(R (R Z4842 u78 78) u112 112),Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z6852 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2721 53),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,(R (R Z4848 u78 78) u127 127),Z913,Z913⟩,⟨Z1729,(R Z6870 u46 46),Z1729,Z1729⟩,(R u53 Z2727 53)⟩,⟨⟨(R u65 Z206 65),(R Z4042 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,(R Z5066 u112 112),Z1100,Z1100⟩,⟨Z1931,Z7118,Z1931,Z1931⟩,(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z464,(R Z4486 u112 112),Z464,Z464⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2053,Z7510,Z2053,Z2053⟩,Z3422⟩,⟨⟨(R u16 Z664 16),(R (R Z4759 u78 78) u107 107),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u32 Z1502 32),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7708 u46 46),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3976 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R Z4867 u78 78) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,Z6914,Z1770,Z1770⟩,(R u53 Z2755 53)⟩,⟨⟨(R Z275 u78 78),(R Z4154 u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R (R Z5161 u107 107) u120 120),Z1123,Z1123⟩,⟨Z1965,(R Z7171 u64 64),Z1965,Z1965⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z540 u91 91),(R Z4614 u107 107),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1302,(R Z5566 u112 112),Z1302,Z1302⟩,⟨Z2140,(R Z7604 u64 64),Z2140,Z2140⟩,Z3479⟩,⟨⟨Z719,(R (R Z4777 u78 78) u112 112),Z719,Z719⟩,⟨Z1519,(R Z6489 u64 64),Z1519,Z1519⟩,⟨Z2414,(R Z7740 u64 64),Z2414,Z2414⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3993 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z6986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2806⟩,⟨⟨Z330,Z4246,Z330,Z330⟩,⟨Z1158,(R Z5251 u112 112),Z1158,Z1158⟩,⟨Z1998,(R Z7279 u46 46),Z1998,Z1998⟩,(R Z3237 u59 59)⟩,⟨⟨(R u68 Z581 68),(R Z4667 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,(R (R Z5718 u107 107) u112 112),Z1346,Z1346⟩,⟨(R (R Z2186 u105 105) u122 122),Z7649,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3540⟩,⟨⟨(R Z756 u80 80),(R Z4797 u78 78),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 Z1559 32),Z6758,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2560,Z7784,Z2560,Z2560⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4015 u78 78) u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4977,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z7035 u64 64),Z1871,Z1871⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z372 68),(R (R Z4338 u91 91) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,(R (R Z5390 u109 109) u112 112),Z1179,Z1179⟩,⟨Z2024,(R Z7358 u46 46),Z2024,Z2024⟩,Z3359⟩,⟨⟨Z620,(R Z4740 u78 78),Z620,Z620⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5772 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2253,(R Z7677 u64 64),Z2253,Z2253⟩,Z3615⟩,⟨⟨Z833,(R (R Z4817 u78 78) u107 107),Z833,Z833⟩,⟨(R u32 Z1607 32),Z6826,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2666,(R Z7833 u46 46),Z2666,Z2666⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4852 u78 78) u112 112),Z922,Z922⟩,⟨Z1738,(R (R Z6880 u46 46) u64 64),Z1738,Z1738⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z214 65),(R (R Z4046 u78 78) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1105,(R Z5081 u112 112),Z1105,Z1105⟩,⟨Z1947,(R Z7133 u46 46),Z1947,Z1947⟩,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R Z487 u78 78),(R Z4528 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5492 u91 91) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7520,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3428⟩,⟨⟨(R u16 Z706 16),(R (R Z4763 u78 78) u115 115),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1507,(R (R (R Z5834 u109 109) u120 120) u127 127),Z1507,Z1507⟩,⟨Z2402,Z7718,Z2402,Z2402⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3981 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4871 u78 78) u107 107) u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z6923,Z1789,Z1789⟩,(R u53 Z2759 53)⟩,⟨⟨Z281,(R Z4174 u120 120),Z281,Z281⟩,⟨Z1127,(R (R Z5171 u109 109) u127 127),Z1127,Z1127⟩,⟨Z1971,Z7179,Z1971,Z1971⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z548 4),(R Z4628 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,(R (R Z5571 u112 112) u127 127),Z1310,Z1310⟩,⟨(R Z2157 u46 46),Z7633,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3495⟩,⟨⟨Z744,(R (R Z4783 u78 78) u127 127),Z744,Z744⟩,⟨Z1535,(R (R Z6697 u46 46) u64 64),Z1535,Z1535⟩,⟨Z2420,Z7756,Z2420,Z2420⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R (R (R Z4894 u78 78) u115 115) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z7000 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4270,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1164,(R (R Z5294 u112 112) u120 120),Z1164,Z1164⟩,⟨Z2008,(R Z7286 u64 64),Z2008,Z2008⟩,Z3321⟩,⟨⟨(R Z595 u80 80),(R (R Z4671 u112 112) u127 127),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1363 u59 59),(R (R Z5731 u109 109) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2194,Z7655,Z2194,Z2194⟩,Z3574⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4802 u78 78) u91 91),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1564,Z6770,Z1564,Z1564⟩,⟨Z2582,Z7789,Z2582,Z2582⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4020 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z5014 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z7058,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4354 u91 91) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2028,(R Z7387 u64 64),Z2028,Z2028⟩,Z3376⟩,⟨⟨(R Z646 u78 78),(R Z4745 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1471,(R (R Z5790 u107 107) u109 109),Z1471,Z1471⟩,⟨(R Z2268 u60 60),(R Z7682 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3632⟩,⟨⟨Z875,(R (R Z4821 u78 78) u115 115),Z875,Z875⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6836,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2673,(R Z7841 u64 64),Z2673,Z2673⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R Z4857 u78 78),Z938,Z938⟩,⟨Z1750,Z6898,Z1750,Z1750⟩,(R u117 Z2740 117)⟩,⟨⟨Z228,(R Z4096 u112 112),Z228,Z228⟩,⟨Z1113,Z5113,Z1113,Z1113⟩,⟨Z1951,Z7142,Z1951,Z1951⟩,(R u124 Z3097 124)⟩,⟨⟨Z493,(R Z4574 u120 120),Z493,Z493⟩,⟨(R u57 Z1251 57),(R Z5528 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7562 u46 46),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3445⟩,⟨⟨(R u16 Z710 16),(R Z4768 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1511 32),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2406,Z7724,Z2406,Z2406⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R Z3985 u78 78),Z35,Z35⟩,⟨(R u4 Z989 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6959,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u53 Z2763 53)⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨Z1134,(R (R Z5177 u112 112) u127 127),Z1134,Z1134⟩,⟨Z1975,Z7229,Z1975,Z1975⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4652 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1328,(R (R Z5673 u107 107) u112 112),Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z7641,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3505⟩,⟨⟨Z748,(R Z4788 u78 78),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),Z6732,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2459,(R Z7763 u46 46),Z2459,Z2459⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4007 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z7015 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z346 4),Z4290,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,(R Z5308 u120 120),Z1169,Z1169⟩,⟨Z2012,Z7333,Z2012,Z2012⟩,Z3337⟩,⟨⟨Z606,(R (R Z4694 u115 115) u120 120),Z606,Z606⟩,⟨Z1394,(R (R Z5749 u120 120) u127 127),Z1394,Z1394⟩,⟨(R Z2210 u59 59),Z7661,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3589⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1569,(R Z6778 u64 64),Z1569,Z1569⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7795 u64 64),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4026 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1087,(R (R Z5029 u109 109) u112 112),Z1087,Z1087⟩,⟨(R u117 Z1900 117),(R Z7067 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),(R Z4393 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1196 32),(R (R Z5430 u91 91) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2033,(R (R Z7394 u46 46) u64 64),Z2033,Z2033⟩,Z3385⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4750 u78 78) u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1481,(R (R (R Z5797 u107 107) u112 112) u115 115),Z1481,Z1481⟩,⟨(R Z2316 u46 46),Z7688,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3639⟩,⟨⟨Z888,(R Z4838 u78 78),Z888,Z888⟩,⟨(R (R u32 Z1628 32) u64 64),Z6845,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u124 Z2706 124),(R (R Z7850 u46 46) u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R (R Z4861 u78 78) u112 112),Z944,Z944⟩,⟨Z1762,Z6906,Z1762,Z1762⟩,(R u117 Z2751 117)⟩,⟨⟨Z251,(R Z4130 u91 91),Z251,Z251⟩,⟨Z1117,(R Z5150 u112 112),Z1117,Z1117⟩,⟨Z1959,(R Z7162 u64 64),Z1959,Z1959⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z515,(R (R Z4595 u107 107) u112 112),Z515,Z515⟩,⟨Z1291,(R (R Z5551 u107 107) u109 109),Z1291,Z1291⟩,⟨(R u57 Z2095 57),Z7576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨(R u16 Z714 16),(R Z4773 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1515 32),Z6129,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2410,Z7730,Z2410,Z2410⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3989 u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z6973,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z323,(R Z4222 u109 109),Z323,Z323⟩,⟨Z1151,(R (R Z5215 u91 91) u112 112),Z1151,Z1151⟩,⟨Z1982,Z7243,Z1982,Z1982⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4659 u112 112) u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5691 u112 112),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2180,Z7645,Z2180,Z2180⟩,Z3531⟩,⟨⟨(R Z752 u80 80),(R (R Z4792 u78 78) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1555 32),Z6739,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7779,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4011 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R Z4930 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z7026 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2869⟩,⟨⟨(R u4 Z353 4),(R Z4322 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,(R Z5356 u112 112),Z1175,Z1175⟩,⟨Z2020,(R Z7342 u64 64),Z2020,Z2020⟩,Z3352⟩,⟨⟨Z614,(R Z4735 u78 78),Z614,Z614⟩,⟨(R u32 Z1405 32),(R (R Z5761 u109 109) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2243,(R Z7672 u64 64),Z2243,Z2243⟩,Z3595⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1593,(R Z6805 u64 64),Z1593,Z1593⟩,⟨Z2623,(R Z7816 u64 64),Z2623,Z2623⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4033 u78 78) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1095,(R (R Z5038 u112 112) u120 120),Z1095,Z1095⟩,⟨(R u117 Z1913 117),Z7107,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2953 57)⟩,⟨⟨Z456,Z4398,Z456,Z456⟩,⟨Z1209,(R (R Z5466 u91 91) u112 112),Z1209,Z1209⟩,⟨Z2044,Z7502,Z2044,Z2044⟩,Z3413⟩,⟨⟨Z657,(R Z4754 u78 78),Z657,Z657⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5806 u107 107) u127 127),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2321,(R Z7696 u64 64),Z2321,Z2321⟩,Z3645⟩,⟨⟨Z901,(R Z4843 u78 78),Z901,Z901⟩,⟨(R (R Z1706 u105 105) u113 113),Z6854,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2722 53),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R Z4849 u78 78),Z914,Z914⟩,⟨Z1734,(R Z6873 u64 64),Z1734,Z1734⟩,(R u53 Z2728 53)⟩,⟨⟨(R u65 Z207 65),(R Z4043 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1102,Z5071,Z1102,Z1102⟩,⟨Z1937,Z7120,Z1937,Z1937⟩,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z466,Z4490,Z466,Z466⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2055,(R Z7511 u64 64),Z2055,Z2055⟩,Z3424⟩,⟨⟨(R u16 Z666 16),(R (R Z4760 u78 78) u109 109),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u32 Z1503 32),(R (R Z5821 u109 109) u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7711 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3977 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4868 u78 78) u107 107) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,(R Z6916 u64 64),Z1782,Z1782⟩,(R u53 Z2756 53)⟩,⟨⟨(R Z276 u78 78),(R Z4158 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1124,(R (R Z5164 u107 107) u127 127),Z1124,Z1124⟩,⟨Z1966,(R Z7172 u64 64),Z1966,Z1966⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4622 u109 109) u112 112),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1305,(R (R Z5567 u112 112) u115 115),Z1305,Z1305⟩,⟨Z2145,Z7620,Z2145,Z2145⟩,Z3488⟩,⟨⟨Z723,(R Z4778 u78 78),Z723,Z723⟩,⟨Z1520,(R Z6491 u64 64),Z1520,Z1520⟩,⟨Z2415,(R Z7747 u64 64),Z2415,Z2415⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z6989,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z333,(R Z4254 u91 91),Z333,Z333⟩,⟨Z1161,(R (R Z5278 u107 107) u112 112),Z1161,Z1161⟩,⟨Z2001,Z7280,Z2001,Z2001⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127)⟩,⟨⟨(R u68 Z586 68),(R Z4668 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1347,(R (R Z5724 u107 107) u127 127),Z1347,Z1347⟩,⟨(R (R Z2187 u105 105) u122 122),Z7650,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3563⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R Z4798 u78 78) u127 127),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 Z1560 32),(R Z6760 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2575,(R Z7786 u64 64),Z2575,Z2575⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4016 u78 78) u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4978 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z7042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z4342 u91 91) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,(R (R Z5396 u109 109) u127 127),Z1180,Z1180⟩,⟨Z2025,(R Z7361 u64 64),Z2025,Z2025⟩,Z3372⟩,⟨⟨Z621,(R Z4741 u78 78),Z621,Z621⟩,⟨Z1447,(R (R Z5773 u112 112) u127 127),Z1447,Z1447⟩,⟨Z2264,(R Z7678 u46 46),Z2264,Z2264⟩,Z3617⟩,⟨⟨(R u65 Z840 65),(R (R Z4818 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z6828 u64 64),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2667,(R Z7836 u64 64),Z2667,Z2667⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R Z4853 u78 78),Z928,Z928⟩,⟨Z1743,(R Z6882 u64 64),Z1743,Z1743⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z218 65),(R (R Z4047 u78 78) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1107,(R Z5092 u91 91),Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z7134,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R Z488 u78 78),(R Z4538 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1244 57),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2078 u112 112),(R Z7530 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3430⟩,⟨⟨(R u16 Z707 16),(R (R Z4764 u78 78) u120 120),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1508,(R (R Z5837 u109 109) u127 127),Z1508,Z1508⟩,⟨Z2403,Z7720,Z2403,Z2403⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4872 u78 78) u107 107) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,Z6929,Z1790,Z1790⟩,(R u53 Z2760 53)⟩,⟨⟨Z290,Z4182,Z290,Z290⟩,⟨Z1128,(R Z5172 u112 112),Z1128,Z1128⟩,⟨Z1972,Z7185,Z1972,Z1972⟩,Z3198⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4634 u109 109) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1311,(R Z5655 u109 109),Z1311,Z1311⟩,⟨(R Z2158 u46 46),Z7634,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3498⟩,⟨⟨Z745,(R (R Z4784 u78 78) u91 91),Z745,Z745⟩,⟨Z1544,Z6721,Z1544,Z1544⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z7758 u64 64),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4003 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4896 u78 78) u115 115),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z7005 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z340 4),Z4274,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R Z5296 u112 112),Z1165,Z1165⟩,⟨Z2009,(R (R Z7289 u46 46) u64 64),Z2009,Z2009⟩,Z3323⟩,⟨⟨Z599,(R (R Z4672 u112 112) u127 127),Z599,Z599⟩,⟨(R Z1364 u59 59),(R (R Z5734 u112 112) u120 120),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2196,(R Z7656 u46 46),Z2196,Z2196⟩,Z3575⟩,⟨⟨(R u16 Z767 16),(R (R Z4803 u78 78) u91 91),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1566,Z6773,Z1566,Z1566⟩,⟨Z2585,(R Z7790 u64 64),Z2585,Z2585⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4021 u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R (R Z5021 u107 107) u109 109),Z1076,Z1076⟩,⟨(R u53 Z1887 53),Z7059,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z392 1),(R Z4362 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R Z5401 u112 112),Z1186,Z1186⟩,⟨Z2029,(R Z7391 u64 64),Z2029,Z2029⟩,Z3380⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4746 u78 78) u115 115),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1472,(R (R (R Z5792 u107 107) u109 109) u120 120),Z1472,Z1472⟩,⟨(R u124 Z2282 124),(R (R Z7684 u46 46) u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3633⟩,⟨⟨Z882,(R (R Z4822 u78 78) u120 120),Z882,Z882⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z6838 u64 64),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2678,(R Z7843 u46 46),Z2678,Z2678⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4858 u78 78) u127 127),Z940,Z940⟩,⟨Z1755,(R Z6900 u64 64),Z1755,Z1755⟩,(R u117 Z2741 117)⟩,⟨⟨Z248,Z4114,Z248,Z248⟩,⟨Z1114,(R Z5131 u112 112),Z1114,Z1114⟩,⟨Z1952,(R Z7148 u46 46),Z1952,Z1952⟩,(R u124 Z3098 124)⟩,⟨⟨Z509,Z4582,Z509,Z509⟩,⟨(R u57 Z1253 57),(R Z5535 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7565 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3446⟩,⟨⟨(R u16 Z711 16),(R (R Z4769 u78 78) u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1512 32),(R (R Z5848 u112 112) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2407,(R Z7726 u64 64),Z2407,Z2407⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4877 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6965,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u117 Z2784 117)⟩,⟨⟨Z306,Z4206,Z306,Z306⟩,⟨Z1135,(R Z5188 u120 120),Z1135,Z1135⟩,⟨Z1976,Z7233,Z1976,Z1976⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u4 Z560 4),(R (R Z4654 u112 112) u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,(R (R Z5680 u109 109) u112 112),Z1331,Z1331⟩,⟨Z2173,(R Z7642 u64 64),Z2173,Z2173⟩,Z3527⟩,⟨⟨Z749,(R Z4789 u78 78),Z749,Z749⟩,⟨(R (R Z1552 u78 78) u96 96),Z6734,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u16 Z2461 16),(R (R Z7765 u46 46) u64 64),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4008 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),(R (R Z4903 u78 78) u127 127),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1857 68),(R Z7021 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z347 4),(R Z4298 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,(R (R Z5309 u120 120) u127 127),Z1172,Z1172⟩,⟨Z2013,Z7338,Z2013,Z2013⟩,Z3339⟩,⟨⟨Z608,(R Z4714 u120 120),Z608,Z608⟩,⟨(R u32 Z1395 32),(R (R Z5754 u107 107) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2212 u59 59),(R Z7663 u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3591⟩,⟨⟨(R u16 Z773 16),(R (R Z4807 u78 78) u91 91),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1571,Z6794,Z1571,Z1571⟩,⟨(R (R Z2608 u113 113) u122 122),Z7801,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4028 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R (R Z5035 u109 109) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z7084,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u65 Z424 65),(R Z4394 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),(R (R Z5447 u91 91) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2035,(R Z7396 u64 64),Z2035,Z2035⟩,Z3386⟩,⟨⟨(R u16 Z653 16),(R Z4751 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5798 u107 107) u112 112) u120 120),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2318 u46 46),Z7691,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3641⟩,⟨⟨Z895,(R (R Z4840 u78 78) u107 107),Z895,Z895⟩,⟨Z1659,(R Z6847 u64 64),Z1659,Z1659⟩,⟨(R u124 Z2707 124),(R (R Z7851 u46 46) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u115 115),(R (R Z4863 u78 78) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1763,Z6908,Z1763,Z1763⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z254,Z4134,Z254,Z254⟩,⟨Z1118,(R Z5152 u115 115),Z1118,Z1118⟩,⟨Z1961,(R Z7167 u46 46),Z1961,Z1961⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z517,(R (R Z4596 u107 107) u112 112),Z517,Z517⟩,⟨Z1294,(R (R Z5552 u107 107) u112 112),Z1294,Z1294⟩,⟨(R u57 Z2100 57),(R Z7577 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3471⟩,⟨⟨(R u16 Z715 16),(R Z4774 u78 78),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1516 32),(R Z6153 u46 46),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2411,(R Z7731 u64 64),Z2411,Z2411⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z6976,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2788 117)⟩,⟨⟨Z327,(R Z4226 u112 112),Z327,Z327⟩,⟨Z1153,(R (R Z5221 u91 91) u127 127),Z1153,Z1153⟩,⟨Z1984,Z7245,Z1984,Z1984⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z4660 u112 112) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5692 u112 112) u127 127),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7646,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3534⟩,⟨⟨(R Z753 u80 80),(R Z4793 u78 78),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1556 32),(R Z6744 u46 46),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4012 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z4945 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z7027 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878⟩,⟨⟨(R u68 Z361 68),(R Z4326 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R (R Z5382 u107 107) u109 109),Z1176,Z1176⟩,⟨Z2021,Z7343,Z2021,Z2021⟩,Z3353⟩,⟨⟨Z615,(R (R Z4736 u78 78) u91 91),Z615,Z615⟩,⟨(R Z1418 u60 60),(R Z5766 u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2246,(R Z7674 u46 46),Z2246,Z2246⟩,Z3596⟩,⟨⟨(R u16 Z780 16),(R Z4814 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6818,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R Z2634 u59 59),(R Z7819 u46 46),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4034 u78 78) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1097,(R Z5040 u112 112),Z1097,Z1097⟩,⟨(R Z1919 u109 109),Z7108,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2954 57)⟩,⟨⟨Z459,(R Z4406 u120 120),Z459,Z459⟩,⟨Z1211,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1211,Z1211⟩,⟨Z2047,Z7503,Z2047,Z2047⟩,Z3415⟩,⟨⟨Z658,(R Z4756 u78 78),Z658,Z658⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5813 u107 107) u120 120) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2391,(R Z7701 u46 46),Z2391,Z2391⟩,Z3647⟩,⟨⟨Z903,(R (R Z4844 u78 78) u115 115),Z903,Z903⟩,⟨Z1712,(R Z6855 u64 64),Z1712,Z1712⟩,(R u53 Z2724 53),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29555 ok29555)
