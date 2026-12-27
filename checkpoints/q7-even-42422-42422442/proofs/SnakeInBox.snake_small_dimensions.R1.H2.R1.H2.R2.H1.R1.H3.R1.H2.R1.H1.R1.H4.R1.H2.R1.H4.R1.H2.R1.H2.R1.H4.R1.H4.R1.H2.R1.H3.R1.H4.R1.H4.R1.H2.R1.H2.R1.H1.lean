import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023726655) (lf 1153011673150750756) (lf 57349)) (node (lf 34637904994343) (lf 1135002774548742190) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120453701) (lf 7084387488397454164012) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1004399483456716814) (lf 16443613413) (lf 16443613413))) (node (node (lf 1663115) (lf 3522847) (lf 8560081977201117233194) (lf 1663115)) (node (lf 105564995961004) (lf 1008922877850550356) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028197523471) (lf 8855301942174068244526) (lf 61028197523471) (lf 61028197523471)) (node (lf 59930564993069) (lf 6272631650169745866760) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12349259912) (lf 3490125) (lf 7231979457584931782704) (lf 12349259912)) (node (lf 1405189058732695606) (lf 7084387480700872769566) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 729159) (lf 7600923351756606799930) (lf 729159) (lf 729159)) (node (lf 62129856946225) (lf 9002947931467330224136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26940786663461) (lf 3187075) (lf 1153035862406725692) (lf 26940786663461)) (node (lf 106115691307167) (lf 1008906378532012072) (lf 106115691307167) (lf 106115691307167)) (node (lf 16980386013) (lf 918844283602698312) (lf 16980386013) (lf 16980386013)) (node (lf 13724936101522781798484) (lf 91263491948564) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597575) (lf 70927023611969) (lf 9445795905419894161444) (lf 1597575)) (node (lf 105015240155307) (lf 107214866939962) (lf 105015240155307) (lf 105015240155307)) (node (lf 128106595147913) (lf 864785694911365164) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 122606687060006) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3244331) (lf 855777391849996330) (lf 43433863667727)) (node (lf 16308920467) (lf 131954482593904) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434573) (lf 8265096203806836424750) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 7674593206973476683784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12550627475) (lf 3490139) (lf 9003074054247129382960) (lf 12550627475)) (node (lf 105015911276715) (lf 7822320294045380313118) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 9298167921729048674362) (lf 2023623) (lf 2023623)) (node (lf 70926083956785) (lf 7674584203072756809742) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 31339370061833) (lf 774708756708950046) (lf 8707908142365311565886) (lf 31339370061833)) (node (lf 4362592305) (lf 918844280247222312) (lf 4362592305) (lf 4362592305)) (node (lf 8657838161) (lf 8265096220299510841420) (lf 8657838161) (lf 8657838161)) (node (lf 16577781943) (lf 1153052355081388052) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1351813) (lf 141304157569216) (lf 8781442903887011250214) (lf 1351813)) (node (lf 131404458746023) (lf 107215269593152) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 8265069181109560524844) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 950363987328352312) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5435940873) (lf 3178809) (lf 9445615764733333897258) (lf 5435940873)) (node (lf 30239992635415) (lf 86869471985694) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965257) (lf 7600923349557583544374) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 7674638242969750470664) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 303139) (lf 3260777) (lf 1098979471933276216) (lf 303139)) (node (lf 68723839311917) (lf 8265096195010743402526) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777865) (lf 7822338327135587500096) (lf 1777865) (lf 1777865)) (node (lf 132507057856721) (lf 792711603769704462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6862972516324592599178) (lf 1080953531370700830) (lf 9445777915210640457808) (lf 6862972516324592599178)) (node (lf 140750441873584) (lf 1008922871206674472) (lf 140750441873584) (lf 140750441873584)) (node (lf 106994141370981130044981282) (lf 1080977168320561230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615675) (lf 7674611236765148987428) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 3260687) (lf 8560145025396877279270) (lf 13355835527)) (node (lf 62126769446959) (lf 1008918477656555596) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124497688531386436) (lf 1135001672554086444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8255283307) (lf 140752454680636) (lf 8255283307) (lf 8255283307))) (node (node (lf 1243039678052057092) (lf 3178821) (lf 8707664940288851722288) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 6715398556030482104350) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 9298086854736732602422) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090831) (lf 1062924286098374664) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1026915284114751620) (lf 3441009) (lf 882809985133166652) (lf 1026915284114751620)) (node (lf 34638576148527) (lf 864785690750451752) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 954868682575216704) (lf 1728715) (lf 1728715)) (node (lf 7852679219) (lf 1062927584633257998) (lf 7852679219) (lf 7852679219))) (node (node (lf 97318390292645) (lf 131954482479144) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 7379481350381815316524) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1135039055815180400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672658419804) (lf 801730897652367396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 155655) (lf 115457138711701987074490430) (lf 9445588739837034741796) (lf 155655)) (node (lf 34637770743847) (lf 878307492667850806) (lf 34637770743847) (lf 34637770743847)) (node (lf 57730333745221) (lf 8264979109117012951084) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1004396186398179364) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3260709) (lf 9445525692740786323498) (lf 11476885643)) (node (lf 131954281685166) (lf 116561319805012) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364644900102929432590) (lf 7600959373956556062766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 7010501413119470108680) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118759605059720) (lf 3457359) (lf 7674728336952530599984) (lf 118759605059720)) (node (lf 12953526455) (lf 9297996769550045495326) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 864793391090106426) (lf 581655) (lf 581655)) (node (lf 70926084202577) (lf 8781713103371979554824) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 31339370061863) (lf 3416479) (lf 1153049056546455612) (lf 31339370061863)) (node (lf 105015642808479) (lf 954865381221548072) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810645) (lf 8855446071655795523656) (lf 1810645) (lf 1810645)) (node (lf 16980549861) (lf 936845484885409812) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 70926889525345) (lf 6789167522324991524902) (lf 1597587)) (node (lf 97318524477583) (lf 918839882200645667) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1004403883784994864) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697611) (lf 3457327) (lf 1062942977796046890) (lf 113811198697611)) (node (lf 16443187379) (lf 138551552360572) (lf 16443187379) (lf 16443187379)) (node (lf 5436465225) (lf 1008901982499110958) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091597) (lf 6494019600652427411464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 4228112399) (lf 3440993) (lf 1044932977064640562) (lf 4228112399)) (node (lf 138001528610987) (lf 900806795349000222) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 1135009369001230394) (lf 1777753) (lf 1777753)) (node (lf 111225898279994892218925104) (lf 6272640660667535507470) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 89464347826477860678582280) (lf 878301993499017246) (lf 9445795919713545322558) (lf 89464347826477860678582280)) (node (lf 70922862567473) (lf 109959216431144) (lf 70922862567473) (lf 70922862567473)) (node (lf 9445746397716005191888) (lf 9298167931624653324364) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70926621122617) (lf 6789149506826970382372) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1006706695) (lf 1157563658807279808) (lf 828753594928267302) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 105564056043584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893214411) (lf 8855392013067104190508) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487591464) (lf 122608700391484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 401417) (lf 3391803) (lf 9445669807928862441514) (lf 401417)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 864791192066850870) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574823) (lf 801715504489578504) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1351843) (lf 3195245) (lf 9445588750832151019576) (lf 1351843)) (node (lf 1423205656265465900) (lf 954849990877544478) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1007699) (lf 9298077853035035983936) (lf 1007699) (lf 1007699)) (node (lf 132507057660081) (lf 8560081961807954444302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8633913991695749628042) (lf 1134996726899245086) (lf 9445804936808404729936) (lf 8633913991695749628042)) (node (lf 1630403) (lf 1080987063388209192) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1008922872817385556) (lf 1876163) (lf 1876163)) (node (lf 16980599027) (lf 9002776810074652622884) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3522833) (lf 8707800042780114944038) (lf 1122313)) (node (lf 4362477613) (lf 112163273244748) (lf 4362477613) (lf 4362477613)) (node (lf 13758980293) (lf 9297978763947629002798) (lf 13758980293) (lf 13758980293)) (node (lf 7181262891) (lf 1153035862406848592) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691241495) (lf 3293509) (lf 8560118009296671146032) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 8855446061760190873654) (lf 1990867) (lf 1990867)) (node (lf 132507191861423) (lf 7674701293364533772296) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88859811120685952419553314) (lf 3391859) (lf 1071961172301299772) (lf 88859811120685952419553314)) (node (lf 69823216705583) (lf 1080958476085461032) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 1008911878103760960) (lf 1663131) (lf 1663131)) (node (lf 16577880243) (lf 8707718964792682594318) (lf 16577880243) (lf 16577880243))) (node (node (lf 130303739125925) (lf 864785697394393132) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 8264925065921484406828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1004392885984198664) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792886373586534460) (lf 8560118002699601379364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 8560226089090658467876) (lf 1106053)) (node (lf 61027123585067) (lf 107214598553654) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135164195684672269221896) (lf 7379562415175108132908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 122606552842276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1417349) (lf 3211559) (lf 7010591503803715354666) (lf 1417349)) (node (lf 11289920815357227327522) (lf 1135030259721961507) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297862) (lf 7600977388355065577518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 8707601867903835865096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3959676955) (lf 3490133) (lf 8560226095687728234544) (lf 3959676955)) (node (lf 34638710399019) (lf 7600923336363444011038) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 900822188109135930) (lf 1827033) (lf 1827033)) (node (lf 62129722695761) (lf 765690004797292558) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57728185999399) (lf 3359103) (lf 1153052355081388092) (lf 57728185999399)) (node (lf 860289795624386718) (lf 918839882200645672) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 794719) (lf 1080973869785677896) (lf 794719) (lf 794719)) (node (lf 2023543) (lf 114354578489364) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 70926621089857) (lf 9002776811174164250662) (lf 2483101701)) (node (lf 131403519221903) (lf 927848738507571264) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 900814491930394668) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1004417077924724784) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3162419) (lf 7674701312056231444522) (lf 113811198828687)) (node (lf 134152768077988) (lf 837756396002148382) (lf 134152768077988) (lf 134152768077988)) (node (lf 53331750395977) (lf 1135002771931463726) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 7674611221371986198536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 999903581552459926) (lf 3539297) (lf 9445588747533616136242) (lf 999903581552459926)) (node (lf 1126004372998078634) (lf 918821193455861790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 7600959383852160712768) (lf 6510288969) (lf 6510288969)) (node (lf 132507192107185) (lf 8707610878401625505806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 90068884478223274941366282) (lf 864777994370547742) (lf 9445669822222513602628) (lf 90068884478223274941366282)) (node (lf 106115691389105) (lf 1008918473160097832) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909264) (lf 1135019264605880396) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 113643749955258445950943288) (lf 8560036937906308562980) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 855775192826740774) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1008916280780783688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197963) (lf 1008900882584829996) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 129756532932668) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023082331226120) (lf 3244349) (lf 9445777894319919530026) (lf 1225023082331226120)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 8855337975369133785142) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856700463) (lf 7674674271766769500168) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1351717) (lf 3342701) (lf 9445669815625443835960) (lf 1351717)) (node (lf 35738356244511) (lf 1008893186406088734) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 8855365002464456196160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303419117745) (lf 7674674275065304383502) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 59926672416811) (lf 102265520603176) (lf 9445795942803289505896) (lf 59926672416811)) (node (lf 46734412128261) (lf 131949449314344) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1135023662652391508) (lf 1892547) (lf 1892547)) (node (lf 16846250171) (lf 7010555471708161441828) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13490004103) (lf 3277077) (lf 8781713119864653971494) (lf 13490004103)) (node (lf 62126769446953) (lf 954876383787122766) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 8264979110216524578862) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 1153051261945249900) (lf 15906726059) (lf 15906726059))) (node (node (lf 1499287) (lf 3375433) (lf 855780690384879664) (lf 1499287)) (node (lf 9076653868811560468630) (lf 6863008537417445982238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 1080963974181027894) (lf 64327672045589) (lf 64327672045589)) (node (lf 8855513644349823500462) (lf 7674728314962298044424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100617059360903) (lf 3309941) (lf 1044942872669356092) (lf 100617059360903)) (node (lf 69823216672799) (lf 819750793317302312) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1135012667536113728) (lf 6510321749) (lf 6510321749)) (node (lf 68727597867123) (lf 9445615749340171108366) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15906250925) (lf 878307492130979886) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 783720901618548780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 122604673794056) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719085) (lf 9445561718239270469668) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 70927023808609) (lf 9003056033251550101540) (lf 1597573)) (node (lf 61026049777679) (lf 927843788759089210) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 8265006130714777223212) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153037514090479652) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3326247) (lf 8707691958588081111082) (lf 1171471)) (node (lf 12282388627) (lf 123158389571680) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092016033906830) (lf 8265069182209072152622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 6494001586253917896712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1532059) (lf 3490135) (lf 8707908134668730171440) (lf 1532059)) (node (lf 34638576115755) (lf 864777997927317534) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 927843785873408058) (lf 1728711) (lf 1728711)) (node (lf 62129722499121) (lf 6272631653468280750094) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 57727649128485) (lf 3473791) (lf 8560226103384309628990) (lf 57727649128485)) (node (lf 4362592317) (lf 1080969471201902632) (lf 4362592317) (lf 4362592317)) (node (lf 1843423) (lf 8265069198701746569292) (lf 1843423) (lf 1843423)) (node (lf 8121147447) (lf 1153025966801928212) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 141304224686273) (lf 7231916401692590342182) (lf 4630814725)) (node (lf 105015105904783) (lf 1008913531800387648) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560226109437932765320) (lf 918828890037256236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 1071972721602969648) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310794) (lf 3359031) (lf 9445588743135569625130) (lf 927837191354310794)) (node (lf 1499191) (lf 927828389891735582) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 8264979114614571089974) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 9445498652451324379144) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 532511) (lf 3309923) (lf 936849882932019256) (lf 532511)) (node (lf 9224227823600260169882) (lf 8855364983772758523934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 900825486644019264) (lf 14564368585) (lf 14564368585)) (node (lf 141303419363537) (lf 8707628892800135020558) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 96218878664843) (lf 927848736225869854) (lf 9445804930211334963268) (lf 96218878664843)) (node (lf 106115624272048) (lf 112158642372648) (lf 106115624272048) (lf 106115624272048)) (node (lf 876647) (lf 8855446074954330406990) (lf 876647) (lf 876647)) (node (lf 113643749955257345633878072) (lf 6494019616045590200356) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1062940778772791334) (lf 11208302727)) (node (lf 35737416622121) (lf 109964250038344) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 9298239971626505338924) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582792) (lf 134155384815676) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3422724115) (lf 3350935) (lf 9003083058147849257002) (lf 3422724115)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 8855355989767643299894) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 110620845065368920025317422) (lf 855758700152324104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88255274378863047984037892) (lf 3260783) (lf 9003074058645175894072) (lf 88255274378863047984037892)) (node (lf 69823350956087) (lf 1134993975838441502) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 8265096213702441074752) (lf 2056413) (lf 2056413)) (node (lf 9445818464107209818288) (lf 855761998687207438) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33538393350181) (lf 112161125400616) (lf 9445804952201567518828) (lf 33538393350181)) (node (lf 117111747322053) (lf 8456699944) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1080987064327864416) (lf 1925283) (lf 1925283)) (node (lf 70926889558125) (lf 8707655926492527198244) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2885804043) (lf 3408159) (lf 792726996932493354) (lf 2885804043)) (node (lf 106114751783085) (lf 113262784872526) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 7527136368864564609070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 74770817384456) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282224791) (lf 3490121) (lf 1062946276330930224) (lf 12282224791)) (node (lf 66524279136297) (lf 8855256897381701435422) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771141) (lf 100064014827574) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 9445615746041636225032) (lf 1974385) (lf 1974385))) (node (node (lf 1035927981531652258) (lf 3424633) (lf 1044949469739221052) (lf 1035927981531652258)) (node (lf 106115691405487) (lf 1008901980485435432) (lf 106115691405487) (lf 106115691405487)) (node (lf 8389369941) (lf 8265060189303468556360) (lf 8389369941) (lf 8389369941)) (node (lf 68727597867093) (lf 9445669792535699652622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26941189349415) (lf 1008901984982138926) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 7527091331768779194412) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1004417075240370184) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609606975708) (lf 1044925280483246116) (lf 1153060609606975708) (lf 1153060609606975708)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634747998) (lf 7674701308757696561188) (lf 90117)) (node (lf 26941189316623) (lf 1135014320159031342) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 7379535393577343860780) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 116008006680590) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3178789) (lf 8707655929791062081578) (lf 10403045515)) (node (lf 1080969475564880044) (lf 1080980471888609364) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465414) (lf 864786794020339758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 6493992579054663139336) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14496743560) (lf 3359055) (lf 8707718983484380266544) (lf 14496743560)) (node (lf 1405189058262908968) (lf 8264979101420431556638) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 974937) (lf 7822284280641524072506) (lf 974937) (lf 974937)) (node (lf 70926084202601) (lf 9445669789237164769288) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31338833174565) (lf 3219847) (lf 1062977062656868412) (lf 31338833174565)) (node (lf 105015911309487) (lf 100063611633704) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843421) (lf 8855365006862502707272) (lf 1843421) (lf 1843421)) (node (lf 13724936103172250566740) (lf 1153014971685486612) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1204363) (lf 70926889590897) (lf 9445804912619148918820) (lf 1204363)) (node (lf 97318524510351) (lf 107214866989114) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013061) (lf 7527172396562072010796) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1004399485335765034) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044522893318) (lf 3260715) (lf 882798990016872490) (lf 81605370723245044522893318)) (node (lf 133603213631667) (lf 138549404860536) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 8855446057362144362542) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091621) (lf 8560036922513145774088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12550627467) (lf 3318163) (lf 9445795912016963928112) (lf 12550627467)) (node (lf 105015911276699) (lf 8265042151815214858270) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 1008908579568877626) (lf 1630359) (lf 1630359)) (node (lf 111225898279995991999184976) (lf 8707601871202370748430) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 57728186064937) (lf 878296495940796446) (lf 9003056047545201262654) (lf 57728186064937)) (node (lf 35738222010417) (lf 927851479636181032) (lf 35738222010417) (lf 35738222010417)) (node (lf 106390194929471084095537232) (lf 954875279644983372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 135805928259766) (lf 6272640672762163413028) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1613957) (lf 141304157438144) (lf 9445525690541763067942) (lf 1613957)) (node (lf 131403384938639) (lf 1135012670153392192) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 927836089292013612) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 1004407182856798264) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 401423) (lf 3211577) (lf 8560226092389193351210) (lf 401423)) (node (lf 34638307581975) (lf 1134993975837786142) (lf 34638307581975) (lf 34638307581975)) (node (lf 7584096337) (lf 7822284278442500816950) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 8560081958509419560968) (lf 1957999) (lf 1957999))) (node (node (lf 319523) (lf 3309929) (lf 1153022668267028536) (lf 319523)) (node (lf 1423172670715281452) (lf 8855392005370522796062) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761931) (lf 8265060184905422045248) (lf 761931) (lf 761931)) (node (lf 132507057856689) (lf 7010555459613533536270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8633913991695816810658) (lf 1080971123556745246) (lf 8781713142954398154832) (lf 8633913991695816810658)) (node (lf 565315) (lf 1080980466318344232) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1135020364117508174) (lf 1892581) (lf 1892581)) (node (lf 8523833459) (lf 8560054952304818077732) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208417415) (lf 3293455) (lf 8707718977986822127654) (lf 11208417415)) (node (lf 7583703087) (lf 1008918479804039244) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285802504266) (lf 6863008546213539004462) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315742795) (lf 950373883738456132) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243039678052057092) (lf 3195205) (lf 828759092486406192) (lf 1243039678052057092)) (node (lf 105015642742935) (lf 6862972508620426952734) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 8265096208204882935862) (lf 696403) (lf 696403)) (node (lf 132507192090799) (lf 1071931485487333384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1368103) (lf 3457393) (lf 936853181466918972) (lf 1368103)) (node (lf 34638576148511) (lf 918828887084204072) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 8855446067257749012544) (lf 2056403) (lf 2056403)) (node (lf 111830139851395719213236274) (lf 1071934784022216718) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11879686315) (lf 10939727912) (lf 11879686315) (lf 11879686315)) (node (lf 117111747289221) (lf 7527055302971760164908) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 131949852033136) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672658419772) (lf 828752495416639524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 155659) (lf 115457101795695841518534718) (lf 7674728330355460833316) (lf 155659)) (node (lf 25841409253391) (lf 1008913531129298998) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 837764096744439852) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 950356289404665892) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3309861) (lf 8707664936990316838954) (lf 13624500363)) (node (lf 131954281685164) (lf 1080987066810892384) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858300559) (lf 8265042160611307880494) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 7231862342004387381256) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14497022088) (lf 3375445) (lf 8560172052492199690288) (lf 14497022088)) (node (lf 1581241) (lf 837756400565698590) (lf 1581241) (lf 1581241)) (node (lf 974871) (lf 9298023806540972556346) (lf 974871) (lf 974871)) (node (lf 70926084202545) (lf 9003074032256896827400) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 26940786663433) (lf 3441021) (lf 1071986461069115452) (lf 26940786663433)) (node (lf 864796144299327662) (lf 1008908577555300392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16980353229) (lf 1008916275747618888) (lf 16980353229) (lf 16980353229)) (node (lf 16980549845) (lf 1153018270220419092) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 70926889525313) (lf 765703200144965670) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 918839888039215168) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 8855337969871575646252) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 116010288382000) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3178801) (lf 1071950177185005610) (lf 96217938911367)) (node (lf 16443138213) (lf 774706000279437342) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192783) (lf 1080959576134516782) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 6789167505832317108232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86441664369572064459407374) (lf 3473761) (lf 1062947375842558002) (lf 86441664369572064459407374)) (node (lf 102816351084699) (lf 7822338308443889827870) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 102263038083130) (lf 6510288981) (lf 6510288981)) (node (lf 132507192107241) (lf 6494001589552452780046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32438747504683) (lf 878304192522305566) (lf 9445831948510564352062) (lf 32438747504683)) (node (lf 8657575997) (lf 1135017065582231592) (lf 8657575997) (lf 8657575997)) (node (lf 1013431976714764496) (lf 1008918475173527628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 66528306077753) (lf 747687702123823140) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 105561572532288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 954857687056285740) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205353373736) (lf 122609505796156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 663561) (lf 3440955) (lf 8707908131370195288106) (lf 663561)) (node (lf 105015777091763) (lf 6862963501421172195358) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 9298023804341949300790) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897071) (lf 7674647250169005228040) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1368227) (lf 3244397) (lf 9445615772429915291704) (lf 1368227)) (node (lf 1564735) (lf 8855446048566051340318) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 918839885556187200) (lf 679963) (lf 679963)) (node (lf 141303419314385) (lf 8707655914397899292686) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1417261) (lf 1135014319085289502) (lf 9445831958406169002064) (lf 1417261)) (node (lf 1663171) (lf 123153356161064) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9298167936022699835476) (lf 1876131) (lf 1876131)) (node (lf 16980599019) (lf 9445498667844487168036) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4899020805) (lf 3178773) (lf 9445669805729839185958) (lf 4899020805)) (node (lf 62126769446957) (lf 1135019269370642508) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480331) (lf 819750798149206062) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 1153049062116687976) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237139) (lf 3342661) (lf 8707691961886615994416) (lf 1237139)) (node (lf 9076653869361651925142) (lf 783713204634501150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 1008906380142968886) (lf 1728659) (lf 1728659)) (node (lf 131407143362735) (lf 8560145008904202862600) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 88859811084653856798556166) (lf 3178869) (lf 1098982770468175932) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 94566053412904) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 1080969471739166784) (lf 2056347) (lf 2056347)) (node (lf 16846315699) (lf 8781505941087655018510) (lf 16846315699) (lf 16846315699))) (node (node (lf 15906218155) (lf 878307491996762156) (lf 15906218155) (lf 15906218155)) (node (lf 8412670172895966150788) (lf 8855220876281263800364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1004393985495842824) (lf 7047258149) (lf 7047258149)) (node (lf 141304224768245) (lf 8707691955289546227748) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 8707800041680603316260) (lf 1138821)) (node (lf 61026049810447) (lf 864793393975787578) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 7527136367765052981292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 1004417077119418404) (lf 7986815079) (lf 7986815079))) (node (node (lf 1679493) (lf 3227943) (lf 7231952432688632627242) (lf 1679493)) (node (lf 11289920813158002606098) (lf 1135030262339436640) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191291231262545068174) (lf 8265060175009817395246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 8781388844198808289288) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1302683) (lf 3359063) (lf 8707800048277673082928) (lf 1302683)) (node (lf 33539064487979) (lf 7822284265248361283614) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 8265060181606887161914) (lf 1777863) (lf 1777863)) (node (lf 62129722695729) (lf 792711602964168718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 57727112241161) (lf 3383707) (lf 1153055653616320572) (lf 57727112241161)) (node (lf 1581121) (lf 927847081589604392) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 9298239987019668127816) (lf 778319) (lf 778319)) (node (lf 8121147507) (lf 127550328635412) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4630585349) (lf 70926620958785) (lf 9445498668943998795814) (lf 4630585349)) (node (lf 105015105904807) (lf 954868685058244672) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668906121) (lf 7600977387255553949740) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1062946276331118640) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783713206178758790) (lf 3195187) (lf 8560145027595900534826) (lf 783713206178758790)) (node (lf 16376070322) (lf 864777994169024542) (lf 16376070322) (lf 16376070322)) (node (lf 62127843418185) (lf 95665968316462) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 8560054936911655288840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 999903581552459918) (lf 3162467) (lf 9445669812326908952626) (lf 999903581552459918)) (node (lf 1126004372998078618) (lf 9298077834343338311710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120967257) (lf 7822320312737077985344) (lf 8120967257) (lf 8120967257)) (node (lf 141303419363561) (lf 765690006005432334) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 90068884532266470469812234) (lf 878307491057238046) (lf 9003056050843736145988) (lf 90068884532266470469812234)) (node (lf 141300197744825) (lf 1080976068271767592) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 112158642733132) (lf 843877) (lf 843877)) (node (lf 113643749955258445950812216) (lf 8707610890496253411364) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 882796790993616934) (lf 4765048839)) (node (lf 1450033) (lf 1080973874818842696) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 9298167914032467279916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 129757338239036) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1204243) (lf 3277117) (lf 8781713122063677227050) (lf 1204243)) (node (lf 105015777091735) (lf 7600833264370896437278) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 900819989488533558) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438094895) (lf 8560117987306438590472) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 24741763391493) (lf 3162479) (lf 8707908139066776682552) (lf 24741763391493)) (node (lf 69823350956091) (lf 1080950780041494558) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 927847084408291392) (lf 1827037) (lf 1827037)) (node (lf 9445818464107210014928) (lf 8707691943194918322190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 33538124898341) (lf 105564055535656) (lf 9003083092232709718120) (lf 33538124898341)) (node (lf 97926681079912863791333380) (lf 1135039055815114792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 116556689244244) (lf 1892515) (lf 1892515)) (node (lf 1135045111048913082) (lf 7231916400593078714404) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13490004101) (lf 3293461) (lf 9003074048749571244070) (lf 13490004101)) (node (lf 7583703081) (lf 1008919577168183374) (lf 7583703081) (lf 7583703081)) (node (lf 14832738501) (lf 837765196256067630) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 1153055659991761012) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 3408201) (lf 882802288551755824) (lf 10671546515)) (node (lf 1515577) (lf 7084369466302363254814) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9298239977124063477814) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913600174) (lf 8560172030501967134728) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 127005875364007) (lf 3252619) (lf 1062957271447273532) (lf 127005875364007)) (node (lf 69823216607263) (lf 837765192095219752) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 105561572966464) (lf 6510321741) (lf 6510321741)) (node (lf 66528306159701) (lf 8560226076996030562318) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15906218149) (lf 900827139535339566) (lf 15906218149) (lf 15906218149)) (node (lf 13893181639) (lf 6863008545114027376684) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 936823494854443016) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719069) (lf 855774093315112996) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 70927023808577) (lf 9445777891021384646692) (lf 1138823)) (node (lf 61027123585039) (lf 1008908582051905594) (lf 61027123585039) (lf 61027123585039)) (node (lf 110514274869385) (lf 8855301941074556616748) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1153044111160246308) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 3457321) (lf 8781478934883053535274) (lf 3154370575)) (node (lf 16308953267) (lf 131952335061104) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 927837188803641390) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 6567788562548890320904) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671579283) (lf 3359067) (lf 8781695110963702595632) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 9298023791147809767454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 8265096210403906191418) (lf 1728663) (lf 1728663)) (node (lf 70926084153425) (lf 6789140487533087719438) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 31338833158153) (lf 3506559) (lf 8707800055974254477374) (lf 31338833158153)) (node (lf 70922862583869) (lf 105561169854504) (lf 70922862583869) (lf 70922862583869)) (node (lf 1827023) (lf 8855365009061525962828) (lf 1827023) (lf 1827023)) (node (lf 7986896951) (lf 1153029265336860692) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1122437) (lf 141304224555201) (lf 7674638259462424887334) (lf 1122437)) (node (lf 131404458746027) (lf 1080969474624847936) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262138234951729288) (lf 9298077842039919706156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 1153037514895786032) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837191354310790) (lf 3408183) (lf 7674728333653995716650) (lf 927837191354310790)) (node (lf 31339772796967) (lf 954849988058611742) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 8855274924974350483510) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 6789194527430081380360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 794655) (lf 3178857) (lf 1044936275599523896) (lf 794655)) (node (lf 35738222026797) (lf 927828392710619166) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777877) (lf 9298059838636526469184) (lf 1777877) (lf 1777877)) (node (lf 141303419363505) (lf 9002776797980024717326) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 129204361732267) (lf 954870333990141982) (lf 9445831951809099235396) (lf 129204361732267)) (node (lf 1153027620231119024) (lf 1008919572671741992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942183) (lf 1008919574282502222) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 6789167521225479897124) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1071947978161750054) (lf 13355786375)) (node (lf 3288719401) (lf 927853686511222860) (lf 3288719401) (lf 3288719401)) (node (lf 59929625468997) (lf 1080958477025542188) (lf 59929625468997) (lf 59929625468997)) (node (lf 131957033566408) (lf 140746078969916) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 12013756563) (lf 3375425) (lf 9445831937515448074282) (lf 12013756563)) (node (lf 105015642841255) (lf 774706005379743774) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360118984) (lf 918834387998048310) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 110621361578709332567638062) (lf 882780298319200264) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10773348921001831055364) (lf 3285391) (lf 9445795916415010439224) (lf 10773348921001831055364)) (node (lf 35738356146207) (lf 86869875294238) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 8855392024062220468288) (lf 1810587) (lf 1810587)) (node (lf 9445818464106941382832) (lf 882783596854083598) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 59926672416805) (lf 116559171977256) (lf 9445831973799331790956) (lf 59926672416805)) (node (lf 125907840344261) (lf 138546921832488) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1135030259722158176) (lf 1990851) (lf 1990851)) (node (lf 70926889558077) (lf 8781442902787499622436) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1171595) (lf 3440927) (lf 7010555475006696325162) (lf 1171595)) (node (lf 132503030849709) (lf 1135020368882270286) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 7600923345159537033262) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 936823494652624904) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159239) (lf 3375437) (lf 1071953475719888944) (lf 12282159239)) (node (lf 66524816023593) (lf 819742001653530654) (lf 66524816023593) (lf 66524816023593)) (node (lf 990910679573217476) (lf 1135007170112225334) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856946281) (lf 8560226073697495678984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1035923583015338118) (lf 3449251) (lf 1062963868517138492) (lf 1035923583015338118)) (node (lf 106115691405471) (lf 95665565057064) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 8855355999663247949896) (lf 8389369933) (lf 8389369933)) (node (lf 66528306045013) (lf 9445795893325266255886) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 34637904994347) (lf 1008913530592428078) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 8264961094718503436332) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1153037512211431432) (lf 16443580645) (lf 16443580645)) (node (lf 1153060609606910172) (lf 1062939679261163556) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634616894) (lf 8560145024297365651492) (lf 155653)) (node (lf 61026184060967) (lf 107214061682734) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 7527109346167288709164) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 122605076447246) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3195173) (lf 8781442906086034505770) (lf 11476787339)) (node (lf 131953275027628) (lf 116561319755860) (lf 131953275027628) (lf 131953275027628)) (node (lf 100948774286038799349235726) (lf 9298023799943902789678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 6789140484234552836104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14497022102) (lf 3408207) (lf 9002866888664269963312) (lf 14497022102)) (node (lf 12953526455) (lf 8855274911780210950174) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 8265006138411358617658) (lf 729111) (lf 729111)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 22542605918217) (lf 3375485) (lf 1071984262045827132) (lf 22542605918217)) (node (lf 105015911309471) (lf 100064014286888) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 9298086864632337252424) (lf 14832804045) (lf 14832804045)) (node (lf 16980549875) (lf 96761050169364) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1335435) (lf 70926889590881) (lf 9445831934216913190948) (lf 1335435)) (node (lf 131403519221931) (lf 900825489529700416) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035269) (lf 7600959372857044434988) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 122606955495466) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3309867) (lf 936842186350624810) (lf 96217938911371)) (node (lf 8929061901273685835922) (lf 138551552344184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1008901982096457774) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 8707610875103090622472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1802394) (lf 3375457) (lf 9445804919216218685488) (lf 1802394)) (node (lf 138001528610995) (lf 8855337962174994251806) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 1080966173204283450) (lf 2023575) (lf 2023575)) (node (lf 111225898279995991998988336) (lf 8781388847497343172622) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 57727649128457) (lf 878297595452440606) (lf 8781713133058793504830) (lf 57727649128457)) (node (lf 4362575929) (lf 954873077803057192) (lf 4362575929) (lf 4362575929)) (node (lf 141302345474257) (lf 8855446073854818779212) (lf 141302345474257) (lf 141302345474257)) (node (lf 66528440393833) (lf 6494001601647080685604) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221798021) (lf 1157563658807279808) (lf 801731997163995174) (lf 13221798021)) (node (lf 131404458745999) (lf 1135014321366990912) (lf 131404458745999) (lf 131404458745999)) (node (lf 7181279307) (lf 9298086849239174463532) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 116011227922492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663567) (lf 3277113) (lf 8707800044979138199594) (lf 663567)) (node (lf 65425170161703) (lf 86869874638878) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858317001) (lf 8265006136212335362102) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 8707655911099364409352) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352291) (lf 3342697) (lf 7674701319752812838968) (lf 352291)) (node (lf 11658900736126696767532) (lf 954849990474891294) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1007709) (lf 8855355995265201438784) (lf 1007709) (lf 1007709)) (node (lf 141303419347153) (lf 7231916388498450808846) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8633859947400709554314) (lf 89620801847326) (lf 9003074071839315427408) (lf 8633859947400709554314)) (node (lf 581699) (lf 116556286296104) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1135020364251758670) (lf 1925349) (lf 1925349)) (node (lf 8523833451) (lf 8707628904894762926116) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13356032135) (lf 3375377) (lf 9002866883166711824422) (lf 13356032135)) (node (lf 3288703017) (lf 1080976071694614604) (lf 3288703017) (lf 3288703017)) (node (lf 12249124504285802504260) (lf 7084369475098456277038) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7315742763) (lf 1044951125986181200) (lf 7315742763) (lf 7315742763))) (node (node (lf 151738241949700) (lf 3227973) (lf 7010591507102250238000) (lf 151738241949700)) (node (lf 135802505322663) (lf 7084333437505344225310) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 8855392018564662329398) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 1098953083654209544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 30239724216359) (lf 3482023) (lf 1044939574134423612) (lf 30239724216359)) (node (lf 69823216705591) (lf 927836086473162792) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 1008911877701107776) (lf 1728667) (lf 1728667)) (node (lf 16577896691) (lf 1098956382189092878) (lf 16577896691) (lf 16577896691))) (node (node (lf 130304007577771) (lf 13087211560) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 7600842279266732589100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 1135039055949430896) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672658288700) (lf 7010591500505180471332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 548883) (lf 2105473) (lf 8560172045895129923620) (lf 548883)) (node (lf 61026049810471) (lf 1080963977066709046) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 9297996777246626889772) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1004399484933111844) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1417355) (lf 3326245) (lf 9445534699940041080874) (lf 1417355)) (node (lf 1466419) (lf 1080987068958376032) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 900815591039369262) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824881924623630630988) (lf 7674584199774221926408) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1269787) (lf 3391829) (lf 8707746005082144538672) (lf 1269787)) (node (lf 1531963) (lf 7379562407478526738462) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 864793391492759610) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129856716849) (lf 9445795890026731372552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 57727649128487) (lf 3506557) (lf 1099008059235991612) (lf 57727649128487)) (node (lf 864796144299327646) (lf 102263037575208) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810637) (lf 9298167929425630068808) (lf 1810637) (lf 1810637)) (node (lf 16443547861) (lf 101159096746004) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 70926889394241) (lf 8560054953404329705510) (lf 1089541)) (node (lf 105015240155279) (lf 918841539252813888) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668971721) (lf 900814491527741484) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 122607358148656) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3211569) (lf 1098971775351881770) (lf 113810124955783)) (node (lf 16443187365) (lf 783713199668396062) (lf 16443187365) (lf 16443187365)) (node (lf 6510223439) (lf 9298239972726016966702) (lf 6510223439) (lf 6510223439)) (node (lf 132507057627309) (lf 765686707470549000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 105014032031887) (lf 3490145) (lf 1153019369732145202) (lf 105014032031887)) (node (lf 138001260109995) (lf 8265060166213724373022) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1135009369135480890) (lf 5973385289) (lf 5973385289)) (node (lf 141303419363565) (lf 747675607495917582) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 90067113590792198824411146) (lf 864777994168983582) (lf 8560226106682844512324) (lf 90067113590792198824411146)) (node (lf 4362543153) (lf 109959619084328) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942040) (lf 1080976068808933452) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926621024313) (lf 7010510435711887654948) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 8707691956389057855526) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 107215269642304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 954857687458938924) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 127557509644348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219401) (lf 3522875) (lf 8781695107665167712298) (lf 5436219401)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 864791192469504054) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 8560090965708674318344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1400995) (lf 3260781) (lf 8560226100085774745656) (lf 1400995)) (node (lf 35738356244535) (lf 1008893186003435550) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 7822347334334842257472) (lf 1007691) (lf 1007691)) (node (lf 141303419314353) (lf 9002803819577788989454) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 26941055131685) (lf 89620801896478) (lf 8781713156148537688168) (lf 26941055131685)) (node (lf 1613893) (lf 1135030259721961512) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1008922873220038740) (lf 1925351) (lf 1925351)) (node (lf 16980598971) (lf 6789194542823244169252) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4899282953) (lf 3195157) (lf 8707908129171172032550) (lf 4899282953)) (node (lf 7583703085) (lf 112161125810252) (lf 7583703085) (lf 7583703085)) (node (lf 14027432133) (lf 7084387489496965791790) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 1153049062921994344) (lf 16846266603) (lf 16846266603))) (node (node (lf 1302679) (lf 3211591) (lf 9002839867066505691184) (lf 1302679)) (node (lf 9076626847213796245654) (lf 9297942726354516951070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 8707718961494147710984) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88859811120682653817520134) (lf 3195253) (lf 1153025966801928252) (lf 88859811120682653817520134)) (node (lf 34638307647519) (lf 1135001672419213352) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 9298239982621621616704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9224480056519836713138) (lf 9002866869972572291086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879686309) (lf 1008900885470511148) (lf 11879686309) (lf 11879686309)) (node (lf 1630279) (lf 783720901215895596) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1004399483054063624) (lf 7852630117) (lf 7852630117)) (node (lf 141304224768237) (lf 8781478931584518651940) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 9445669804630327558180) (lf 1204357)) (node (lf 34637770711055) (lf 878307492936286266) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485861384) (lf 7600923344060025405484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 1062965521542905892) (lf 7047274567) (lf 7047274567))) (node (node (lf 1679533) (lf 3260711) (lf 7674674290458467172394) (lf 1679533)) (node (lf 11289920815357025861650) (lf 1135030259721961539) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297806) (lf 918829989548884014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623227781164) (lf 9445471630853560107016) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1269907) (lf 3408215) (lf 8781587024572645507120) (lf 1269907)) (node (lf 33539064422427) (lf 8265006123018195828766) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023641) (lf 918836586618650682) (lf 2023641) (lf 2023641)) (node (lf 70926084186193) (lf 78069352267790) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 31339370061861) (lf 3408255) (lf 8560172060188781084734) (lf 31339370061861)) (node (lf 35738356260921) (lf 954868679756480552) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 1135017065582624840) (lf 1040479) (lf 1040479)) (node (lf 8523817079) (lf 129749620326420) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483200005) (lf 70926084087873) (lf 6789194543922755797030) (lf 2483200005)) (node (lf 96218744414351) (lf 954870336271843392) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 8265060173910305767468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500754985) (lf 1062965522348212272) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927828394254614662) (lf 3227955) (lf 8707718980185845383210) (lf 927828394254614662)) (node (lf 16376021156) (lf 900806791724859422) (lf 16376021156) (lf 16376021156)) (node (lf 5436448841) (lf 1135002772065714222) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 8707628889501600137224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 999903581552427150) (lf 3195235) (lf 855785088431390776) (lf 999903581552427150)) (node (lf 1126004372998013082) (lf 918821193858514974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901705) (lf 8265042170506912530496) (lf 8120901705) (lf 8120901705)) (node (lf 132507192074449) (lf 7231889366900686536718) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 90068884532267569981440010) (lf 900827138461597726) (lf 9445777908613570691140) (lf 90068884532267569981440010)) (node (lf 141300197744817) (lf 112158239719464) (lf 141300197744817) (lf 141300197744817)) (node (lf 876645) (lf 1135019264740130892) (lf 876645) (lf 876645)) (node (lf 113643491687329514818043960) (lf 8781397866791225835556) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 936839987327369254) (lf 9597689991)) (node (lf 35737416622125) (lf 109964249989192) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 1008900882987483180) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 130856044576828) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1543675923) (lf 3244351) (lf 9003074050948594499626) (lf 1543675923)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 7600977392753112088630) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834702) (lf 8707691939896383438856) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10773096719422698307588) (lf 3211631) (lf 9445777902016500924472) (lf 10773096719422698307588)) (node (lf 35738356211759) (lf 9298239963929923944478) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 9298086860234290741312) (lf 1810643) (lf 1810643)) (node (lf 9445818464107210014896) (lf 9002839848374808018958) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 59926403964965) (lf 107215269134376) (lf 9445804950002544263272) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 131949851967528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1080987063925211232) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 7674638258362913259556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109960357789828) (lf 3326229) (lf 9445795906519405789222) (lf 109960357789828)) (node (lf 7583834161) (lf 1008919579315667022) (lf 7583834161) (lf 7583834161)) (node (lf 15906480325) (lf 9297996778346138517550) (lf 15906480325) (lf 15906480325)) (node (lf 16040943819) (lf 639585917903945736) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 3424585) (lf 936845484885508144) (lf 12282159251)) (node (lf 35737953558569) (lf 7527091324072197799966) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 1080963974583681078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317645164718) (lf 8707745983091911983112) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 127005338427527) (lf 3375481) (lf 1071964470836232252) (lf 127005338427527)) (node (lf 96111964126363120197550110) (lf 864786790262095912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8389402717) (lf 1135012667670364224) (lf 8389402717) (lf 8389402717)) (node (lf 68727329415253) (lf 8707800029585975410702) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1062946280693907620) (lf 918841538044854318) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503794375) (lf 7084369473998944649260) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 950373879711924232) (lf 7852564517) (lf 7852564517)) (node (lf 141304224653533) (lf 882795691481989156) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204359) (lf 70927023743073) (lf 8781713118765142343716) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 1008913531397734458) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 864785694508711980) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1004399485067329574) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301854223) (lf 3162411) (lf 9002839863767970807850) (lf 5301854223)) (node (lf 12550824083) (lf 131954482544752) (lf 12550824083) (lf 12550824083)) (node (lf 44535523156041) (lf 9298086850338686091310) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 747672308961034248) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671579275) (lf 3391835) (lf 9445777897618454413360) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 864777998329970718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 8855446063959214129210) (lf 1827015) (lf 1827015)) (node (lf 70926084153393) (lf 738668408241160206) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 57728185999397) (lf 3539327) (lf 8781587032269226901566) (lf 57728185999397)) (node (lf 35738356228145) (lf 1135012667535654952) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 9298086866831360507980) (lf 1826975) (lf 1826975)) (node (lf 8523800631) (lf 1062963868517138452) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 141303419248833) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 131403384971407) (lf 1080971125838446656) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 918828890439909420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 1153044111965552688) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 122889) (lf 3424567) (lf 8560172049193664806954) (lf 122889)) (node (lf 34638441930791) (lf 1008893184392364062) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 9297996782744185028662) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 792708305234821128) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6510092319) (lf 3211625) (lf 1062950674377441336) (lf 6510092319)) (node (lf 68723839311931) (lf 9298086841542593069086) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 900825487046672448) (lf 15101272265) (lf 15101272265)) (node (lf 132507191877809) (lf 9445498655749859262478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102816082649227) (lf 1008895937332641822) (lf 8707908152260916215888) (lf 102816082649227)) (node (lf 140750441922744) (lf 1080977167783411752) (lf 140750441922744) (lf 140750441922744)) (node (lf 942187) (lf 9298167932724164952142) (lf 942187) (lf 942187)) (node (lf 8523849851) (lf 765702100633337892) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 1098969576328626214) (lf 10134610055)) (node (lf 62125695688745) (lf 954875282128011340) (lf 62125695688745) (lf 62125695688745)) (node (lf 100344827939109294114947140) (lf 1135001672419835948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 140751649374268) (lf 1925227) (lf 1925227))) (node (node (lf 945853788618670227) (lf 3522881) (lf 801737494722134064) (lf 945853788618670227)) (node (lf 105015642841239) (lf 9297933719155262193694) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898670284) (lf 8265069186607118663734) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110621361578709332299202606) (lf 936823494652952584) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10773348923200854310916) (lf 3342703) (lf 9445804923614265196600) (lf 10773348923200854310916)) (node (lf 69823350956079) (lf 1134993975972691998) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 954868682172563520) (lf 2056415) (lf 2056415)) (node (lf 9445818463007429755056) (lf 936826793187835918) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 59927477755949) (lf 123156241842216) (lf 9445831974898843418734) (lf 59927477755949)) (node (lf 112713432342661) (lf 6715398563727063498796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 123153759010912) (lf 1990819) (lf 1990819)) (node (lf 70926889492541) (lf 9002803831672416895012) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1269899) (lf 3473695) (lf 7231916403891613597738) (lf 1269899)) (node (lf 132504104607919) (lf 113262784921678) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806735) (lf 7822284274044454305838) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 1152996279987634184) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12416376969) (lf 3391821) (lf 1098975073886765104) (lf 12416376969)) (node (lf 1405158271937331240) (lf 9297978755151535980574) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1098999269854716114) (lf 7379562422871689527354) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084202605) (lf 8707800026287440527368) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1035927981061849222) (lf 3473785) (lf 1071971067906097212) (lf 1035927981061849222)) (node (lf 106115691372719) (lf 1135002771930857512) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 918844283200045128) (lf 15101305045) (lf 15101305045)) (node (lf 13724936103172250681444) (lf 9445831922122285285390) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26941189349391) (lf 1080971124630487086) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 819749698234925100) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1153044109281198088) (lf 15638241477) (lf 15638241477)) (node (lf 1139548161054703836) (lf 1071946878650122276) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 90119) (lf 115457138711704186097745982) (lf 8707718976887310499876) (lf 90119)) (node (lf 61026184060943) (lf 864791194952532022) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 7600896322462261133356) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1004393987374891044) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3227941) (lf 9002803834970951778346) (lf 13624270987)) (node (lf 1080969475564880044) (lf 1135023667417153620) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465358) (lf 864786794422992942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 738665109706276872) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118759605059720) (lf 3440975) (lf 9445588746434104508464) (lf 118759605059720)) (node (lf 1515703) (lf 837756400163045406) (lf 1515703) (lf 1515703)) (node (lf 974919) (lf 8855301948771138011194) (lf 974919) (lf 974919)) (node (lf 62129856913457) (lf 9445777875628221857800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 57727112241189) (lf 3391869) (lf 1099005860212703292) (lf 57727112241189)) (node (lf 105015911243935) (lf 864793387331960872) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353237) (lf 8265096218100487585864) (lf 16980353237) (lf 16980353237)) (node (lf 16443662549) (lf 855780690384781332) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 70926889590849) (lf 6494019617145101828134) (lf 1597579)) (node (lf 105015240155303) (lf 900827140743299136) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 950360688256548912) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3326251) (lf 1044928579018129450) (lf 113810124955787)) (node (lf 12416606373) (lf 13087260792) (lf 12416606373) (lf 12416606373)) (node (lf 62127843434569) (lf 9298167915131978907694) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 9445480638052814864392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302559) (lf 3408225) (lf 9445831940813982957616) (lf 1302559)) (node (lf 105015911211163) (lf 900806794946347038) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 1080966173606936634) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 111225898279995991730552880) (lf 9445471634152094990350) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 57728185999369) (lf 819744752982736926) (lf 9003074061943710777406) (lf 57728185999369)) (node (lf 4362575921) (lf 1008916274136809512) (lf 4362575921) (lf 4362575921)) (node (lf 141302345441489) (lf 1008918474770874444) (lf 141302345441489) (lf 141302345441489)) (node (lf 70926621122665) (lf 6567788577942053109796) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1105927) (lf 141303352131776) (lf 8560090982201348735014) (lf 1105927)) (node (lf 7010555477762724118670) (lf 105561572507683) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5167996939) (lf 8265096202707324796972) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 116011630624828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219407) (lf 3309881) (lf 8781587021274110623786) (lf 5436219407)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 8855301946572114755638) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929839) (lf 9445525674049088651272) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 417827) (lf 3178861) (lf 8707718987882426777656) (lf 417827)) (node (lf 1423205656064114732) (lf 9298113863140357341214) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 918839885153534016) (lf 680011) (lf 680011)) (node (lf 141303419347121) (lf 7674638246268285353998) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8633913990596238000266) (lf 107212987891742) (lf 9445795929609149972560) (lf 8633913990596238000266)) (node (lf 1614019) (lf 116556688949288) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8855446078252865290324) (lf 1990885) (lf 1990885)) (node (lf 8523833403) (lf 8781415881189735350308) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 8560226090190170095654) (lf 7305658333200028598407)) (node (lf 62125695672361) (lf 1080976073842098252) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432139) (lf 8264961095818015064110) (lf 14027432139) (lf 14027432139)) (node (lf 7449960491) (lf 1153035862406750288) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 3260741) (lf 7231952435987167510576) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 954863185017077814) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 1152996279987961864) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88858040197222780681601030) (lf 3506545) (lf 1062953972912341052) (lf 88858040197222780681601030)) (node (lf 34638576082975) (lf 1008900880973791272) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 9298167925027583557696) (lf 2056395) (lf 2056395)) (node (lf 16443662515) (lf 1152999578522845198) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611234469) (lf 10939777064) (lf 11611234469) (lf 11611234469)) (node (lf 8412634141899923931268) (lf 7822203208151649861676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 138546921832568) (lf 7852597349) (lf 7852597349)) (node (lf 114852675792889672121417788) (lf 7674674287159932289060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841401) (lf 9445615761434799013924) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 1080971125167358006) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485877828) (lf 837764097147093036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 116009483075620) (lf 1892455) (lf 1892455))) (node (node (lf 1679499) (lf 3162407) (lf 828755793951522858) (lf 1679499)) (node (lf 11289668611578869858322) (lf 123158389522528) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967695) (lf 9298059828740921819182) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 8560027915313891016712) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080595987) (lf 3473749) (lf 9445615768031868780592) (lf 2080595987)) (node (lf 34638710399027) (lf 7527136360068471586846) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 8265042167208377647162) (lf 1777875) (lf 1777875)) (node (lf 70926084186217) (lf 9445831918823750402056) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 31338833174537) (lf 3539325) (lf 1153051255569743932) (lf 31338833174537)) (node (lf 864796144299262110) (lf 900825483422728232) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2072797) (lf 1008916276150272072) (lf 2072797) (lf 2072797)) (node (lf 1135041812513980628) (lf 104457765879828) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409359877) (lf 70926621089889) (lf 8707628905994274553894) (lf 1409359877)) (node (lf 131404458762415) (lf 927847087293972544) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013001) (lf 9298059827641410191404) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 950373882396278832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198697607) (lf 3326257) (lf 1153014971685634090) (lf 113811198697607)) (node (lf 12349489316) (lf 819741997224230942) (lf 12349489316) (lf 12349489316)) (node (lf 7583965263) (lf 1080959576537169966) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590605) (lf 7231889363602151653384) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 999886538786652302) (lf 3514795) (lf 8707718984583891894322) (lf 999886538786652302)) (node (lf 855786745484361882) (lf 8855355976573503766558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 7527172407557188288576) (lf 8120901717) (lf 8120901717)) (node (lf 132507192107217) (lf 7674593210272011567118) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 90068884532267570048622626) (lf 864780749256523806) (lf 8707800059272789360708) (lf 90068884532267570048622626)) (node (lf 96718788228421268288241712) (lf 927853678659469352) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942032) (lf 9298239989218691383372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 113643749955258445950943320) (lf 7674593222366639472676) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 9445561719338782097446) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 954873085252239432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772278987) (lf 8855446056262632734764) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 127558314950716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663601) (lf 3178813) (lf 9003056036550084984874) (lf 663601)) (node (lf 135802102669491) (lf 7379472335485979164702) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353743) (lf 8265042165009354391606) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574767) (lf 828737102253850632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1466531) (lf 3309933) (lf 8707800052675719594040) (lf 1466531)) (node (lf 35738356244527) (lf 9298167906335885885470) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 8265069192104676802624) (lf 1007643) (lf 1007643)) (node (lf 132506789224625) (lf 828740400788733966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33538393350187) (lf 107212987940894) (lf 9003074085033454960744) (lf 33538393350187)) (node (lf 46734412161093) (lf 123153758814248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1080980466855444564) (lf 1990887) (lf 1990887)) (node (lf 16846315707) (lf 792723698397610020) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152082650513412) (lf 3227925) (lf 9445777892120896274470) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 112163273293900) (lf 4362477609) (lf 4362477609)) (node (lf 14832771277) (lf 7822257252446690033710) (lf 14832771277) (lf 14832771277)) (node (lf 15906726091) (lf 1099008066416705644) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237127) (lf 3293511) (lf 9445561724836340236336) (lf 1237127)) (node (lf 9076653869361651826838) (lf 783713205037154334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 1008906380545622070) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 9445588724443871952904) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88859811120685952352403462) (lf 3277173) (lf 936856480001851452) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 94566456066088) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 1080969472141819968) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 7674728318260832927758) (lf 2007157) (lf 2007157))) (node (node (lf 130304007577765) (lf 1008913530458210348) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302198343) (lf 9297942734051098345516) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 116007604027400) (lf 7315693637) (lf 7315693637)) (node (lf 139105067245805) (lf 9002839860469435924516) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335429) (lf 70927023808625) (lf 8707908128071660404772) (lf 1335429)) (node (lf 61027123585063) (lf 900827140340645946) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614661) (lf 7822284272944942678060) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1062972118612672548) (lf 7047274535) (lf 7047274535))) (node (node (lf 112161729888388) (lf 3309863) (lf 8560118005998136262698) (lf 112161729888388)) (node (lf 12550856883) (lf 1135030264486920288) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125265038) (lf 9298077843139431333934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 6272640657369000624136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269899) (lf 3424599) (lf 9445669811227397324848) (lf 1269899)) (node (lf 67624059232299) (lf 8855301933377975222302) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777815) (lf 918836587021303866) (lf 1777815) (lf 1777815)) (node (lf 70926084186161) (lf 6125057700878335901710) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26940786647049) (lf 3441023) (lf 9445615775728450175038) (lf 26940786647049)) (node (lf 35738356260913) (lf 1008911876090232872) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 1135017065716875336) (lf 778271) (lf 778271)) (node (lf 8121147495) (lf 140746078781460) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630683653) (lf 141304224686305) (lf 792724797909237798) (lf 4630683653)) (node (lf 131403384971431) (lf 1008911880586788928) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 8855355984270085161004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 1062972119417978928) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927837190347636870) (lf 3277107) (lf 9002866885365735079978) (lf 927837190347636870)) (node (lf 16376070308) (lf 918821190502776862) (lf 16376070308) (lf 16376070308)) (node (lf 62128917192781) (lf 7084387493895012302902) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 9002776794681489833992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8191210140077751713934) (lf 3228003) (lf 882806686598266936) (lf 8191210140077751713934)) (node (lf 1126002723126591642) (lf 8265069173412979130398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272277) (lf 8855337980866691924032) (lf 15101272277) (lf 15101272277)) (node (lf 132507192074417) (lf 7674611224670521081870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102816082665643) (lf 918841536971112478) (lf 9445795923012080205892) (lf 102816082665643)) (node (lf 141300197695665) (lf 1135019264605519912) (lf 141300197695665) (lf 141300197695665)) (node (lf 942181) (lf 8265096221399022469198) (lf 942181) (lf 942181)) (node (lf 113643749955258445145505848) (lf 9445480653445977653284) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1044926379994873894) (lf 10134560903)) (node (lf 3288719405) (lf 1135017070347386952) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 1080958476622889004) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 130856849883196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 3277119) (lf 9445795908718429044778) (lf 1812111379)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 8265060179407863906358) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567834670) (lf 9445561702846107680776) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10773348923201055662114) (lf 3244399) (lf 8781713129760258621496) (lf 10773348923201055662114)) (node (lf 35738356211743) (lf 1080950780444147742) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 927847084810944576) (lf 1810635) (lf 1810635)) (node (lf 8892402629997261095088) (lf 9445561706144642564110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 59927477723179) (lf 109962102112296) (lf 9445831971600308535400) (lf 59927477723179)) (node (lf 97926681115943859833552900) (lf 138546787581992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 68727732084845) (lf 8560081973902582349860) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1138699) (lf 3359007) (lf 6789194546121779052586) (lf 1138699)) (node (lf 91882494649641645491191848) (lf 1080977173353726030) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15906611405) (lf 837765196658720814) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546503) (lf 3457353) (lf 1044931877553012784) (lf 10671546503)) (node (lf 66524816023607) (lf 8264961087021922041886) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 1135007169977974838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1076488969238724782) (lf 9002893888271801679880) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 819750800901554310) (lf 3408249) (lf 1153029265336860732) (lf 819750800901554310)) (node (lf 106115691405495) (lf 918829986595848232) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 7600977402648716738632) (lf 6241820749) (lf 6241820749)) (node (lf 68727597867109) (lf 8781587005880947834894) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1433647) (lf 954870335063883822) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 7379517379178834346028) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 936823495659749384) (lf 6778560549) (lf 6778560549)) (node (lf 1153060609606975724) (lf 936838887815741476) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1335431) (lf 70927023743041) (lf 9003074047650059616292) (lf 1335431)) (node (lf 97318524510375) (lf 1080966176089964602) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 9298023798844391161900) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 116009617293350) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3195179) (lf 9445561721537805353002) (lf 5301985295)) (node (lf 16308986035) (lf 1135039060579942512) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412365) (lf 927837189206294574) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 7010510420318724866056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12550660251) (lf 3440987) (lf 8781713125362212110384) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 7527172388865490616350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826967) (lf 1008908579166224442) (lf 1826967) (lf 1826967)) (node (lf 62129454063665) (lf 7010501416418004992014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 57727112224777) (lf 107212987236382) (lf 9445669818923978719294) (lf 57727112224777)) (node (lf 4362592313) (lf 105561572507688) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 927853681880711244) (lf 1843297) (lf 1843297)) (node (lf 16577880247) (lf 1153051255569743892) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 141304157569248) (lf 8707655927592038826022) (lf 13221568645)) (node (lf 105015105872015) (lf 105564055994432) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 7822347323339725979692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 116010825252920) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288457225) (lf 3506487) (lf 8707746001783609655338) (lf 3288457225)) (node (lf 34638307680295) (lf 1080950779504033822) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223433) (lf 837769594705231926) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 7231916385199915925512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 794689) (lf 3228009) (lf 1071957873766400056) (lf 794689)) (node (lf 68723570860077) (lf 927828393113272350) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843417) (lf 7600977398250670227520) (lf 1843417) (lf 1843417)) (node (lf 141303419347177) (lf 6789194530728616263694) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 129205167055019) (lf 1008913529518686238) (lf 8781695128555888640080) (lf 129205167055019)) (node (lf 140750441922736) (lf 113257751363624) (lf 140750441922736) (lf 140750441922736)) (node (lf 876611) (lf 1008919574685155406) (lf 876611) (lf 876611)) (node (lf 8389615731) (lf 7010528450110397169700) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 1153012772662378534) (lf 11208351879)) (node (lf 4362477615) (lf 954875284275494988) (lf 4362477615) (lf 4362477615)) (node (lf 12249052440094493458500) (lf 94566456688684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449976939) (lf 140746079068220) (lf 7449976939) (lf 7449976939))) (node (node (lf 151734014066692) (lf 3547567) (lf 7010564485504485965872) (lf 151734014066692)) (node (lf 135802505322675) (lf 774706005782396958) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898670280) (lf 8855364996966898057270) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110621361574202983892762670) (lf 1044909887320457224) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 15369347237) (lf 3375473) (lf 9445831945212029468728) (lf 15369347237)) (node (lf 69823350956063) (lf 819749693805658152) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 9298113881832055013440) (lf 1826971) (lf 1826971)) (node (lf 1990771) (lf 1044913185855340558) (lf 1990771) (lf 1990771))) (node (node (lf 59927477723173) (lf 123158389325864) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111478853765) (lf 6862972516317008347180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1135030259856408672) (lf 1597603) (lf 1597603)) (node (lf 68727329366077) (lf 9445525689442251440164) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1400971) (lf 3490079) (lf 7674638261661448142890) (lf 1400971)) (node (lf 132504104607917) (lf 1008922875703066708) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197556239) (lf 8265006131814288850990) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 14564139145) (lf 3457357) (lf 1153018270220517424) (lf 14564139145)) (node (lf 11511308769138242404392) (lf 819742002056183838) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098999269653364932) (lf 7527136375461634375738) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946257) (lf 8781587002582412951560) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8486322024707295297670) (lf 3506553) (lf 1098992666072973372) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 95665967710248) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 9298077857433082495048) (lf 15101305037) (lf 15101305037)) (node (lf 13724918087124272316500) (lf 1153011673150554132) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 61026184060971) (lf 107214061633582) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 9297978762848117375020) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 950356287928270862) (lf 15638241445) (lf 15638241445)) (node (lf 1153060609204256988) (lf 1098968476816998436) (lf 1153060609204256988) (lf 1153060609204256988)))))))
set_option maxRecDepth 524288 in
private def p38087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c45642bb8c12052493389511d6205141418ec11dba0aec1ca889d055a213476888cf07460d0a15dceb106260aea4a8ceb105063b0491681fd12a2017c73b49519d620a0c760814903ee48b40ff817b0c523bfa42dc85b12a149de4c0888ea4eb187c32943a98df21cb41d48276a49f214c449496d8cca06ba461c6f90ddd21ce35b88518cda19bc2b6439583960e52425c66b0ddd1e0e13b888f130222aa1d4c3a91e050e560d7866503e63bf2180c8911306227a141c1ed05060c04774822702920e549334301850621444b68300872b39ec3048f0103da0a0c92685ff087221cc9278ed11df61eac2f185c324b63ac44288ef1006e0f0c0a4817902f6011c02f8e7700f21e0c4618ee905b63b2c06c8761001e1dfc1ca884a8f070ae473d86091e0207b4141924d0bfe10e4439924f1da23bec3d585e310a20c0477482db0f05496e0a4821f24d205842e185c524b521460f68149028a051c7588ecb043e49a40b085c30b8a05e414b8850a4d30044009817b0b9a07124b6c1ed02920c344618eb1043e21440e085c500260582461c3111db9214610f81c2860307b49268ef1118e3c049278ed1029201040b085ff0c0a3bec77e87ab24d20c0476e47839d961d84939877f11620e564c0896a860339ec27985f31da20e543ef878312da21444618300a4d3181477e85c3118e3c0414181ed249e3b440a482b902fa05e402f81f7043e39dc7588edd00f2075c1ca87df24d20d12939c0d9051d490e1048eb103ee085c10a9242a4e318243235269835a498c467526582920582141c2831e02231e30481ed0c8f052493342bb85563b2a141cea103da052414182bb24d23bea15dc1ed249e3b4415e8ee91dba050c30b819105761f543ef87db1dfa3c0c30283b50e8e1ae432e866b0ce23bfc758820d0c8e39dc03c923b1122214444f81b5067e06c2323c22d050d0aee0f6924f1da21eac2f38e7b0322185c15d864707fe21cc3c1896f10aa239c321876f118e49bc9328ef0a4df0f1c022860b07cd499673d83ff10e607b49278ed10f561dbc6fa83cd24ca07b49278ed103222f12463ce7b08aa231c77883c3006e0f5a463c1ed249e3b4415e8ee91bea0f1c022860b07d2161427e8537118e11d477e48c78df21c3c78183b5108d21ce27684f31de20bfe1e380450c160fa215dc1ed249e3b443d585e7057a3ba415d8ecb1cf6052449e8851129225b43c1877d09da13cc2de8ef1078e011430583eb08aa3b7423a8efd0d261a340eb86fb1d623bfc03f832104421bca141cea11cf607b49278ed1249a3bc41e185f3006e13cc9368efb0f56185c0c8926f0f061f54141888f109a238449d83d70c86115437c86850d7a3bf2141ced10322185c0a18e7b02d210fc0fb800905061be4321893d10a221b407042839cf63b44141839305fe231c070885790ae21ca937c1910c2e050c4b5896d109a214444788c3127a05a417f864303ee0e4c37c8282a4db07b4935c14924d317fc933c04102c149962c484fea4c7260444e42bb828639ec0f6924f1da203643b082bb052622c442688e112d6493477883c30be600dc279877f07aa1eac3d483ff1df63c0c930c74d0cb1497e44889831165497629d8108a4b705ec00d81c4a4b3145c17752578a7249562c484fca4a725cc472524f82924934778924f002600b473d82a7055a3b2c7808edd028e03643b084f301c621ac42688b1052a0c34189830f1d623ba4928c2210381493e9268ef10292058415382ad0b8a178c3028e7b1d963c0476e8efd01b213cc0a387610fbe1e044b5884d11620a541868313061e3ac47748221038549360a480450c160582925c973110d49262f8803502b9491e33d808b038d491642989370b81490e73b8eff010a490633b81c4a47f1a4491ec89d1302251a360c57d0a6e16aa35ec6bd0b8a1b0291dc145009a082c0b54877932621da05dc50d10f625ec48b40b98172006c05d4d8396a602746e04d77a47635dc6bd84a31b0535de25d84af1aed48ee26084b50952366a91cc04b0c2e05aa77bc3c300720f5c1e98ef7080a13cc73d4ef79e02101477b523797a62f443bc8bc2a46b144428781172467022c2b652318ece17ec3c7522ba4562ad4593863b164948be4be88f792ca23da916cea11d8207e4758522ba4562b0431c8abea45718f431f8b528cb71d2c32cc65b0b861962914c7510511489e0c681811d1d4896089812ea3ff166c8ff52238852106429352218cee1bc290fc321054a17540e4521d8cf2071290dd2130dd9486619b92178fa21f3c2f051f7a3ee04dc90ac11d005510fe30b816c887310fc2898438a42719d4339856ca423045408b802aa41f1504084520d924e192e4c4890c8c93192c2d98648a417262449352098886117a903c451093148162cd83f30892131424952038f9a48060db8334a3ff0fcc24b51fd8f9a1ff237ac44908f11bce33b81c886631bd42e686f2821707040e281190cf219ec2b641018216145c080432f866215ac19751fb8cca1a3a8fcc6110cce1b628fbc0f3023604da8fac24302fd47ce2fd86508d5f1a7435785e08d631a7c35885e0a3e3047c09851ef8e0a1bfc8c151eba3d604fc8f6c139169947ae58c813b1ac947a60898130a3cf15cc25c845ea3cb3bfc77e87011d81478e03e80810ad947860a28211062206ba8efc14102b1) (ReplayFast.packedGroup 6 0x6fc44188870bc226044b985f9113a23441a28efc875305040e68079035a22844b9888702b90806760820107520c3491681f7119e3ac427891f500063a3431486251dfe3bec2f58df6919f3b0410083a9245a07dc0018e8d046e08cc77f8ee91dba076446786f923ca1c1c77d8b698bf22da2916c2cd029e13c40bb4df780063a340a081cd03fe199c6fb81ae89e30c340018e8d00be39dc76e84f11106221c4c08973113a23449168eb103fa01e4948522d80063a340ec929a9bef22844b9888702ad0ea610082cd029e0ea46fb85cf02f137de0a782cd054a00740bb47ff829e17342ea817f003a0a921d4cec1040237dc16683a9029e4a34933801d00be0a9473b85c70baa3b7494b84f11106260444e87ff1d6208cc9168ee924fa233a946cec1040237dc16683a9029e000c74681410b9a18a431292971dfe3bec91687070bd63ac40ab8edd119e220c7748981047e227473b87ff80f21ffa933c201059a053c0be51f59dba000c74681cd059a053c2788883130222743ff80791cee47d411f8eff1dd2478633391e0a45b3bec7608201059a0ea40018e8d046e08cc77f8ee90e0e3b740ec88cf89e20e5c44288cf04ed37de16683a9029e006c0118077054a173c76e817f09e2220c4c0889d0ffe01fc75847ff80063a340ec814103624a4433383110ffe3bfa1d4c14f03ee0ea46f9c01b004605fc2e782a4875307dc0a783a902fe007402f82a51cee17540fe928e875307dc2e6862903923bfc0ff8eb084033b040a78ea1075207dc101922d040a080473b8eff1dd2021433b832103910ea676083a91302220c76e84f180063a340ec84f105523c02461c0031d1a22ee01a8e7a89e305042fa815687533a8476082f3051a053c0018e8d0282223c44e88c3055239ec76e8f01006a07640aa8885110e260c4b988ad12964a349338eb1253a0c5c18883151dd24a6427887d50fb63c0c1d48eff0c32199c94043a98766000c74681d907522102278c0031d1a050401a81551112256c4b785f51bee37cc95181b10b7216f4334816902d61df43c080510f3213c416385511176262448e52a380063a342fa8141000e05ac2dd86170f023bec27985f91de2010c1ca529980063a342fa8ec103b2050477e87df0cca47ec95181b10e2e01e47818e7707664a62933c0031d1a05047608edd03b200d40aa888712e6252c2fa92a50cee19c493392a2a54b3b740018e8d02823b040ec803502aa221c4b988d1129617d403f81c7039207ac77e87df254608ec774839706914a8e77e8eff23ca4a8632f868ea51b000c74681411d82076473d803502aa221c4b988d11d420c3494e929b1d61230e44e888f00063a340a082b9251a0b2c0b3860f0b6616e430c8ee90002001c0268eff1cee4a840ac81b1110a3ac44c18677047a22b476e8397118609da950c0031d1a4a7e0ec8edca53b227444781af035a16e4003816aa5370c341908ee9072e0d0a1a2c30d00063a340a0896d1d620c847748edd072e1f7c1a25299848a0e2a94bc0031d1a072c0e681c71d614a564438973252723441a15291828207340d6528f83923ac2946c0031d1a050415c82cd1d4206040b4528b8a72149a944c72b0ca94a1e0a085eb02b94a16032817c927f25cc49f52838cd61ae2091c123024200aa940c145111e22740b58007036149fe2c587f8a4f72284927923aa4e3199c77f52678fbe3bf2768c121066525c630286b890df21bc4b5c97311a125460a181f702d205ac15f804d1dd208e473b48538cf215b2426c973129517b60618e76872b13b42798ef105770f1c23a83ea85070f0c2f984f307ad000e0a480030396499c00182831d82181477e81dd1db9000e020800282c32604458400380063b4476e82bb1e020a0c76081491cf60e5477e87df0bda3c0c3fb8717054e3b2c0a3876101b2214c42688b1052a0c4c75881610bfe057c3ae8c588bdb0aec78080031da217b43b089508bdb000c76885ed12a30a9c76545ed872a0aec7808edd1dfa1f7c2f68e7b00063b441418ec1028e0364429884d11620a54149830d06260c3c15c8eb11dd20ecc4a885ff0c163bec7788713078649c477f823b0715254676e8e7b01b2051c429884d11620a541898eb1029205860f3816090af1e04071885712e1214e15d8f011dba0e5477e87df0bda39ec4a3896b0f0213b42798ef1078e182c1f5845510a50e5673d80031da23b7415d8f01029218140b081e9054e3ac44a88ecb028a0c4c3b080d9052a0e5445a8973114149c632f86110d1e17044a3898112651ffe1208ee88fef1fdc2ac87fe96d31894329494d80c2149a42ac3c707d5214e15d8f011dba3bf43ef85ed05063b0493d86948747187c32a40039cf60a0c7608edd074601045b481f305763c0477e87df02be17b40f38eb10cca000c27684f31de20f1c1f584550d26253442a88d30691000e1418ec11dba0e8c0208b6903e60aec7808efd0fbe057c2f681e71d6219940a2895124e2068c0c48efb1d4249fc347894712962134429889d10de06c4001800b01c149fe312927d8df2194a938c2bb1e023b7477e87df0bda19941418ec124e249ee37c871323ca49d477d52718d1e09dc467894896d30a0c7608edd07460aec780814902c217fc3028efb1dfa1c4c0d187df16d22d845b688390eb90aee15d81e724e149e602f817a919f)) (q (ReplayFast.packedGroup 6 0x7dc0168ecb00063a3421f8983113e22cc2788eb111aa23a61878edc91ab00b476586931dd2087c75082bf00063a340a088bba4e639ea278c141063207544b6443f91263bf43498ee903ee255421f8f0310021bf436b443f912210fc77d874d0bf6224c77e86931dd207dc0168ecb00063a340a086530c4a3a8415f816f0002013473b82231d6207542788edc887f000c7468edd117610fa449c8c311263bec21f8edc82b705040ad443f8d263ba40168ecb00063a340a084f103a63ac4111821f1cee3a8402682bf030e10fc8fa815a9127230c3498ee903ee00b476580031d1a05043a18edd061e13c40e98eb10446087c73b8ea1009a0afc0b7889312e623540e588e9051513c60168ecb00063a343498ee9061e07dc0a0815d11062604447889d035e4a9c7588ea104460afc2788e7692a305bc00381b48d27000c74689511d621a4c940495192a2000c746822104663b040c08ea0a50325440018e8d02824a044b988a1255a3b040c08ea1048208fc94d5281a502221c94752b380063a340a092491cf54a3e0018e8d0282230c0ae5281916a00b476580031d1a05042db8e7b01b20a541898edc92a3000c746814112a23a841138233048208fc7608eb11dfe39dc0e69299114225cc443928c92a33b744a88eb100063a340e989511d62000c746928d251e220c73b8981048a4a0477f4951805a3b2c0018e8d044208ec7608eff0c322544447898111064a7c94652b18ce201fc0f581c6a55f02242b6525180fe4942956c22f24e24ab26f9c14f1be54ab60018e8d028207dc11681b100f239da955c011012d4aa631487310ddd23a61c988e8a54f07dc10f8df71d6125ae4b58886a54b149408352a38e862da2460c141118223144c0895b111e22240b481670b6600040ad402d805a0402950c14f05b618941138178a53b18843b482df0f454a063339280a5373bfc73b92998cce084c03c81b0a52f08a43129278a51b000c746814125194a3e026820b02824a3c0b585b30b72055c1009286a51f050444788911302260c441889f02ae16d4943528d91860552469c95b11a54a1e03c820b03614a06106861925013bde2be84fc868b0b84293402d868a0a5c016439b810a0e6a6fcc58f0ff137de0018e8d03a605048f081ad1dfe01e41188e769beb16e40b748e982520dd2016c0031d1a00b477e88e903be3b72474c02d1dfa000c74682a91e0217d41a2830d02823b743ef88c31bed08069318882805b0d141008119005908061a2820100063a340a0866d065a1f341928edd1d623ba415481d31cf63c0401a85f502ba220c44589811246227447491e11dfe1cc40f880031d1a3c042fa86b90d7a180c2fc84551de23bdc77d402d9bea37e44b7802ca487248c474439b84460712016c20103e2053c0168671073601fc0e2439b868a3b7433883210402000c746814103ee087c11282231d423bfc73b8619009a0e6c35d85e30c0617e47788efb0072061c0ad816b23eb49dc441439b9dfe3ba40018e8d0e861d1c13e8efb1e06061c1cd8801173d00b60018e8d1d6200b4349c1d31db900b68fa802d00223ac41a2830d0402053c19a83b10d26490c4418981113a0a1c0018e8d028207dc1179271035d490e9218efb24fb17e435d92678b9a194a349c0031d1a05043a187311df63bfc92186671106260444e81af03ee083434951f5812e01dc7588345061a08040018e8d02823b740e991f50d7a1d0c3988efb1dfe199c0d988a112e6221c45d924380064a1c746522d828205728fac0971bea37e42c791e2a3cb163c2b64df782ba221c4b988d1068d25be23584770ad9233e0c38ea08d2705dc75043eb88d215b21cac8010dad0d16100814f00063a3476e834503a6077c7588efd00fe19c43af434580063a341548f010bea39ec01a8edd0402053c0a0815d11062604447889d068a0e5415282b905960b347748ea107d63ac40f1807f0ebe0704921867704463bfc73b861909e301340b743eb84120c440d781ad0b72001c0b7439580063a340a085f5006a0574444895b10e2053c06980db0532038c0148015004637d46fc84ed09e63bc41f583951d610fae0f1875f248e171433c83eb08e615b21cac4f31de2000c74681410bea00d40ae888712e623444a583950bfa180c77d8efd0fbe0d1c1a484f106220e4c77f8ee9045e0e2a1cac4f31de213b4014801500063a342fa83eb072a115477e87df0cca1a4a3c0c3b1045a0a223bec1f10d711d7e0f181c689e31bec9504345840239ec76e82a91e0213c40018e8d028217d401a815d110e25cc4a5888912b625bc1a282a10ed61d7c2ed85c710e2053c6fa8df90efa1e0427684f31de2010c1f483eb0a8211cc21e91e30eff0fdc015477d80063a3401a877901c913c63af85d50b8e000c74681410bea00d40ae888912b625bc3be877f0faa1f6c3ef84f31e063bf4778874708ea1ada1a2c5cf0b8e194c0018e8d0bea1be439b87431dfe3bf43ef92a08403053c0018e8d028237d46fc8ec1040206040cc8ea11df60b34312817d003600740318345054a0aa42e385d50ed239ec7809297006a17d40ae888b0cae248c1ff922311d23bc41d4c3c309e60f521a2cec100063a3410081811d420b340a781991df618940be805f1cee00840bc81f702820c3414f82a91cf63b7478080350bea0ea40ec8eb102ba) (q (ReplayFast.packedGroup 6 0x3b2e271877909ed2db631c8726912716744494b678a7e2d8607883070209243614b8307056521fe43f80f1121a2d9c29f8b6d16c20c240824b6d96da3b2a750c64b12ed24365b6890c96df0bcc0824b6da56621fc9448ea096d71e543074b6589ca495a5afc541020923264c488c89557138c1e784f492a31ef4458487f96d62d9c2c1859916be254455580e90b2e4b245b692bb256a14fc2d58b6f0f7a0dc4458899b125e21fc967810d022e04ac04e8b65098e0c2c08092d18076025a967cb6b126e2d9a45cc99311712dae486895196de4acc9648b6d0aea2dac29987bd0b2a167495d8b5f0f3203b48f4834b100a26444c9892512a2168a966c58902494b2695a92c916ce4b2e2cc853f25214b26961890ca58f0e44962c119256d4b0e2c792c18226049295fc8c312e9244e4c989130a194aee95d8b67257b16644068583253d4aee5b5881916dd4956272925489fb14ec27e52b98b32135c29e85a891bb237c46e52b78b1e049295acb611d963a84959d2a716cd4ab64cc890992ca2422953c113126d4a7e29f85aca5370c2c080529586160f02948c83b0b0216b2947c5350c721eda456d21711594a361bb83b8a513044c4ac52858a6212f42d1528189d215b2456c38306660cd415188aca4e7189432a5271a3c600aa92fc525020949062838412a41716741bd91f09e03161c27e4ef789ca3bda440c8df11013bfe16388bd92f622f277ec68523b53bc62c78ee98f9a1fe2765c13915553a8609f8b609cf7084c87d4e7789ca13f26fbc5f90d7124b6497892c9beb187c2fc928896c70a5c19749738f820cf43f2496d8b1e1fea4acc59d06fe03e40984951822604942c684b916c524de2c18124921b04ec555488f911e2432474c6710389235649288c39326264245dc29705d522de3e688b58b161aa43fd48b38b2a1e741ac88048b7f16742df48b18b2a1e741b88804915b06fc2f0489f87e610f244ec989130d22564c488f291270e1407c91f08c1f16543de88150c1e20144c3888f93122652443c0ed0209213e90589868d8324bc43f4693925a24bc4bf460f902a17b63de87e48b7f03b48f845bd8b321b022ddc11d0261056601c81588b6f14e42c484fa8b6b16141ec84fa851f01fc11b924082bb18b43158526805b19dc377400d829618b494240098bb2173402c817a800b000c74680051d824a7c00680051d8207dc0168ecb00063a340a080091d42057477d8199251a220c4c0889d116216d414a800b25220a3a2dac0051d82000c746815d1df606649468885130622b4441898112a622c444e80091d4200343498ee903ee00b476581410b7a16ec0d78eb1046e3bfc38386d704ee0d6445d415d80063a340a085bf0b6a178c2fe815d00723bc22dace7b000a3b042df928d04e600247508625001a1a4c77481f7005a3b2c0018e8d028200d406c924902ba3bf42d985b50b6e0a5445b895b0ca6256439f872b1e060e5477f45bf8d263ba40028ec11dba0e5c0069294851f3ac411a85ec8013001476080031d1a06040168ecb0d263ba415f800d03ee050494688831302223c458816700120a3a278c5f90ca510fe2fd8652852717f49118656852317e435d400d8d263ba401688e91d9500163498ee903ee00b476580031d1a050421f8f010ec2001418c8eb10446087c1128e771d423bfc02682bf0c3205bc4488983116623541494005805a3b2c21f8f010ec2000c74685f503ee05042788eb105223a8411582290c1e3bfc73b8079036a22844b98887116a24dc14a8005001a05742e081d50c223bf49518efa852313c4758802d1d9610fc780876100063a343498ee903ee050415f8291116e256c44a88a30b7e39dc1188eff0cce18644a845bf80f201346fa81b489e300b4765843f1e021d840018e8d0d263ba40fb81410446087c1128e771d423bfc15f804d0c320a4492f816e887f000c74685bf087e178c2fb85f10bd63bc477e8efb0e8613c40f2867108ea1aea278c5bf087e1a4c774802d1d96000c7468eb10632224c73b82291d42213c15f88a112e613c2427c6931dd200b4765831903ee213a278c5b7028213c2449c6931126000c74685bf087e17ac77d85f11dfa02649518250912716fc21f85b30d263ba40fb802d1d96000c7468141044a08ac1188eb11d4239dc18c82bf009a01e40b78301036916fe3498ee903ee00b476580031d1a05042dc860f1d420afc2df8eff044a08c47588e77063201340b788911306227c427cdf71db916fe0168ecb0d263ba43078ea1057e16e42df865d03ee000c74681410cce197c7588efd029a088c0f288c31cee01340b788911306213c449830d038e01dc00788d581b239ea449c1f700063a340a0860f1d4216e40168ecb0d263ba415f86671d62088c73b804d02de22444c188b30b7a0a42307c21f045649c4758443f8d263ba40fb802d1d96000c7468141087e183c15f8ea1043e08ac1148eb11dfe39dc18c861100f23bec0da88a1254625cc77e888703aa4aca307c60f11263bfc1158ea10c2e3bec2fd87370ca5224e2dd86931dd207dc0168ecb00063a340a086191d42087c1148eb11cee0c6403c81b5114225cc278c8b5052110fe4498efd09e210fc77f44f18d263ba40fb802d1d96000c7468141044a08ac1188eb11d4239dc27882bf009a2284927816e887f224c77e86931dd2) (ReplayFast.packedGroup 6 0x4ec56653958a9a118a996c0ef26594e4e1f984dca723230c48187bd0d9a200c2838488a71f19ac35d538d8d86200a9c5c04307cd4e2647e8464a6bf4d7c4cc538789064ab44015385815a48929c1c07b012d4e062669356a6ff160c29e85aaa6fb03e4912537b8a0e23d4208537988c64dde2a687e0a6e704643e69372a6d7208c3de879526d54dd6484887ca6e71fec3fc856d0c0219bc35d53718cfe11929b7c6cf100d4db63de88028a17142c3d9536b8d9a200a3b6c79f05361db29b4c48326cf15344015365a3c6025a4bcc53712f14d8e2f086e1889e1b8424853618cbe17943228691126624f29afc909090d4d763de879510054d6e196856ca677173c3c740f581ea4cea9acc7c70f2a2064402535787e6124a9aac3ef09094d4e01f83e4a6a31de431c9240a69f180435c534d889615b24b4c523092503ee07d8968a6971ef43f0520da41a13d29a4d2ad090523fe47f890e923324644cd534781e600aa9a2c79526871ef44025341825e047c1c5533f8d0a1c9299ec50d132e202a99dc29901b94ce630383e6a66f112424853358b0616aa999c5eb23bd4bd608c8124a5bb15c441287790b46483427b52d381e60372943c4ff24de0ada934c7c7100949462fe83e6a49349243d752398c721052913c923244e48e41e6876f09fd4926283840ea47318e441787b8a44f23d44918639105e103c28387b6a43f110c24151f7852e0b9a4c9c6cf06de20224c4c6cd0905260e1f98434930300fc27d497b80b6149a4bcc57d0b5125a607a802a92cb205c96e495d8b3a47da085c14d0215256e29692f492a71e749694949829e487a0acc5f702b125160f192508ebf05343af493982864a1a49ac18b244d24be0c9923891bf05349344295828249220b3c14302cd051e0a3829482d7050c0b5416f828605ba0b4c14302d106c60a281b0835b05140d641b3828a06ca0d7c145035d06d60a281b487a70f0c1e943d587860f521ebc3c307ad055e0a08156890b164c24244f789c613da27ac4e309e9168e2c885a2900b1654402412b8b2e04aa403c595100d200e2ca88029017165440544898b261222241c5930905121e2c9848682ab05040aa48cd91be233248cc92f123123be49788ee91f324bc47c491b9306246a471c98311c521b64c1886c910b260c44249339306252247fc96511fd219e4b288669137259444d450d92f61432491c97b12f11d8e4c48762922b262448a48fd931223f248bc993122d236646c895c924323644a248eb91b223aa1f8c92307e1218e491886290bb248c42e48d792b6235a462c95b118921c64ad88708b8326042e0491f9302254a3b1c9690ec5170649985c0923b24e42e0491b926a17022a8c91f0aa124664908550922f246c2a84915923a1542286c9170a1923be48c850c91db245428643f191de0fc242cc8ed07e1003e42c800e82db050c0b652858b224a12998c113265f03b409848098b2a20222ddc59d0b7516de27285b6a52316649484283806e0a0a94cc14525310e6e0a6839aa4f3052c93c428f829a0a3a912c59d244948760a6921ca40f166c90346f3829a1bca1f4c3c707d11db6274876c81bb13ac06e417d829605f20bfc14b02fd07060a681c08b5f16642d745ab8b3216aa2d4c5990b5105ee0a5817a82f3052c0bc4177829605da27fc4e509fd13ee27284fa88a70f2c22943e5878e0f921f3c3c707cd124e2cd84928b6316642d841c9829a07220e1c14d0385071e0a681c6838b05340e244958b361252248c59b0921125e2cd84968933166c24c4e8d80063a32152c14f054904d62ce8134825f167409741318b3a04c2988c53d26214ac60a692b0a52f052c94b5247829a491a92dc1e124b54cb601580eb02054bd625a92f4a657160c2d6c5990a7a16b2994c5830b3214f426b85aaa64f044c07c8389026f167409b5325869647a62ce91e8a647156409241338b3a04ca990d2bf0f654c7e2fd878f263b173c32952e5a5ca307298dc59b07e6149a98cc1931f5521e64648878a623166498848e584e61c9a426c84d11c924064c6892f12014826488898c912b0fbc9048411112a23f298bc5ff0ca94c560788106a627059482f53118afe13442d5530f85f21e643d9530d8afe131c23c530b860e4ad2984c7cb0f921782983c55b260b15ac3fe48f592f623d2981c6a326054ae62c092b8a6071a5c2f053018b32160441b85aca5ff1edc4ba8991932616544c88804a5fb1f1c2ca83650f3a201294fc599253d4bee17c87990f6d4be62698752a5ef19fc3fd52f58c7e01b41e78414a5e714ec78052f1920623c2977c59d253f160494f52ed8b3216b2975c06d1d8d4ba61f784129e031e2c78052e7834e3a52972c81918414b8e2918102a5c3130488850418f6e1b34820897c922324bc48852df8b324a7a434c8df10d1240e4c98902a5bb16543ca92dc91d3053447452b9906e4ae2969c36f25a54b76367872710124b6e461895ea5b3141428182c88b6b13942da52d78c7e14d403683ef0952104a820c72712c725944b14f2ba04e3cac1099040a5ab1e243fe51f18b3a47c2780c4e51e014b4e0b282c8a59f13348ff4987933222a64b288a885d30ba44c352c99d421eca95dc5230a420baa27ec4e50b1213f2174c98912ed0b9e173852505d1490692087aea56b03c4959c53b0209495e2ac855b0665)))) (q (q (ReplayFast.packedGroup 6 0x2a3452884a714e951ae417940ca8d30894a3446938d261edaa34c6770385519e0c98fa4a8cb15f429b92eca8c718843d152698f2a49a2a30c5730b45517e2b984b70b45029e05680a70055517626c945b8eba123c3aa54598b124bd2a2bc87d121221ec2cb809d07de14342a38484a8ab153424154538d621feaa28c5590ab60cd2a27c4df0b6a1372228c451005516d629c85b4a89b19bc22953498a7210f290ac6d307de110c9a4880a81ef50e409a813301ee4852a25c07b016d51260ad94478c8a2484446544582264ea2a21c37b077d51063e38990a87f159c23c543d8a2e148c21d543b907222d2a1cc11b01e604c2a1bcc1507a54b4e08d92d2a86b123c26e54338886121aa18c1b7065d50be3e68332a68f03dc9a349898966110c1f78988a7ff1e649ff542d870204d2a15c89511f6240c05e8484a80715fca0154298f821a143f35427816204caa12c5d50d754dd69ba812a91ff15dc1e788fea8471a2c3f35421839a076c0ec90a8a83f074c0ea90f8a83b5074a0f837306d22bc2a0fcae106d6318aa0ed41d06ca0dc4571541d86da0d841b78b0aa67b0fbc99e53ff902e4ffaa0dc809283323542d144f78aee13da20ec42d083a149aa0bc6230c42149aa0ac493048a12429f3c5fb27cd504e4178b56a82305140e6815892d7074c0ec9088869325ac1a4540f8d521aac04b49919322168a739c59d072139c673887df1ce54c863de9321100950363d986938d26168aa05c7950f3233baa04c333243a0cbaa03c4cf0b5d50160f588e8a80713542d754018ad6049277fceff132d4ffe99092fc8b6f0fcc266843c87bf0f7c2db53d9a7b210d29fec7890fed4fee42d8690a7f31aa437a53f786ee0a5c92b4991932224929fac58b0d5211e29f9c8c324d14fc63bc87b2a7df0df41dd400f91d6003a9f6c6cf10114fae13186cf0e4d4fa6042802aa7cf17e43fb53e5816212629f1c5c111c125c63388970a6eb4dd424453e18f8e0da440253df80fe07129eec6e927b7132424a53d9807e21529ebc3cb0ad94f56304878ea7a7204c62f53d184fa0de41dd53cf8a2612429e4c36926dd4f1640b8c549177145c28a837711754e5e3ca87b2a6d30b9c158925b065d308648e924307a530763de87950fc21ebc37d88028de308ac3784c1b837e0cd260cc19721dd305e9168c1591d62232566d10f09e63e2a20ac415257a2b32609c53f16d9300630183e6959b300456684150afa14fc27d8e770c0e304c9cb83e6982715f429f84fb07be304604b81170249300620a8acd17eb15f429f85bd08da13ea566c4150a7e2b345b6c58325d92b3660b841526d2306441b8c1b183a14bc609857709c6105429f8c210b024bd460087c7183a1e542ca85ab09364adc5b3810d0ad2044c5fa8acd01d222c41b88995132e26644cd89150a1a258c360844307da04ac60a80990996126460886c301862db260ccc19159a03b49b484150a7e4894081803b27053a864c287e0983f02749aa4c199832307a47fc4f511fe119260ccc1726d2304c2bb84e3082a14fc2c18b67183216ac5fa8ea10a5a30442658c151842110c9e44ea1882a14fc2c185ab0aee4f3c60a84cb099e304460d83cf278a141c60e87790c7213d475087aea79f110c2bb84e3082a160c5b38c1917ea4f2461053cd922e23ea9e5c7c1122d4f262cb87bd123225429e2c41516ce2fd42cb84e327894f1e47d8462a6d3305c27184150a7e15fc98885ab1822126c26a84c70a5a306c60a859307de307461086390f2a1b349bb8907132e4da29bbc92311ea14343db841301ce0bcc9bb53c598424e7e07489510f3a4e7628689969833043409249e980aa01d2466c8cd131d105620a853b0b1227a460c8101020a26049ccc0ef00e9306660c89e9082a14ec9cb939d01fa4e7c03a53978b1227ae02184fa93d3105429d8c1913d24e6408249e9882a14ec2da858909f60f7c60c89e913d64e7403880fd2422025c03d812f272d4e7620a853b273a30629bbc06902114b961f9849088bb1a149bb845c882b10549728c18a787010c1f253bd8c0e0fa29dcc3ef243d4e7e02a9225272d4d4609b80ab814a02ac0154415a73e304460c8c170ae214ac9a88c1309620f3c2d18929124623d460e93c3020201a49dc8414a777163c9825351a73e304460c84bf277a162c9a886a9273e304460c8c170ae214ac2d189271252192c49188f5278a13d41e686f5182a0fbc60e93bb020201a49dc8412a78b4ef42c593510d521dbc982d305256d4f0e183887f17ea4f0631f92faa77b4e7c6088c19097e307c9cf8c111832305c2b8852b0b4624a449188f5277a3074920887ea77f484409253bd8ef2307237ac4c90de94906036863f24814eee17987b9277318fc43f5351a6a2306495b8113272d4d4660c939f1822306c25e8c170ae214ac60f8829250a24a44918c1d0c721de49a887b900d20bcc08053b7891202fc39353b58f3a4d0a9a8c8f512464d429d6c60b10a94e7e60c939f00e601c49d689e913d64e6a9d9c0ed24494eb660f8c19273e21fc2a08c170ae214ac9d68c130972307441287790b4624a4491930f16c22fd29d8c55502494ebe1579231056d4eb64f489eb00e601c49d5d2112753163409253a7921224aa9d2c437087a4e8e2fe93a1808621529cfc541273b4e64081539ba4224ada9ccc0ed272f) (q (ReplayFast.packedGroup 6 0x46f48888701237d50163ca944081430c2ca3b883b1072563c3f8858f0796175c2ed80290792009c2e885c90042049c1dc940505664bd408082b7054a0b6c0f98b6106fa1aeca98854101661bbc23884990276028474c946d1ee5563ea3b83b7020251dc33f83c70b1e13ec41c883b101a562409d958eab231bbc24c558f84a60f1c1e485d10b922a3c540852f2b1e564432989df086a18ec24d872912c2248c97d8b611415564600c802100e9563e00c958d8042562e2a08074a8ef163c1e585d70bb600a42ef83c9004e17442e48021024e4b7c94a830b024a4bd4a3b83bd0ad656243fd956d03e21aec2389573055e0a945b0837d0a8202cc3288493027651b474c91c0aae700642e49264a8ef163c00c8027024a15aca0787faa8d715ac3fd4ea38ae651aa74cd477151924d674c9573126a3ec40cb8ea2ab1304ec5465587aae237e2ac2c27927dd028604c824b014227ea193c3270ad923fe25a88feab0750141df5581a91207d2abfc7cd0ff555f613f83c0aaf7163c1e584e72af304643e6856caaef13249fac3c707964fd227dc53b09f555d6aba883310422a9aabaca4110322932ab9ce991d863f5c0c2903caadb1784ab4956d103a2a9c2f055718ad64adaab7c58909f555b62f09569151d55ae1bc83beaad320bc40b8a9881430f2c1e480990142126453a5567945a0f3c51a4a5994de29641e78a888ebf01fc3af55658a56168a99fc4bb267d558e2668982aa7f15f427d48b3902a22ca3f4c26d2a7d1f8e3f185450fd154fe3438724a5bb14cc96e549d810a19dca4e4e2591aa4bf2711c80d078138361f484789c1338347118e2503b23822711c1cf2a7d38367168e0d03a6388aa02c07f280a0de495855618bf6195aaafc0112a7b006c04b4e17aa7a385c0ec81df1c6d385e70681dd1c2d0aee02186030575557625a8d34aa83386c73081d91c79384eaa08e12aab71b9c37185e0aab32e6c5ca8779173951d62cd859928e9387670e9559194a205c6515559903220746554a019402280c2f0555798fe321c40c8c82aaab07040e180132a71554e2cd859d0136554604f8b3ca9d753ac5ed554f9baa3784aa6c8131bc5552e03f9404aa93053c0a68336925f050c49755479be238440c28e20aa8b47d40ad55438b9a0712aa0ce3103b2392aa9fc1cd1c2154f67298e2d03b63842a9dc04128dd54e62e29264aa6f01fc0e0553585a254ce3128178828f1d840a355318bfe54be01e9264aa5b173435d552b9bca20846eb55298abe157490055278c4a5482a92c62902f9548e5aa813b1bad548639f84f0aa3f10c403a551d86960ee2a8dc37d077105d62e8817500555466312817caa2f016402a824aa9c31674a70951729ba5366a6c8b1caa2f53842ce8af3199a54561b58cb684034a64100922caa271894a88c05902f9543e33281b0aa1b079c19b550b911a216c34755099ace04ec58d523da47a4a62a83c1f10ff554163668c9caa0718a40bc4e1d996632bc4178ca89c0f017c0bb4ded860a39c26f5c3731a1937a66f48e1d1bda06147064de99bd606040c58de89bd737ac0cb8e06aa0332bc4098811194553fe04e8c7aa9fb197c34854fb83c60cd2a7cc35f06e23192a7bc47d23f153d64078ca4a9e7204c64354f19c2238b40c08e20a9df01640bd4e7180b205da737c0591cb318940bd47dd8fba396473087d91ca51f7673887dd0fb639baa75d4eb102653b64078bcaa9d72f5c40c8bcc86db53ac562836d170953ae1b9836f155d53a604f809b1571539e5e5881317b153968fa94c6a9c31674a7094e386be0d641a98af0a9c31674a708cbf06a22bfaa70c59d069a0d5c58554df836e0cdaa6ec37106ca2c02a6dc04b297953661b18d0ca9af18a40bd54d5906a207c4158ddea9a720cc4138ddea9a3166c2ce807b2955533e33381b0a99b1c1ca65c6110c895326190838ca98f013410c94bca98b016417647638ec623b2a61c27f107d2dce5b98b7f06d62ab2a60d24b02ad52fe1838108a97b18640b554938df2524a350c6a10bc152ee5d38ba3093e2e82a5cc07b016952de1ff84d8a96b013430b816aa96720646eb4c9f813a327aa58c16b295f1914a56c921113152ae02a80b4a9530c2c08254a78abe154c09254a58c5249e275dc199033e3aeaa51c085046a0712a50c03123bd527e33881e50735527611e81c48b6716cc2dc8690a9371b4c403549987de129424254978f2a205c40154958a7e0412a49c66b0d6d524637283f909214d164079344a91f10ac2fe803f07d123fe29688fea91b14c425285a2a7931f1c9e4548b89561b3428088030a06141c2d193a7090514064cc899b121224b424185010b45522603f81c8a90f00fc2fe842b07cd521631d8639174d520e11281c49da73b4c7f48fb1031e3a3a769ced30306066c7514ed39da60614825548192c624aaa3fc5870b162152a33c6030c0e1fda74cce99033206340d28e7e9d33519c0cf81871d31519ea338e82a08f411c8538ff9039a43da823d047039e07647e150479fae074c8404ecd8cee4f7a74dcecd033e061c74d4ecda08e0614766546b8a6612dca35547da1a2074c80d547b830e06347e754798e5613c2a3bca8f0c722942a3ac47109b951ce83d8fd103a643c2a38d47128e6401c0ee8ff2a8e707640ed9166a8e33f4488181df21e151be3029264a8db) (ReplayFast.packedGroup 6 0x15ec62a831d1951596e3de93450d165682b2cd207092e595e057802a90db171c15244f791fa117a1e8c58909fd0f1627184f709ea244c06c83d100a6187406f886d078959562ab85690249594e9068995268959461a59344863b508c19f81ab0639593e1b48990a8471f04a11564d8d36178292cc51524b1592e08a80f4919b581c865431d919a0c72b24c36b24d1508e19f9422a6971de4345934aac8309f41df56358d16118aaecc4cd2bb125fe4bf96471ac64cc42b984b92c82331c29985a31252248c08992b71ada58d49878b98ac830e14b20564781da4894b22c30b2536221cb21c0550076562ab20cd070a660d2ca028d6eac7f1e5467a563d8f8e12e44c8539388764e4c21c563b82e618ba437c86f01bd58e63de8990ac6b1de4b1a853b1ab558d63b7877924aa356a4bfc97f1ac6587609d8b16aa47586c15d843892ff548c2bd961d169614cc4bf963515f20c2495a8b430ef212c459296378a822d824bfc53312fe24b4b1656358a66270c4e084550616040401d962316861de49878abeac671504b17561d8faa1154b0e930b16c215049e1883f09c204ec6e38d89096a58c61e791b0ac5f00ec177962b80b201d2b0ec30b020200ec22a813b151a2a2c6748dd92c4625446e389970a5e1de4491930f1791483644e864b0af614bc3bc84f52c3a52fa258c4b1079e48342d156238a76572c96695cd2421587e24a849907e61382943d2871ced587622b87e0a50f14e49435379913a23f42bd868b26f1548ea91961d2c3e2d2c29985732c4623d425c89290b45587e09d8dd90f2a0c2495a8dc70b1e4bd45b08d1d0a820dac3e38d89100a265cb158bc8ac3b58745a585332c3e23d4494962d89725182b0ec0a10b1e4bcc97a92b70616040408a8117007604ec5458ce91bb2371c68e8bc900564bf4038961d132d58ae47a895aac531fec0f89294ac4f577cb12c149055d588e18492b516862d842a08b2512b62afab10c76f09f9587e4e189c125e64adc1858b430202045408b803b00562afc038895b1649587647a895b1b11586e29c8f00ac3306ac18e56178b1e1e2c94356158c121ff2b09d5ff1302040aadec091277d32fe1ab8351197d538ea7195bd1615584600880130165583e29e84cb113d537e137826910fd46be08c87cd29bd3e768e28f9d09e646ba9cac54527290ba617487e0a1073f6442c9082ac1b43548c681d3203d582e3cc87951999582648b895ea25f0464900512b9ec23c8c0e98f38a117422c85a912f0626459a845d12b21520c3c845512b86320c448955607a1321eac86a5605813a2c4ab01c3c909ce149ab00d601223a1d0489156018e961d1488c55ffab3a14ec99c9254a65b145c99655fd853a57daafdca81027a26eaafcc5c50b9a195aafbc0eb01b957d6287851b0209497e28a925e82eb05d40be55f381de019a176c14f02960bb2af7d5ef07420e64af8d0f321fa13cc7c255efabda0e9c8828f8709e64402af6cf8f22c213cc8b555eba2ce458422c9162a5c7144c97155e9abd20e941d690feabd343bc1d39142a1cb43941d2839f075a43c2872d5e921ca0e9c89a55e987420e6487155bd86a256f2af3c43d086e57962fe8854abc70154af0c03b00e9572eace85890a76572a899d0c922660c4c8c055df822a053c15285db2421577609c813f1681576e97685ab09ae2102a5fc4e30aee2452820c79520811ee607894be8f631ec428187b8abb31ba497255d78f2a575636695d3901257469569432a79704449e555cf856e0abc3b382a4a40f02a490349a7934e26a401549c99392272c01555cd81de01c408155cba4aa181c4f583e6ab9306f40db8096a6e34dc49dd460f86a60cf430755c7870e47c2ad1c89d11fa1de4ad1460f8f2a15dc3bc860eab8b14f426585aaab8715ec1e792c8ab8303e41c491e8ab7f09a419d83aeab7b0d341a98afea85315eca14539190224e420bac14b02e953761ac94dca9f30dcca7c541f8bf649d275dc19d1d75264e3ce899281e703cc0974859839a507a1e2c3c510b10fc61e283f0ab73206cadc55658ae25592459c7bd116551e630f9478a90719dca4148bb860a22ea0acc14102b125160a68944ab7703b490555b98f8e0d4cad955b7861203c4a4a55b58d9a515440355b38f2a2012228c497092a0fec2285285a50a12f449589630e514a2e272928aa5931de496484f4890712941f78482ab630adc15787670f1d56be08f859d0f9a162c2b655ad823e04baad5c3c72add56a6ad4882d104a2902ad4ca4510662a92a45c7c72915569e19e9428ab4b431488981cf22f5568e2bd9378ab3f0c2c1dc55898ca23a648e7546dab460284acb959f078e56742eb85df0bb617442e495892ada51b409d8a812b4e569441f91daab4f1a1c34289ef012a298aad2c779151d568e05083c72b3a176c2e4878eab43265444e87e0ab3f04ec54b559d8b1213eaacbc0a1078e176c2e495972b394c361e383cb261956762ed802916ce0c2c2c192f52b370a94159559986fa093aacbd53f0f1d56561e3953f8a6e54fa8a6d14d222206248335593878e13eaac7c30b00ea0402a3bc7d30ad951b62e485d701421ae404a86b6a60b163c3c59304814351dc41c883b101a0284ac4813b078e163c27d8a8f15322a043ca852f260a4bd43b78a1d06d61f1c402899712461ebc31d89dea37f))) (q (ReplayFast.packedGroup 6 0x4a6c01d830b04fe09f45e68097194e006c03d809b00ea3d5c2a082f916c233b20bfc4550616013c1e093ad072605fc4bf967b0d0a0fc48ad876f0f560adc93691d087e31a142bd830b0782476c46393af2d2d05fe22a804f06160f0494d803b2cfe529c1de834b2bea4eb413f827d012e006c08b807b010201d409293810a8215645b096af05da0cdc1468a7f0ef205fc1f882f9213e3d5cb32820b209d0fc62bd8bcf2cb621fa0bfc57b19de596c5fd404f86164eb40bf8dcb0a5e138c5488a950b2e11546ef883f0f2a21bc15982b7051a2f34476834b076a23cc3bd87731e5633b407482f9058e22fc45c88bd0d8223bc4ba89970f6e56cc404863f0c6a153c3e2891d0256013c24083f09e572f3494d8dcb08aa2d841be8541194e4f0c6c695e30136096c1e78f4491e70d2c18588f32b661f1c690936906f233b465382f904b643b2476d29b00760c2c92f96cb11d93bfe24c8739092521be41f817f1bbe4a6c18593ad1b96049c22a876f179a21bc1a583b511e656cc3e38d2106f20ddc6538ced0136096c17c8f3f1d4301ecb6648f38aee14bc4ca89970c96248c27a930f079e33b4b1b8d8c90df0c2cb6596d1077105fe185817e90db578c26680b482ff05fc41f42ed80760c7417681ed118e499443682b2863b00ec00e80eb2b160412176d5b110da0aba0bfd29b0af64eb41c98597024e1154176830d25ea155cb65834b076a0de41bb817f05660adc1468321063a072c04696cd14fe14bc3bc88f30f7a4d144ca864b113a483476584f5021f17b4087886e91e732a46778bcf01360be47aa431d80761154a988097003601ec18e87791942311c04d82571e921eac79f431d8af6499403a81770b86171430293810dee23ccad0915919de0be45e7417f88aa5b2c97a8559023205fc18e82ab2a190c76ad882af0d4e5a6a0bfd6870ede1154b65837706f20d2c97a85590aae046494d803b0af6025cb34801b00f60cdc14f82ab0f1e170c300817f00ea4e0437b831d11e71a2c43f8be917f6096c0b28f2a863b568462a8bcf04ca420a176d29b0076497c2bd93ad024e115417682b3056e0a34476834b076a0c743bc8dcd1a361ef49a28111132a232444e831b28461f7c623808d03e62f0453f837d2d9a328404d825b1e950c7622a925f253600ec17682b3056e23b41a5828d275a0c7404688f314fe14bc75094c51a4632e45c59345257e4c3a53fd40b1b9a2f04671934505f203a477f48f386964a6c2bd812716c20df429485412d9a29fc479864b298a13d41e78d0e91e723cc4ca93451b1e256c5e74a7f9782328412d809b1e9923b61dc827f04fa025c932801b0046170c2e3817b054a03c417742eda53600ec2bd93ad08aa1dbcb4396d107720d2c18e808d11da19fc53f852f05da3a8432584f5079e531450e8a1b1a1e1504ae681052b1b03ac01554c58b2e04443e0920c9d430d2c4bb8995268a33bc9878bce85db5a1c94d803b24be03c45b082ed2b1a3a8253fc3b906961dbc0938a7f1502373468d93450222265c4cd89230d823a841c88ce301d204ac04c809d1b6e1ba4a6292cf2ce553169878bc09d43023494d803b24be03c4b25968900560aaca6248ed8af6049cad08dcd1a46138c29787c11d421f842208443131a36fc48884f5079e363c2a095cd2bb202cc9c0431d8696165c22a8097063a1a2c6048c552ca6311a18ec34b0af6165cad08dcd1a46138c29781110f820c74750920d06fa110ca058cef1b7e03a4374920707da23b2b68d29b007609fc46380972b620abc00d80230b8e01d4b1b82a4ad9f079435e56cd80aa02cab65c3b902025a04b4153ada8b21624ac9853b08aa4eb422a95caa75b0f7cae692cd06164c2cb139622808b01149d656c98c765b122a8c50d0aa15b1e41d83c0ad8b1e543e3836b25fd499e2e29266ad871a2439456c18ede4dc2b5fc4310cb15af603f81c6ad7701ec05956b98b8a171c3e956b78b1213fc5b2967727155ad62e585d90d755ace37c883ead3318e4b4c56b18b861e8ab57c17702f2018c0ae56ada31a44840ec901ead5714dc77b93392a7d5aa60bd806305d55a9e213898107cd5a96303938aad47022c0e454258b8e5092b50c1d92041119633881c688c311842a18464ad3f5a7c1b5836319dd5a7e691837119715a7631c91c0ad370c840fa569984c625925d2c63b1749494621292509d9714bc76556978df21f5441f83bd23a20d2c31d95a1179d5a56245856cad270fdc21d5691807217dc1ea92431116056ab47c5cd0d6d5a3613c951aa6d30ddc946829726d15a2e3ef91d0ad130ee40fa837d039156863de95a0ad0f17142ea878eac7f1e64b1f56858f821ef45c65683a8a24bd2b40c03b2cff078cb3453a18c0e4e82b3ed6752cc54f2e2bd846512021f8216ec2df05ba149a750c7c127963a82877d0ef22ba1c1c8aa55a1ab424d12b3dc1f10d7959e6288856cacef180430184feaceb171c2ea86b6a797165c9e556738a5e14d46c356718886127c3698501101150ce369809f286559be33881c292331f1c48c92fcacdb127ca30566b85d21ecab34c07f012d594e08887c12ca5599eb33836b06e631c2b33cd2306ce32a2437c343006e21bab32cca119321de404e8f7d05523d5ab31c6010f1d5986857908903b23f2ab2fc3fb093159762c4856c863b044465483670f82) (q (ReplayFast.packedGroup 6 0x99e13396c2abb700c42f8815aabab236444c55c3809e2ec297fc79525fd56463b686af0ff954e6442815a997f0d7c65f4c1f852e307aa8ac18b29b54c160a7814d065d48be3c596b72609103e207922f251d541e034810088230fbc24e8410a8af017c0be540d8b9a1ae29f8c99712461eba9e0c5d90d714b263ca87bd2592141422c966aa773015401553718a5e4fc2987c779021d11762bd845ca46714d4ae151958a6a4f027abc52f0ef24c3a7a1c2130369048609095fc9def010403f81e72a720712765c09d193938ce2c692f49aab48cc4934d338afe13542d5486b90d6037a680c5f7245933f62c192f4983f0e0ca184453a3c6114a5d2c05f016528ce24e93b8930315e476549738a3215b2487c57912e523de26385aa837f112c0df867c91db2364446450b8aea1416299940c89ef1414285448d891a149a087c4b311ed013e27b92f3021e13dc22a8139009e572c29f84552b3a160c2d58ef70c0e5a9c08180ef0ede0f341e3849b26520f7c97a81252422284c51d8f57148513de09c84f7021e160c29f804f16ce4bd46618d030f320d8c4c093011ac2356c97e890f132e2e544768d33124614d497d4981809e13dc09c810f0b064bd4681811116ce330c1b180e90f3214fc2d58c130b2e260469985351082126c09384cf1a9a5814a2b812a9303160c97a8d031abe1f042bd8a33146a14fc2d5849b08aa4ca4ae295cd1ab62e546a695bd0d0a18ec13984430d7a0a2c71996090e51243eae2890f1a992466ace95ff007e0402476c639174913de087853f123213dc1798105020203bcaf044f7809e04e40878b670b064bd448c8c130a7e16ac27b845509da21049e1865b13024d2cb058127071a23b43e38805132e248c4ca88fd0aee14bc24d96c50f661dbc9b883cf183e34da476cd0711da33f24c0c127071a333469e8d6f1a1a0d8c476c3cf0c72465227bd60b099e20dc476934b130233f427b8d009303165c08887c7100a2654a6294bf08863552476cd750ef223b248cc04f0272043c5b3960b0b064bd42bb852f09c614fc2cb81272652576cae295cd256e043408b80b51e8624649a5898105e6040403995df055e05249088a0905f227524c0c90f13014d2e1b895149233331c6a88d07088624627a1c127071a33345248a4d1ade34345cf8d5706c656f4139809d05163d0a60fc63b171d260668096c9172523b626b84cf1a7a355c1e78c1f11da21da48ed5072775242e1e7887691ef15dc1e7863911ed043e09c810e90ef14bc2bb84f490df09bc5e443c583ce59a2164c1cb26c9043e08792c512161504087804f0b2e341408892f31ab235a443787950f8e20144ca899b297e1b0422084431a9e0b243b783c516c233121e2c11101d204ac04c92b7270215ac4238df88593013c682890b021e163c48e8cc506c64bcc6ac811107fe2e5c07487990aee14bc2cb930f05f225d44bb88771172192c09582c9058e02741e2491d947228dc0788307241e01cc03893be9217043c962804f1a0a34d408792f31ab20f3c2bb84b50a6a35a445f87c72b66265447e864b2d8213d2087c04f130233146b3857b0b2e35a43de8951132a192c44e890b1ab214bc3bc891d241a3b2c27a934b021d242e027890b147228dc22a950d87be588a4c0d6371215247648e94c51329242e0278d670af6115469a853513023314ae58d59079e1de427a890b118625446b44981809e34d425a8d670af611540788307172e18fc4c08d59079e1de447b49818b1214ecaff8981020d23de29a88f6aa0f51bc15a547782ca329aa36c57b12e5508e3c487850bc113de2bb84a308860f3c60f84f712094f663b793baa493160c41b9406921f12ec04e95d491ef13d4487864b11ee25dc92453cb8c761ec29d7c67b08a54eb62518484983f12d42218c1ea6d314f41f984cb086d1dfe1e4877ea46722743f151ad8b0614dc4f596aaa29b132c1f9853d27b2583a876c08d01f5413e1f996589eaf1f0434293ca9eab07348004f49a466042a79fc79905ee1eca795c443297d2a562bd942284e30d7c1ab8cee84d709c4130826b17d109c66518255189d096612c8ca304e22de212cc25904c22f22548c2b70c0256c23f2c7790fc929fe1af835b1951247643793451ad123ce66283711ad10ff61fe862e91df045c2b648ed9212243a45fc86f1a0a0d7c691486f86a20dac6b4404f809e4b2c2c1853f0b562d9c185929b25ea041449b803b01de01d4aef842705660abcace81490c1248442ed878e8f8b05740be477b8b9217443294773a02e454c0c1906c8c6b170cb4744818ba2176c3d1960287e3176c2eb83cb28ed0c762e485d10ca10bb62e883c90bae0f2cac8404f87261154027858f06164a6c95b92f505da57d401d855f0ad620e44bf831d2d3e51b49b283f10a825734b1395bc87e3115418582ed10724a6c01d92f327861384a42865907e212041da84bb00ea01648a64481897646621f8cba7178212cc1e791ac863b115418582ed10724adc08b929b24be049c0788b610a82138425d962f076a0df4b6694850cb23dcc061911085db0f042c78101024a57d401d855f0ad6541c9b2417f8b96174c329404f872611549d6804f06160ef41e0817f152e2a4c6e583f112fe12ec17693c31b1a1384b1842eda5360c2c18e803b0a8257345b0802b05da02341bc828487e3) (ReplayFast.packedGroup 6 0x1c04a7e54278dfe53f23b4c7650ed20ad29cfc2d92a254c9e02a933101692f162168658977f17d401a815a975317ac0ad48999132229c003c16b000e06c25c1c5fd0cad16a629e85a891f715043bf802b00e210da1f1c381284d02b60568bcb07c604ec56044618a46144ca5443e3815a2f2c9938bd70aea04fc5cd95bb25124cc41f18b8306962f145ec96850a56204c3ce8991097251145da40ada64e14fc5eb858325be16ac056880d15820f8c5e28bd909c611845da9311098e2ea45df83ef0a5a4e7c5b08b8288c32f5c2c192df015a2b0409c8b9b17b20f8c5e28579107a2f4429f85ab0936203434296f5177e57145d483cf08c223ec46189512b6e2e0ab7ac685013a110c36696f5278d24164088bd0815b044c076813125be5cd41d98b9b015a2efc097809917ae14fc1f18bc50af2241442053ad80aa512a482c5ab093634cc9948bb51752110c1f7890527595cd60769494a64f5cd45cd8139264d5cd69658bcb02764c9e9618ac093cb02c49934905920a23f4b8640ada76602b409f8bcb0b0614fcae280ed2bc2040a1f1c9e50b6a56741f185890a764e641858b9b258204e45605399820a4e6408049e593ca278ca86d50d2b955cce3a18658ae63036427988578ec2215ab97c0e111ce0f5ab96c0d901bd5cae0c2819720854e4e9c984e0ae533b9c2059176ae4f009c00c8096802f009400b8096ae4b00e444288e302b21a241e9444f889e1262b91c26f04e63202b90c01d004602dab8fc7070e264762b72d6e52e3e207c41a8ddcae3f37544108de2ae3b5c6c6b788191ac55c6e40d883110663762b72d6e51ac9575e25095d6ae3318d4278454f86f2153ab8bd717105e20945e9571797a220a45eb571596b6204c5ac46938a661a4ab89c825101e208c6ec5711810a0702b87d70f223a1c1488b570f8e1a1c1c8e0570d879e117ab85d2ad09115c2608880e906c604aab38c58d2ce15c1e2f28617081a1c4432257058bd224bcb81c3d32e03238c44855398bee54e2b7fc0ed2536489401d944527055bf608992ccadf71be4a3292f30a8e2102b7cc07b00564b4cb6646798cf2071ab7bc59d02264f5ab7ac9031186121ab79c30507795bc618492b4addb567429d85892b960c2c09283e3020a5b8e2b5811524e15b6e0b2821cada3124424a83fb01655b16026820302d55aa67e68fe9031a3ea29a0c6790385260e2c7957e8a9f09e41dc454b898a260a2a4c0ed26825a8a243c489090e141c9b340bb817620144cb899b0a1a1b042a5812a8177153c2a480bb02555a8e0768134835f199c10881aeace7102c1e941ad80f206b2379c3210de558861c98139158e4cc467e8b67071547c61a5835323e22f7a9e5c67b03894dde17587a126ed4e1eb6882b2a6ef53bc0844ea3904610545f1857b0d0a3a8c5f3877926ee25dc44e87e10f7a2fc2751cbe326162f74b108799082a0bdc3ea86f91d462fa44209464a6ef208c3bc93cb10fd151e5f692cb17de20443de85950a7e1e54b398be70b7a126cb519311098e2f845f286390d9a4dac1f78997270e151c9bb56a3a5962fbc408859f17c6013c9538ac6ace74b2c5f785790a7e1de429795b717ba59cc56395bb01da2f7c08282f327fd59ce3ca881106e22544ad089970d0a248c5f187af262218e45f045cf85ce173c3cf96a8a813046404780952811577e05796e0ab9b5b8c41696eca9c70464aef4cbf997e538a8cec82b23390fae1f596daab4f14acb62548b8a6659caa0fc5412b9937ce399941e81e7046c07947ff8cf65a8a119c2db04660c846f987ff03914dde29a9376a71315dc9c44c1d901e30729dbc4af276d489e29a9226a48314d492053738b1e4dca90ac49d24294e7e2ca939e912b127444a538d903a522a8cec57b2b4d19f6225867c87db0fb4283938d0931326e04e809b193546668ce919b0df646621abc35706b631aab77c3f508695bb66b888211bcd4a1631e9284add701b431e8f06add31ef43f356e78f9a50eaadac8090a0e56d2b72cd73103a35aa6b6cd6d1aea20a46b74d6d903a204c6b656e39ae6204c6b8554dadc620a4aa656e39bc220746f356e18892597ab4fc021004e0f24059849292e7166c22484c912e64cda456c3832d3e22b2b6fc1d920295b7631387a2a72b12dc9ca56db8b1e1e2cb5b91fcabff010caff56d38c9e5b4a91cc3cf24715b6602083c4adaf0dcc9a256d38c9a1782ac8d5910f0a5b4ab6ac54126355b4e2f087892b214f5e27393d6a7970bec9e556d1a7aa0aba698c4ad1a615b2e8c690ad03a243f22f6c5750bd95b2635484d308f158960a79624a41f01c490748e790e2239ab62c57109e95b0e1a08687231d4f6e22493daad83450c8ad81d7213d5aae22495d8ad4f166c22484c929221bd435286992cd54f7622493dc87d71f343c58f010a220faab2bc47108d61242054c0a92cad5a7e0b9824ead3719141e9969791c624f2b47c26d2d850fae2c6811909ca0fac27f568988921314972567189921124a48859b07e61b84b3586a507b61bd2b35c5e1242e4a02b32c4ad1b39596e3c596b70fed5966326843884cf18ec13356539df640440c29066ac4f18e494252718a3603bc938496584ba2592b07c3f90a4d582e2b99670ac130c1c08052a58a2a4a9297dc63b25f558161b98c7eabff215496a95fd8c062152aa4c1192a91))))) (q (q (q (ReplayFast.packedGroup 6 0x337c1f7809d2c7e33d42cb92f5197659241b589970176248c07384f705e65252b39d40d02762be2b19d40d15f2163440692df2c4304ec674540d812a5bfa9ffd32d02114fce6748c13101a013c678480b86d21b4c3e3880a86cf4fcc1b3836915894fce558837317194fc6293842102114e165bc813b26622ab29b5c14f02960b9a9a7c81710322f22976c5e92ce5001e30c8667041a001a96bd27724c648ec2dc8938a55f147428985230a32505c2108654a51f4a3c7d781932ca54a3e0a8819f2ca542ee0b594ad0c853ac685d840b1d6149c683582191ef116162fc86b687b316141ec8478a4474644857820d20bd2dae2bc877916d547c612d96daa3df02ac11c9438a3af03bc9c2515fa48e19c495781c691cb18ec4725041803e009405b4339829e053419c412f81da04ba751c04f1ad539ce1398d449933537c20a826504da2e625f8c139138d2fbeab38a2697db044c4d989af242125ee077897a88a7114c2b640838106044c05a4beb88da2fa62138be7ab960f925f2c5c328192f8eb43934e97c3052c0a6824a92c303ac93845498ea20a1a2a3cbe917da160c5f7896117ba2fac29f92ed0a8e10545f8835905ee20342d5879917ce2f84265931102722f945f18ac72bae02642a44be784ea5bec5f3852f093618e4947904125fe25dc5f285450a9a23f4263970d17c52fbe29f858325da20f4b10841492c3160c5f58bef262225845f0806d10fd2fbe5f5854717da3a8c64c8bee8a8f151c5f84c998a7e4bb44068bed01e24a445f884150f2a5bec5f3887f0a5e18ec17d81390f6e2b1c449897523e24fcc5ef49618a7e4bb440685ab09362fb498884c717c22f9429a863907de104c47888f51186258464c8bef25222fc420a86cd04ea1c9a64ccbed26d62fc24fcc6212446196245cc8b923de45e437d917a917345f48c287112315216645c942110b241e245ccfcf1ff607447de47b581e20c2c5b0929b0a2a58ca146c28d19490c7e8a190010306417a18dc0eb05490a361468ae919520dfc633837b18e20c7c8af876f076227ec4fc88c9194214bc9ff8ca304fe5bfa146c3b113f627e41468b790c7e322c3da8ca7063616346499793009d1ed64fd89f90b1e0c6e2a08101020a049403982c78a3e5b8a146c31b18ce1e64074831f22be1dbc1d8834b13f627e44648ca10a5e1ed44ba88b9058e0a34465c8c7055d232629d94592b3a4b342c48101020a39cc01f96e2863732a48af876f063e0ddc63888c9102e328c13f831a91931ec495f9648863f0c7c1d88b7905f218fc6338c8b0c5f03c45af441d809e324a18fd3f116f20be4633831b99520ddc63887c706961e545f48285063e202c36183b1076a457c3b7837f15d24c2c650852f23ae203c65387892efa04440788b7913f627e4157810124be041416d85130a82322cb9b81c12d9a107418d862f11964c2447a943b12b6324a20ec74f0e86125c64c809d095244ac7ae81df1e410c7e1d883b522be32a43b7837f15d20ddc638930b194214bc8eb880f194e1e24bbe81110f8e03c4a538b79132a265c46488f50202497cafa81050636107428985410e6e322cb9b92d72d9a125c64c431b81e20d2c1578101020a0a3416d854106360c7cb9b81d70ee600eca0751d78f2a475a9f8d15f0ede09fc5bc8ca305f2319c985837f06ee32845748ca918e214bc3ca881723af4fc4b24515f876a0ec4bc6978f194a457c13f81ef16f2328c3fb863b194e5e0c411978b2d16475a8afcbe922be191cbc6515f876a0ec4bc78ca52f1a18148af977f2f15457e3fb8ca72f2a450c8af87df22b55e563fb8ca72f27203c6545791802a0a92bc7d26d2f1b0ec415b578baf161eb43d49186af17464c3d59188af13066c0c78faaaf0f41540c18ff6af03305c1e9577f994a5dfcbc08c66aeff0ed41bb8c712efe0cfc2b59785a56e329abc1d155102e32a2bc0c2f916f15dfe19f8df9194d527ea4f83b70fed5df61e0810104fe54babbdc6a327f94dd61f784a9013a4dd2bbcc2050db156b607695acaeef1b4c04f935f10055c2e366970b26d55dd648188c3243e141c40148f78afe23dabb9c377052e0cbc18291f7043e0ee2bb8c37b077959061c09640aedf20f4a01576d86160ef2bb5c38107715da630f86ef0b8a194ab0cc7c1067e58629b7c7bd26dd4d369a685e0aecf0264aeb406580ca05eabb2c4e90a4d4cd629f9334aec703e48f457618f9a0464bb0520f81de483abb0c96f13055d7e8c7900103aa42babaec4c90dea1b84a48975b8d4a1782bacc7bd1022200ababc0f9026130861e18c20aeab07141bc81c6aea708c42478330a4f749ec49c5677acee13fc73b84750a724e2aba8c24506615d3e11a862524f135b66b68d631ad220446b3574d8bfa0fa2ba5c459080e0f4aba4c53f0b615d1e3a181f108ea49f2ba2c00b01bd5c760e586ba883b1d3c20e8658ae37145c16b9740adcb5b94b8d971d105e205c6b441b38cca06caba1c6252e8300340be80630a4d5cfe3a184f0ab5356a451c8a97104e2a3ab9ec42b170553ceb9e94f3194a209c63f54f3905a53cab9eccb1194e20cc64254e5a9ca056ab9dc3b105111c8638587210e2e470ab7ac1d52de95ce669a84a91a9d142e412850aae6f006c0098074ae6b2d345a7880f16a15bd62f8922d1106498c33289389f3700e401a8f9aa953) (q (ReplayFast.packedGroup 6 0x56d2adbd331244a0e0405b55b5827626e2a69c3c72b39527e18483baa8d7158c2ae8526a8ab154c2aa9416a78f19c4a5153b78ab651aa36ecca9069e348a36dc6db0b721b72693d3b72b9a37721a8c3511a4d2f565ea882f179d4edea698d75104a35a29bac6a72c994c561149278a61f236445352f190a237da2f3c5e708160ea20f0c1e12a5d4ba62368be68dbf199c36f52ab81da4aca657c5930886245c9e34c6190464c3a62fd3b725d1317675e8c59818639d262bc7652d621e3a242c07b2556512a208c3ef079e110c20892f10909314e40c882f195d31166228819104a32d2622ccb3102632c2621c30b2c4930f64078cd098773a1c0c58faa98730be43494133823e1f341bd8133077a0ccc19a949f288530de366977498670dbcb054c31933224245194c2f8c724bfa616cc2d25862b72616c48707fe2b745b3858118b64b2c29f8415260204e456d8ac915be596c29a82f706b24bfc3e392f5159530ae1f784a70d9a5154a4b4c2786fa5bca44ac577112930960c190e8981715b423393648edb1e143b64bff8a7e4c0256ecc0b15ba2ffc606d6ff08292ffe5ff813f18a5302e5ff813b18a53016184931497ff302c61d857f18c2301462c853f0b56131c62286cd090e38cc9538b67181a59cc56e8bff022203a49ba4c0b98ba167c62d8c2a980b14fc6998c3b090e0ffc62e859f18b6013cb458adc96db14fc41e8b6c97ef230c48186cd095e56d2243ccfd17ee4c4460584870b3e316c9948c57186e013c9538ad8890f4c442c195c5266a126c9658c5b184a301461d8c3d186630e49538ad1013a0dac08884872e1614240954c25a596167c62d8c25184e308c62e8c2ba54e013c56e4c278b3e316c62f92a7009e2b7a611c7bd184530962cf8c5b18864a9c0278ad2984715ec34284bb2e61302e5fb8c2318161be427b4c0b882a4c4409c8c0b25862b42605c5812b8a316c6128c0f18162b2c60380ed266248941a59766984b14fc2c085ab0936571420a8c5b184a317c56d8c4306a61f1c07686cd244a201c04c95d0984b105461292c315bd309629f85810b56126cae28c5b2b7226644b192c315a61b34472887e98472fdc611932918ad308e5fb931118464ca42cf8c5b186e316402792c32c41308e3ea8880980703b4ae34bf7985a167c62d8c130b064cd4618849b184e1054953883d159e30ac0278c23098e3094243809d2b6e4bd45fb97091805309e6168c310f2a4cd424d85830a7e167c62d977d185634cc98084cf184630bc612804f0f7a110c567977701da151cb0995c7184e183c601577d87261be427b813925862b3ab98c4430d9a5dd49e3572fa3ea528290ac7bd0f3a0dbc90a4c5ba57a316ab86c1390829596e56c8adb0c722b3ab10cad925722b3a9e2c2232e2132ee21884e098b7316c9e2965b101a32ea62dd621278a316c2c78b61256e4a6ca53850f0ad600eca1d9364a7f3162c9fc542586fa53ba5efc36f06ca2f7a93fc7c924fe5092976c03325d9412e825819920695beebc48e9cadf340dc7a0820b20f15bb6395938eadc70b44a81568b81da4894af18102ace72ffc1b28c0ca93f0aa4a4f565ba57a0c2cb10563fa8021feab1ad2c525860e42b19c27d2ad54f4e26692e4912b0f3c44a53c5a78a4f4c62a880f18a54f4e412881918c14f1662893d318b9316e62d8c5f18a2207462b4c5b98b620bc9e24c5b989e206462d5621882a588462f883318a9588640d882118a1561e2fc872b0d7154e64318896aa1b5b4405c54b19902328c4108caea4a311b492854af8bfa4e2aa56c22b29ad526629382d90f8950b630b942c925f1844322893b24ee0834497548d8c2e064ca16c645295a48eaa06c4f30bde0364b98868b2e5d4fce48f86d88c5f01640be862f00e94d6e0c9935aa6cf00ec03d95e304624b64b448096a6b7185c20580330bde5c144978689295d0ea601b83a8a6430a0c01b84f311cd4b661169326a3c7061c30b804d2961051e06c814696cb010c1f38b6510a90a463a182909b4754e449e4d818c2e42ea68bc03f180133d62ea86be91cf239c0724a6d8d7a1aec2c787cb23c5215e279803701b2215a3d8c7b102722cd24bbc6ab2afd1ec63d892c31b691ec63ea882712ee368c09c8b35027e1ec46d5497794de29b4a8647b18a7e33f444387b1027e36aa3d8cdb51a2e0bcc1c98db30ef2243c44e89770f622ee431f8d81110314f4994884116d921f61148ba4890f22044ce887d12120274366848687ab17dc1ea8cf3982a0562678d3470a4d33a61f784a90911339622196348a9b206429984a50a8652644818909124a26642d185452b65150e29987950a9a150c4c84cdf917a4b6266cd2250b3a008401384812b8202da668c7790f2a4c82663c05500765be23b6c7c90ed91e2e2c7878b09fe596c23a87f69977163c96292b72b0e04042b581150f1200ec3fd95cf03e64992241d48d0da6249448188c326ce120a57cc32b26b5283e076942c941b2834679858f01ce331c960813915f128360738cc70faa13dc09f8ce889ef210460940e781ce336427b8ce927e64a9c57c44f782762be42cf80e719b20e4c9618cf519e6204c4bf8cf081cf2834507858d01ce4b0457c96210b6a1664b7640e7a81a2be40738cf325965882073d63319ca503457c858d19e21de4297967319d24cd498884c719a2) (ReplayFast.packedGroup 6 0x26ac4dc881923a626dc4e585750f7a487c4d2836f095a264290fc31d13560d3c74c84ab0052006401080271df6269c8e9837904fa567a4dbc0290032008401389a710725b9c4db8c332c6626928e9c9b323a642144e551d386b20bdc4df88190a663344a2c95fa9df70c744d5890d1df64216a53957a9df7176c2e4930b0f1d3bce14b8305270d12ae4dc8e9909560d3a74cc31d19fa26aa66cd5af14c5141e24f85730a06141c2d193a7243d317e2b984430a025dd440189250a06168a611c9f5079e27ca53bc6cd0f3a200a510c89309011426369836f1ed50d3e1a789c718460d3c4e381392b2e29021a7c31d1442009c01095ad180602da18ec31d0a1229dc18e834f0a1314244e3434f863a0d3c611c13b151d2a9e4098aa6869f0c741a7830d0bae176c2c187d32dee565c4e34bf78ef22a025eac79517a92fc63e3836513212f5629987c71032593a544c80f14dd29ee4078a9894ef02841a74a6b95121de45544a5b95061de454f4a558ef2295a18eca55078e567418e834f1372175c2ed85d10b921bb4acb813b01422a3454c8a81152e1e3c41f95690d9a1de48ee4a5594aa0d3c5b68a9902760c7252ac34f063a049c4dc8027004202d409d809d16da0f1cace85db0b922a0452a8a63012a27bc050878f152e1de419f8f6494ab013c40793f4863b0d3c4dc83c7063a1424ace89bb0a5e2db44df89cf0f2a20642568a551072296c4e54a55878e56744dd8b6d137e15c42978a5494b7273c1e3959d137615e43e080190052009c01084ad13220d2c9eb87b5134d29563e38795103226441a58369077e09f44d24a09a15642140ec8fc6933f429483f81d91f810c761a7830d09ce00844cf85990b060c7408983f12522145cb09431d933e56544dc85d70bb617442e489c3137628244e5878f0ef229544da831d0c721bb44e786cd23a529564e189cb10464c444db8c23139d28261a792cb133f26e428484ab937e270c4cf84ab105e0f1cace89bb2aca24ac4b188e50d9a273a4eac0950d7116b69a78bd48a134b241a7c509069e275409c85ad137e20c653b8541094d16b6284834f1062282409c89b90a7a160c2d685ab101a126c52a89c3139e0d4c3668bf712be23944cf4a55869e14f453d4a098a1204fc504834f0a124ca409c8a77137d28261a7850913aa15049948a09094f167425348318a1220c409f8a8e9063142453e8bf08913207c66c434f8a120d3c244831d027e3a6441849c9813a3dca418c5db0bbe17242eb85d1151a55b44dc8a990dda211c36691d4894f03b4240448994fa0d3c28484890272270a244c509137220c452a8aa7138e0fbc253881f19b21b344cc8909013a1222418c509137220c44e489b5139e56e43668997133223d4484896318bd272609c8508869f14241a78583061a175c2ed8c13101a20dcaca87d32dee57445f885830bb60c342eb87d32dee167c00c8029004e008452d8a6b009e272252dc5830bb60c342eb87d32dee04e44db89cf0c1e26ea1a7c509069e04fc52849dfa15e43fc0e8918e869f0d3c4eac13f0a110d3e4ea89df14c62a3c284834f14b6236a1a7ca8f004e008477d89fb016e0d3c77982f7141603c409c9225137d3bee5048a8f15320d4cae08a0b05ee3bceadf809513dd277e4dc8455093a13644ef4a5b9186296a4efca8f003217442e480210cae277c03a863f00da3bea52dd5b91531282609c89be93ab14244ea9575151d2756419881b153114264dc83c7003217442e4802114822754504880d14b6289c03a8657095218fc0368efb1de6142495c957514714ae626a94652acd296e5048a41149a1424aba880f14724ae45224a09ab6e29044dc8a5b147212b45268a09124a230c93491b586964cc252dd5b70b3a2754520830d078e139c2e885c90a12044c2c1932907e24c04513865714b620dc29b863f2ace46d2adbca41136656dc09d8a392c421422adbc9b3257a47125f6c779146928261e38a088a1326e451e84af14820f1c52687c7102e1b34a4b899b125a142451c8a09aaca56da284ca3d1372290452688170d9a1f1ca4b899711ea2664484896318be289c4cd86c1095e59342848a0902220dac04e812a941326e45208a4d102e1b343e39497132e23d44cc890912c6317c5138019004226cc5f68a7726222824aeb8a2cac9b487c9888a2c98bf12bc29a863907de317aaebc365102e575c04c812eac43167c0278a2d2ba3135499a55b7ab3a28d2adac243016d039e94480e6896314ac25853f581422a5a964c0ed25914f5e1b18365139d4b2601380212b6d471609d8a3899b30d4c3e386cd100d29e61e383cb0b1a11e253bc027004203e4ae080b7244929d63e68a7694b713549fa4a3182320e324dcca5b146229d409c89b894eb29e453a8a7d8a7e29ee0768cd894f3296c09f8a3094ef167408f93d694b7296cae88a7a94e31664abd4a5b94ee0bcca698a7914e2588453a95b5023204942c68a5b14fa1de42ba88250a664b2253bd5b528b2588453a8a792b6a04642ba88250a6604942c68a5b14ee29f43de87952e4e12e413f951d132129deada81192c4229d453c81250b1a296c53887790faa176c2e4878f0bae29dc35b84b70d0a13748e2562199fa56d6ae885db2b6a00a415283c70bb60c2cace9386ac2747a491283812895574605092c3137156d65b38a752512))) (q (ReplayFast.packedGroup 6 0x16ba482c80f120955de3bc84b0aad324a449189270c9614c4ad3840b0f5d559e0768102949f541c527553b898e15fc2d7509fa13a427c3d39096aa5b163c8fe4df9a8464c246fc551f847a01542479514a9fb1beca7e53618df64d82a8ac085016d543e2f5819f23bd533e333820d036152b62e1952ca79f1604ae24e77a79e16aa3c6c78d1ced52967038f66a947185c93d5465a2da44b418c90aea7974f2c74e54478c764622427c84f0fc150de00e8015020a562c08054258a6614ac6e85419802a01d285dc04d0c2e080c85d53cba796415a9fac20b0426416a9ebcebd032643da9e5c19f1f554ee61c39350a76308e4b8853af96fe0dc455653a7856e1fc45484169840a05a29a9c42726a54e2670781991c994c760c6931ca6df123c39c9750a6bb17d4916534f85a208fc70341698c3205a29a5c1ff299d4d26b4b8644a64b146c2878108a63b185cb62530d807e57f2964c5eb030e185c32252b98e6a50d2956c2052a294a464488885175127de09f84148f6327dc3d895cd1ac946e620591b8a47315949d8522780760164a8f4ecb83ea21fa425c6291095399621895e09cc71eac0564db3809601ba273c03b09ce13ac03d93b89af7143cb3c4d27830a308e30c94c72baa1b62555c6110062067c2068a6a940b0ca46a54a038b8617143774a019cc6102c73249ff897e130c6bd49fd89ca59724fdc021004e02ca4fbcd270f6220644078d6693eb14b455542d385a60b54a3549f38976130c6bc47b19a4e208440d88151bb50ca63d88db28603199c10694db060206c2193c329064d27c620289068e071c0c88d870f223d1c0e37e87032231269604d8eca8f231e444d2490b8aea14cca0c8fee900b1de4485479181420f241e58791099e12443618a050b9249242de89ff140627dc3ca880f0f7a3fbc29787790af226544cb864b113a248c27a87e10f5e19fc3188f7d229a308a3c8c021004e0bb405987912c8e27c23c8c0a1134a0f241e585d70ba21bbc24884cb13e6131c4fa849b0042009c17680b3140a27f41e385db0b92207c2c1959d0f225bdc4fb8995079e4e24342957114011e46050859b01da14fcb0187910b064cc4b7b834b0f7620124d2c9fb244e04ecb2389a4a44f27ec09f89f086930d24916521f80f6123c02f95b4a3bb1cf4a1a51d38a4a5c6a8dcc0332e0933662fb9724949f12cc66c49078072293a42bc57b120d17ce2f9885687ab00e41ea45439032150a2f7c5ef2e95419e38e971e942f586cb0b44b18ae612c21ebc5f707ad25c60e88a1683d307a44b8504b84825b8a81ec66b2b0d0ea62f983a89fdf203c9ae46f384761bca566c3cb15990bb617680a09f6307cca9d408b81164eba7d0c08b27953df698680a09df755dc0504e9984be095c20a4be1846a49e42e694a2915b2f844564ce58b16564225ec4bd244d3366297923899a312ecb474c25905e589a1f8c4e707e1300640795a082eb05d40bb4bf78b165b22566d69f014117b640985ec94fb0d7c9a543d780720f5a53dc80314eb4ab46744a718c4a5094a894a6f82e60bba535d44702a929562c6858910a9293e2fb943702b128ce02c94ac94470e2cb2383909443010c15d847526923002121c243294928762f891de942f07f403c950e942b3fc47f487a71fdd284610682172121282e56691269397272c5058fd5031a4042505c187030244424e5d067207606647d749b9939626e4b54818903223f5a4e5c9cb209606540ce903c93973ea47d281a31f6126e60c08187184926de2f894a0920f128c67248c18b5a2f42418c54100e6040a17ec8c105f9161e5a08b4f0ef22d322a6cb1b16261de458c44ab8b8e4c721a7c82b06ba4dba18ec31d104a2064554431d94f62a5a099cbf7152d02862558587063a15340508133069e1724a2c8019004e0c2c04b95b103da0f04406813b0b7f013c53145879c660c722a6d597026512ae0508133024e0d3c4dc85db004e172401084ab0b7e291451c95950f1e28d45268779101e013c05a8a2d013a3df4ae88840814304cc09c854d026602848e2454d94e20c76099831d0b0e20c4483883d0a99241e0509597107d20c618e8a150b7f04e4099458782660c74609854d82762872255c13b0265129e8ee89b7237112064078a4c826712ac2ce80ed094e04cc29f8a20826712ac25395bb01da04cc2ce834f13720f2c2738a3915321e5440d8893180616fc505848113f60d2c17b85290a76150450886d3150229444cc8cd112122a5c5198cd8894f12ac099831d14fa2872241c907132e30aa099c4ab25920c742558133069e26e40769331244a0d2c04c8483142e15345114483906212aa099c133069e26e4253813f149a1e542c38a450aea56ac28b8539144e120cae389f08b0f161c53a44a7827e0d3c4e584a70bb6172453a878f0b3e210c0998a35148a1de45278c0313e1272e09f8a4c894f16344e5859d2af6129c09f8a44894f04cc4dc834f0a662954b3689251186129c28b9325268929562c6813f1459293e4dc85d70ba207dc36986f723b92846369835d1011272e5268a6f026626e41a785332cda24a4491859d2af629ac79f88931421129e44984a6936f13cc7d049a794aa293a099d575069e206418e8a23069e2064412880d02662aa2255c9cf069e00a400c8021004e3bec4d3879909563a644df8533063a) (q (ReplayFast.packedGroup 6 0x400418f819b14663b9aba8cb4b0d0a2cb2b13d7511bae589c6d45751aea2313c3428c34aeaf171c2ea86b8aeab340c68487791a155d4e0e591fd0ffa19e442c57518d0e1a2c6d24cf583163eda537c5c719e91e863d08a6ea9870dbc9da4c9f81363d9a640d4c3077931ee04d8c9e92a7254c36786cd18f5254e6a886d3190122f64cb88bd12a55b6e1b4836f1971574e3de87c11a554fb612e96da985720e4abe4a7b8da6128c04f95d2890718e429a84c10f2a29ec24183ef185623d405f841294ff29fcb588b508f6f1e6417b87b6a57f1e549f692bf25f5479e1e791e6ae971aac8fe429985324b4ab98c16b2baa1b5aa06c03728195c963d590f6985718e4615571f855257bab8dc5f702b55c46afd847898571b34393895f1206230c6154c5f893e317a974c04325d1232e18588caa9fb1864bbc44519f7211420dfc7d1037d53de2f294fc9217209448551d38e0a53da61ec52f187935b628d91d28d671acc6b6570783265c1a9f2c3c927c9543e018950e8bdf00cc2f7525180864942536c08d14d918be01d862ea7e315049f8570b8e7a5d4ab45c4492eb902ee2ca80ba9b4700d46d1492f832624ba5f5c03f17d5258628f8960a09f3ee482746ddad161b728f1c5eb23c549fe93f87f6a9ef084ca7b528f80d24a3a8f7c14d23dd4d863089360a6c71e849b1477f8efe10f29b1c5210f3e4d8ab82c47d0432308a64dcc9b15d6027c59d4339a68e0ce2b7bc29d25a533a63698ce8adcf2084695560f8b361e84b07449d888612729f2c5c90bb64f926d0c3c9079636829dcc1ab18a14d5689f908f04263d3a1aad4f906aa2bba24ec49d26a921be13a886e8673047c1c383392771526e39e9180a69b485c9a64c318da630c4a4d56e39926335c0b28bb098df124c0504b8998de05945c4565d8d0a5972123c14b029a091ab64c8510d711046296849d08215ac61ae835f15d153e61ae94f8ad530d641af8af6ad3f0d641a98cb8a7cb556c1e593e501415a66137825f16f1335625c84ad19a95a3e8bc8ff7030e4152b45c35d06a631c21aac35b06aa2bfaa7cc39306b253e45704f6b866202e43698f6aacf3131c99b40658a4e05740325201823e0e1c900552b8bfa1952a6ac3892ead1acea6a952b105a20546ec46a18d661a82b39c3cf164d59b68b6839d228539ee7a08e7b20f1598601d92e2acbb12dc392565b82722d22b27cdc910363732674c09f19d159360c08ff685d71e7c17549658c762592595cb2b23f9591617c92feac4f1a2456e5621899616c2619c79d1865585eb0f84dcac27159c2b48332a7f313249fc94672b4129d640586d3013e29d245dd77306160ddc45d56038e0a43da53dc6cd14f557f626096989a830c1c92682b70c0e56c252ecd4114ba20646ae55fb8d325d6a6e9d54b12d5368624c80a09a83208452e4b2b855607d252ecd611066374a2d2ca5d1a82169409f8da094bb2974b238b2a94bf07c41424a5d8b4a04ec6d045a58b4a4a9c59545a5982657ec09c8d41266a169452f8a5d0616525407795bcabf704e46a09505a53600ec04b8117126d3d2611f92788fe71fcc5eb4cb5a6823d22368d5051b8a1b4465a55058d9e5412679ccf307ad4c6698c8e86abc3061c82455d79dce40040cf9188ab9b02b4ae695d699675784419882119655786654881b1949575e5cd8b9710322e7aae6c83310362f3a686cd0d1a0a20646844fd9a04e06040c294569eab156c19b499f933e3f640e98f549fb33f647fb55c78eca1e8aadfc1d320f9515e75e81d31d51081e85582071e6550863e68336a1071894a2b4c1998323fc47ef81a11d29306660c8ed7032a3b1a60cc19b18313f664cf81cf1fa93d5685281cd21e925aeb30896b1eaa43fa4b5c96b039e3f7a7dcc3c907961244050485990b2420c7dc81cf03ba3f127dccfd903ae3ee2841c8592842077c8414ed1853a3b42adbc07f2b6b4ac433c87faab5f1b9c326875aab5b1244a4e86e91f42124aad5d30d0869565603f975493eb15dc4fa4fcd9f9a3f8c84781cd21c53f367e6907703b23eea7e6c1d3039e3f327d2cfa31f4a073c7d55027a04e40ac0e69036a04f07640e99026aab71ba4050955a9e575654b338ae906d22d422c9c5931e5556862b394912611565e101902aab2b599c58155918a66168aac5c4492921561ea0b8656a677170c99d53778b5a0ee2985c5ad10fd49c608280eb2b9d0fb61f68412917722ec07891f7052e4dda5e9c4c30e51047602a80b9016e047499742fd857a0bf25b9c15d29dd1fce5e98639175516b62d693b32c8a16b62d68b670fe516b63f9830b04f209fc94d846126162d843da81ed03e2025475082af056e15041da829b05b616b446ad3b7256d16b605685ad09c21e3c50184971aee2ab493891c88fe70c2c13c827f04a62dcc04881ed012a0adc46a839129c60ef43f9883ea9c70abcae78125003a538a5b9c58306164bd40f68937022a573a46acaad11aa2f2409d8abe955b2ab409d8b7891ab51645b98abd155e2b1455d8ab709862074295946111aa264a5b9c13b16e62f3c5d88bd10d9e04ec4c9899912c64b1499f8bcc91934ad446454fb82322ece3e694fa9703130c25c8bb296e704ec5c04905920a2f4c40b8bd686cf0d9c5b953afa5b64cfa5e8c5ad17a22f2c40e8bd896e307c44c1436d86da4ebc5b8557b9082) (ReplayFast.packedGroup 6 0xf4a429c03d13d11b7e30f93168dbb199485746bb8c064e2a30ec40d080e4624a579176873f1aec338896a86af3b9c80095d7030a17e4939905e835b304c0d643559cba39844ef807f02150a5605e8f6684e3133c05a421d9dce025c05f807b1ecd06ce82f865f184506bea7c835706a906b60d6821d112606b410e8c03035a0874add81ad035e4c4c9d941af843a0c34b4c90ff0502072c7cb81e303da07c48579001231e0a5401a88831112498c4389745036506b610e81af0359014e30e805302d506d698e905e835f06bc43690fe835f06bc13e8271036a45b4bbe835f2f0506d60fb86f9061a08b41178221044e3d9c8c890af20be01e43338619036a229c46c809d0db109c60d7827d162a2d4455e8271070645b41cf8307228509c6129811915ee5aa417a916d22860ebc11088db118622cc5a78ef1055250820d7c1af10a60d2c08c92cd23d650a458a8b5116822dac9628b4e835f5cfc0d782712ca23d9c703905f2dc6013c05681652efd09c6138849d86ee5bca138cabd15ee5b540b28ee720be02f4a5241af95d2324c0278ca4835b08740d690ff035e09664378d6304e62e5a0d7c1ad2ad609620d6c6dd04b206dc85781f72eea11ec0e58119061a09e424e916d240606b411882292322417c30c81af114e236436f827106be5df2138cb4f2ea207c48c741ad8dba12748978567036e45b413c90af03ee5dd423d81cb061a3d9cb0f8079035a08ac452905f10c601340518c1f04e223ca24ed775023208b4117961f051b155c0924259851a127487f82591ac6098c63f4853a2da214c53f96051ad1214e53f8b14893b0a24146c28d21fe214c94f95c3009e09cc6ea428d8dba16b41468f672eda0ddc1d88e0703da0c7a146c49d051a13840629180893b45b41de812906122ba457b836f16a10a361bb828d0762483c24e46dd9cba39849b99778893b0a140bb85ad2ca2417c0b28af6843b304c10e434d819243fa10ec21d0dba570436e81f7043a279493490ff093a0d348b696e90162091411c823f232242bcb39905eadd33d9c93496db818643fa24ed26921fe59040898d691a863414662836525fa030c8b6899513323d9c44e89090162091495b8d4f019e03246b3849d23023b9c2bd96e91a6a19fc2188754ace7199c30c826f04d2033c064889923023b9c49084d907fe109c2189177231217a4a66537d8396025a934d3b3045a4cc236ec21d0dba43fcb4c92688dbb08744f2937d24d21b748b697852db6044cb1b8945259a4f0c8bb96732f1a4604065975caf1b4b348ee874f24460b4493c91432f164adc99d5269af0a5b6c9448d691a8634141b487c72512044c9668d591aca15dc9348995113a1f949618d66a6fb08749be96daaf0b5b6c944811318e232a463f8353259a32846528b6b2f095b6eb2396daa627331463f8e0726262e5abbbc1cb0515588629e962093cb304c4f2569fac9600aa4f2d775043a591c4f28d631a3a37641a9916d2d3e0e24bbb569fad3e5b6a4f2d79313ca5e348c096472f1e5dde12c9776af27591cbc691812db602c40628f66af1f12ec6a1578daf1a5a7e05893b2869b5a7c691834d19dd5e36b2396db01f2138472e933127661504a1a931b2c1e0a2493c82d52f1a57a463f56db871645b436e83612db631fabc6d05f23220814bbbc28921fd5dd626e91812eea36942518db8aeeb13748c084bb2eed0d866918cef06c232a210ec21d2ee953febc6809b29fd5e36588809f15c95e0e6d5804f1bb95dfe66b804f19d55df66a1804f1ac95dd6609977f162a2d445a68b0306a656e44ce88dd2eea43fc58a826f15795dd612983af05f62af2baed5e31dcd0876609821c90db033c06180c923023d9c773805500f621b210ec21d2eba09f494a575d9e5645b41c8973f86120f0413f973eab87570c056573fa5362d8401d85412e6e025ab6acabd15ee2ba47389312ace7369c6e483cf1b155946094916d0186026c14690feaa7354e40515447966259cc5a24ea39d46351294fcda504c6324a429cb4b04c62ba210ec853253e0874bbf8b1516062d441a9916d071a03c4a23851516c1511e5968b4b1cba12ec8c084e12daa1372a14c04f2ef90876a1488531cba398410e858f256e4a6c2b5803b26c90876965821d009e5d7210ed6512596377468f836b22da37541c88ca506121b3c9e49143078246444cc82530b5a280c93a88a9013646240c8821ca853214c9658b2d16962d34a148ad70d12463ca569295169a5cfca238abca85350a4b28c279252950a69658b5116063cac574916d24d21b3c1c889990612258c1e085ad097623929dccd1f27723292429d4292f06304c5a88b4f16062d2c4299751130a463c461967b169a59441df5429af06304cbbc975d009e37746ea8d1f1bb60daca148685130a463c461967b276a0f041848ceaaebb36ac6898da52eea369cb24836b0a82266c8b686c12eba2d841c8575d86fa09e466b975d21fd5e0ebc18c1316a22c545a78b031696214c1a9898511864d145a6578398265dfebbe804f23d55df609c8d42aef31af4b13918eaeef13746cc84af23015dd62708d7909824602739c57b2dd1341e7398b9086a35dd468383511add5dd658b8b5706a62c12683c35f06d6341abb9c0c31ecd5d9e87f80c91dcd5d76061970890a72d3ca148b2c8fff1ffc429575ba286)))) (q (q (ReplayFast.packedGroup 6 0x1aec8bb9729299a24ec49e9277110a056405f81cb12d63d9c9e392ad20bd035680090ff0bf21d0406a81cb073d035692891770bee167c3a084e107fe126c0cb867f29420f5448388830ae2559493b9263124e02fc47e8f6708c62794223919126964ab4857905f046a552a007c1ad001e00ec06a80e303da231c04b924d23265cdc8bb83ff1f2e13cc309c3a9006e239a071d18f1cba398480080e30c2646240ce81872286417c07e805901fe1a3e18387c48c27167c80081b3230200ecb3f90af03aa17c4a4391770072116430983ff2f01184ea43917708b200ecb3f90af0cca0a54af186f90e6e3d9c348923d232106ce01d8e5d1cc203648c4819d030e184a0abc2d90a4d038e8c7803b2cfe42bc0ea85f10b3e06cc8c080e323121c4434783ff17021d4c519905f259224f444281568d1f46248c0918f007659fc8578665052a1d4caf18a330daa3d9a0d9c03b2cfe42bc0ea85f10cca03648c481b307fe109c8bb88f302b246444468921251506ce06c9189007659fc85784e10e7a464430895e300ea3d9c02c927b20bd03663a78cba81ab003c8c781ad0b3e43fc06a80d9036616e21e2c3d3006e3e5a0d9c03b1cba39841e290af036646240c681a30c27417c8a18059036b03f403a841f085e52620d9c6650862399427084d92bc6016437c873508f63d9c82f919112e24c3ca7e40d98b3e03648c0803b078a42bc0d9875d170106ce8c090ff231e521c8bb8b8108b21d6493984ad16ee1ba45d740d9a1fe00ec1e289df01b20ffc21889e12ee5036601d83c5215e43fc8c784e109b211ec4298f6701b225c48c4875511421b94374924f29de06d206cc6f92a62399439a81e700b2464491181b281ab43fc007900101aa06540cc81812286462482f83072a2503568c790ff2002003c0d680d901aa184a30ac0c71ecd00b631482370059184e87f85b9819e460206ac3ff03b617c472d8e5f0936109c2189177231200e40ac83d50e262224446852b2aca21c442d8921124a191432485b90c261854347891325ba035406f40d9a31e43fc80081db01b24604071875d052b12e44ff40e3a90e45dc22c84bf120d03662cf84e109b2463c01d90ff200211ec06c87a52db63d9a06cc6f903b6521c39a91772322056432f8883123e53f4017d62b20bd003e0d68ee7052a010401781ed24da46240718193034e231c926926520be450c8c991770b86496c15383c300664c54857912d1f2e3d9c0a2807901b2179c024800e81c73b9c2cf918f01c60ffc936918903da0104b3f8097215e01ec7b3887f0dba417c105935b22ee182c0208a5518211b760f68041012e006c8c7926d23121794463924d24ca464c8bb85c302f608ac8c8928b127a238c1d48f968dab528c82f40e3a4de45dc93691890bca07b4020967f012e42bc03d86651ece038c1a6c0c12301038e27084d90df21cf436e847b232224ec308821327e500be14a8ee7035a43fc1a681a5034246248a185ff054e0ab47cb912d23262d9401780d922ee13cc071806d10ea23ac1d4434d80820d340e5966913bd19ee2c789832b6d0d3687f8ee70b3e0d342f790ff1dce1b541ff867b13c3463c8c485e521fe1c4c020807b012e079c8578665112e417c90f91910eaa533430881ff09ba24ec23d93f2912f07e430b86451242226236ad0ff0daa3b9a3d2d45d09c10d3687f8ee7231e17bc87f8ee70cf6167c773834d07fe49448bb8033008201ec95c91910e02225c82f862524f21e941e580a12bb2278244bc04b255a217644b87d790ba01ba3d2c14900be5a7c841434d8cf617fc27084d925721be423d91910cbe0d3482f86250cad0d3695695d529f90a5677381ad052a0d3236ac4e109b2516c33dc0bf1ecd17be0669180852b4004773918f1cba398414a81cb03aa42bc03f85ef2bae06140cd905f2286189410f95352a6e042c0bc82cd24ad17be8c79001052a0754857807f0396520c8c885f11dce167c2f783ff0cf64604b3f80431f2e45dc36a91891b464a2a36ad67f008645dc1ff807f290646443a784dd08f60a1432f81f70446087c7b3905f1a4e531c66c88908cf7075485781cb093619ec0608f668cf701fca41839b044619ec97284848bdf463c2f8859f0bde4604b3f84e100863e5c8bb8da30db917be2f791770c3b010cb3f45ef8c3a463c22c8ba0852b40042f88ee70b3e17bc8c08bc5136e36cc441888d24a2010c48f885b12424624b3f90af0daa0ffc14a46d58cca46042cf933909c213648c986f90e7a11ec8fd91910aea1f5c308928b23f2190c36a853104221e944c84bc5a0023b9c72e8e612bae06140cd874f20be450c26e84e10c4a2f146b683f30a4e0b642559462852b4a2c8c891dd05294a2e37d94ca9b6745dc8c0859f1dce17c40ac888d12421b7427083ff09ba0fcc6d98541087536ce0ac888b10ba00c46d9905f252e0a5236ec6f90e9e1cf48c491910816532a2f7d0011dce3974730849b0bde45dc02186dd2bae06140cd94af0bfa10a420c905f2286579c3128d6d25160b6432996af0f8a09eca9e46dd808617c477389b7111a216c25c84c32cfe1b7434845efa00217c47738031182e17ba939c1fd03f23d9c121905ea40718140f7952e93cb1cbca1a48f3a3ba28cc7b3905f11b7061c452d2d710df220c0ac486d83ca5b3c9b994692cde481c2324863880a) (q (ReplayFast.packedGroup 6 0x3c30f872b046e072c4b5903d293a11dc95887cd0dda1fe490291f2846f003c02880d521fe08dc82f818108aa11d48bb890707fe37d211bc72b0c3e19ac6fa8243240a1bb206ac05323020144bb3800f1f7203540e58237053300f4a3742378396464487f84551cba3984800896b08ea45dc01c85f7046e46240cc840507a65a5ca66423788ee11ac95883270ce20534aa5807f007611d42fc80d7049e0154091896f2cd61f343e786231bee5a2c99340d78bf20534aa580592a265d3c06b40d580a23ec4029918100a243fc0078455200203548c4819901c711d44f8917681ab4004029918121fe035430a40d780764ac409188ac81ab43fc8c880512ece003c22a80d520be060423a80d722ee42bc48383ff07a9035e0f5887e81ab014c7dc80512ece003c72e8e612a2618940a585f9007601ecaf180fb084210cc32985270d321e7cb694053836201460289181231e03548c485e521fe1c4c0299767001e115406b80e320be063430b82370396277ca4e8614846f031c1608f67215e06ce0f3949c81c7463c87f82430c523d9ca778237215e277c0d940d781aa01443ae918121fe463c8c4871300a65d9c00791910cbe035c0e589df00fe038c82f818d040a113c7b3858d06aa08e41df8c9881c73ee401e814900b200ac93285c32c9605f206bd18f2322197c0288fb901aa460487f91890e265d9c029803d0292003c22a80d729ee01ec02a89470056247c071905f031a53f4254936081c7015401e8e5d1cc201d4b44854101d602d414c87c480a303540299767001e463c8c485e521fe1c4c01e84551cba3984237846d08ce45dc02880e30396277c03f828f293a3b3433b905f1ece08ec0e3818d263a42ec08c88911816238c3e7832d05ce0ab48c9835985063e5a173d16d20be44b415f814922860b9cbc58a0d0c12556a071c46f0bca43fc389845501c6417c0c68617058242bc0f3887e81c700f40a48e5d1cc20164a9282430c5201d407894ef09a6131420f842f04820284293921b22da257416c812306a256140714051a2ee463c8c485e521fe1c4c72d8e5f23221d5432f83bb20be063402881cb13be0d5433d8359055a464c27f923686b301fc8c890ff20be08148c4818d1cba39848a183591ece093c85d8c23064e5e2c23d81c72d0e54fca274359a1fe08e41e0966d17310146102818d0286184432f83c30bca1c4c9b094f70812100c4a3894b10b649dc48f85c1127e22bc0b4816b0dae1e6c3e1864304ee0d64028939d2b650eee01e918f21fe016403a83ff0776072c94a8c9887771794a7b894b24a60f1206ad76700a60354a98402f886200ba160c66503f24fec44c4053a1fe014c2dc41b38cca48fc4b840d78c2a4602029d18f21fe40040ed85f12ece003c22a8e5b1cbe11b48bb803900a646243898199143a33cc444888d10e2216c49085b30d2a1a4432185790cc2198c3f28985131a245c488898101ae037a029d0010072463c87f81db0be218c4913905f030228744838cf311062234296927710b652a48c88ecb093601a472d8e5f00fe547c7b38203009a5b1402981670c36104c478891305860b048b686f3225906c6238800e835b5ca497696972515038e87f966d0776105206ac095001d00be39a86de801f06b400780d5005e038c901900081c7398472e802f03e2035401d809703624624040807b022e59fc85780e3230206cc398967b052a52b42c79357243506ce2f591811ece006c72e8e6123221c1423e821323f2255c49f81b3033a061c03a914320be150407e868e8367184432283ff2e6d06c63a185f914d9038e01781f101aa00ec04b807b1ece0204b3f90af0b3e3974730874901b206cc071967b09ba4624a33961f22ee28cc01c905f0c2e4a4491d402f9f6203540d8918121fe00ec017809700f61852017c0d50362460480090ff0076072c0f590af005e462438f81990cd20ffc2f79177078e180c52a86d50dba417a36ac19903f21b5236ec14b00b24efa36ac5eb0c2e4b2449d893d24ee22140b5800123bd19a60cc8d1722ee10142f7402f83d642bc0e5948722ee00bca3c9190805f3974730802f07fe108421985ef032a06048a1905f273e03f429345ef8972241a017c03b07aa060401743d5a822220c93192992bc63d9a0d8d00121fe00ec33f859f0936179c8c4819907aa59a404b90af12d601dc03d85ef1ece46440fe872f271e138435e946707fe06c21eac59f0bce46240cc849b0cfe072c0f590af0bde4644397943509c23d9c1ff842703fa01e40d8d17728220f5448388830ae255949318927036223f433484628bdf179c8c485eb033217bc1ff8427299a45dc49e8885282117be0ff85e723121c1c0cc84d91a2e11ec8bb91f911da50422f3c741197503567d880d4889f11f461140e383e21d24536809681ab03548c080cb1dcd035680080d50b3e1d245e284e101c613721cfd48128bd038e773803107fe0fcc7308e5d10da59ec0719189073e1804a33919322ee3e5c223cbbf182a179a1cfc1f11cba3984536809700860876a1e883081c707c42fc96ed05224644227929720be488c025885d29b5035606a804103e6087487f40d59dce43fc2f78ee721fe40040cb80310b3e03548c485eb01c60ffc0ad85eb032e223449080bf299a3d9c4f2919081c740042f58ee721fe065c270872f2322) (ReplayFast.packedGroup 6 0x28cc82f861702a5051e92691770326069c976905f2286238482582a702c23e5c8969465028d08de0a0900103da05bc85785e508aa08dc7738a3320be493430b917705060a0414286f90e7a4604202942d1ece5bfc750428383da49348bb88c7232628cc82f816f215e4d9c7b3923b1122238c1ac4237828240040f68455046e417c14191812e0e24f447192ed249a45da141c16f215e115423691772372082cb858f66846f08ac1218f670182526c142414182de42bc332845503aa05047738a3320be061c519905f0c2e05bc85781d50cca179493d8f6704620154a25848f23021c4434894c1129505062f284552a1e222c446924310b64bb434891770e2211b48c040e3808e014400780e320be187c39b918f24da40040b790af0cca075411b975b030a3b9c1608f6712722284141803902810b0639b823100aa578c75087811cca512c215932f0892156c23c4237a4da40040b790af03aa187c39b82371ece4b5c44189b702b23b9c141d177085654aa11bc73704624c2c144416f844a19dc10040e3808e014439b800f0456025414240d5a6924bb2023c0471f62011c8c8800f200203548c480e320be11c423a816b230245dc9218705080a250c964416b8bd611542388475230245dc01c886281c7464406a91890c2240042f5804700a2003c22a80e3215e11c423a918122ee1c1401c840507a62384921891f1286474c3228f670506575a071c16b008d035680080d5008e4644028800f08aa1d0c2fc92a320be038c911847108ea11dc8c0917703c23b9c957933702860a1418f93671ece11f42d7816e83c317dc01c81850096101cb8194bc835b1f3408c896e82df2ef42618bba82d7014410f954a82870a14145936707620942071c051008e1d0c06a800f1cba398433880e31bed05069258d0081c75d8495840d5808e07c40284047a32201440078455231e197c06a81cb035a038c857814503aa4004020926d118e0524ab9952f2312464c92685c30bc618448bb83c3008e05040a9905e8283463c8c891890df6016414194ef00ea05f47b382272d120c1c078914312ba5e2c97c8d82808f45dc1e1918f2322462437d87f7232611540a1905f24460504023804d00ea3d9cb4493672895050e02c807507a24be491b40e38396463c32f845501c654c4a97925b249a46242e285e30c12417c8bb86110736464c0a183c31ece013410c814102a706448a182a702d63e5a0a0c1430df6184432f94bd1b022244499891b0ee21a32071c1cb231e197c72e8e61200217c403f858d0216088c10f8f6720be038c8c486fb030e078411b917681c740042c681cb00fe3974730810b043e417c30c82231ece0134110916d03ee17c432f84551cb6397c1608153063e038c07f80fd2302505c37f847d0db2255c4aa924f24a624cc0b7868d05860b1415f81412e7a45da0a0c14107860f5c1e9891b0a5a1dd420087bf0ec50b062f8865f046e45dc0f0846d0dfe460211bc03929c906b606a81cb2322463c32f8051001e11547738237058242bc0a2926d23121794308924d22ee5ca40d680331842069c463914323260a9c3b0912c85833b9c8c7865f00a2003c22a925b20be0b048c485e50df6064c0d681e19cba39840f042c1a4da014211bcee701aa072c8c8918f0cbe014400784551cba398480085f103aa42bc11b905f030a0b048c486fb035a078623681e123025c147b342c1a32206148c780d503aa42bc01885f103960b04a728f6685830534028800f1cba3984111839b1f4217342ea85d703c20a143a7858d2e210786111807f03c108de8c780d520020754857807f0be23b9c0e5919100a2003c22a8e5d1cc2087c11b91892bae07840d6cee7035a45da11bc0d50396463c0ea90af00fe014410f81c50b9a171494b8f670ca61d3c1a641e188e6042a06ad191231e197c028800f08aa03548c486110df653dc4a3894b24c6247c929823705823b9c173905f03c242bc9119299299e1b647b3807708f6015496c944a83c30784304860b23260d648bb42e7807a3974730925b00b242bc94c8f67262a08a403a8e7101e215040ae42c1846e4644007845529ee252c92992ed22ee01440f6924c846f4644007845529ee252c925894724c649dc02890012a1e3b9c11b90af25323d9c141905f030e001a141c22900aa512cb4495e2846f003c22a94f71296492c800823720be061c50e80351f2d08de800950f1dce014410f80090403078c9ef40d580a249b406a416ba25a0a0c3b093e281ab463c8c88051001e035477390010be2197c22a816b215e08047b39299114e216ca13869123021be4b5f42018be20154af18e6507fe10ac8c09177284e00e442683d282d740042f8865f08aa397473081e300fe163408581f70446087c7b3905f0c32038c8c086ff284e11f49f9894681c71d3cb5f40d5a00217c48c8805101aa42bc071905f2446012c0c286192e5e05aa071c0310be24a5c1008f6681ab01440f180d520be061443f40d580fe01440f1800f043e21fc0e095330336450c16882cd2811014e0e5926480a3014c7d88050800324ec49e927711c605ac00083d280a70354029918100a243fc0079001046e462438f80e3039625ac147949d08ea552c82f8f6722ee07dc20291e281c7400487f823723120664029918100a2003c22a80e2846f400402880d50cd6))) (q (ReplayFast.packedGroup 6 0x3d6c10583d28f3726043cd895d08b242a47b09059291a3b82499d171081a3b6a107c20f12652786a5d8981880a101c76f495da30611648b843c5a49a0a9c1e24179801e0c7c05988d512aa09f413f955f29ae09fc39e816f04fa1cdc4ae8c5b02f221324b8c0c511c525b625a84b9174d05e60bc84b9179a53b45e7495d98b605bc3ee886311ce061c1d88fbd1fe608242014955842a003a4a6cf5f030e3c722f2c5e50bd63fea431c8632305252e8bc8ff7033e3b7210ac8d50f61083e1078f2d04123cca107c215041e40aa4a3c0c1127b3a1c770893983aa3ab2499cf5920a2082c85048e791ce1a02497d55f25865aea426c84d22f5244e4898ff91d0e069c7f149139226066c0ce8ede92372dd45bf882116f1244e89d819f1d9d23ce8c290a704263d7a059c8d5016523c605e80c5000923b68508ff303aa459a473c191030e3f8a0bccbb9176e203c5da401182f205dc2e1801124c902ce059831f001e07b4020967f2abe025c03d860b04fa49942e1817b115f217420143d396f62de44128b7c878b21b41e288af0326460c8c38f9307a644a2457d05920ba3e041e99044915b22b40cf8ee31cea086c76c48ad9ffa3c7410d8ff28f4b1e949e5487582ee05e400d95428167003c18f887501651f763ee905890eb09f43d848639ff2075485347a590ea061c0c98e8686ab462c8c18ffb21523b8482c85eb125d02ce059800f063e218c1aa88ac8b67269457643558b661d4c62d88af11c6557c201885d02ee05ec944862d0136027c1aa84cd16761e9459e48e391323d82457d55f00f65aec04b9289002a381c201821d07620decae748ad863e218c14048999e3a075479948759ff23b7c0c2905690db45c476d819320a50876436821d20b60824855486da14245a4106905090c70c7c13f860a8d03415c7d5819d2091087610b8211205502ce18f81e3001e1ec413e95371f4216cc3a98681063e59fc021803b0166087426c468184fa557cadd96ba81674b8c24c405d9f424f1404280b300ba0184248920b017116ce3a786f90b66462c8bd8ffb0d0242a433387b104fe09f4aaf8e5920b2218c7b0970503060c2c89e486384fe557c13e96472d751a062d98ffb0e9e45ec8c586f900fe078cb3f955f00763b84340827d11be0804a9b8fa120b2197405981852e0a3d82340cee10e9e45ec431822301823d822d9c74f0b661ec413f827d18b62134aaf8c5b0d021934201817b10ba1214b5d879fa7a6044c1464681a95e214c22c879b097e36ac3cf8da68b671d3c03f81e32cfe557c01d85b304fa237ca9b8fa10166100c4368681102921b682a8e9d01823cb2340c6811ec603047714681842e08643408f588ec30614b8240b3aa2a02cc248852324151a061d881008b6759fc021803b03c6316c3a786f910c607dc1118221043e16cc340868b2bd61d8443684591fea45d476d8f5b08fa349a436d17d000a3fdc400818517b5218e0f1828090bb217482d902b04263cb242ec85d27ea08347b1485da1560864799485b992212b464948539fea0754851484da14a07547fb4827897e12a46cc4815a2fa08647ae47dd9f56075481547d98816478a208cdb11b2a37442088dc28f9f061475e47c3a8461fda3d2c80f167d1e7e4078da88f3735e46be88251afd0c7e46a831e8eeb1dd40c0818d1ff11dd67d5819920ad1d8e65995568ec3415422c90528def072c0e146f1a9be3a641328b748dbf499492686dd8b86171437a86f68daf167467846d5a68e489234ac1e71d9904de9a381368d232e5c09d8ab283fb494c1d441f983fa3ccc0fc8f2c83fb07f4acb468f8fba554c702431f801e4a542dc4147828e0c7a2dccc130f6116ce2dc85b287cf0f9c5cb83e7173a20945cd46698f62011c331d575153228e440d8a8e8cc31864b984643816a104c4a6461b84d228f230ac81916b9182e3d8800e8be754046564161810a05822f7c0fd078116e62dc8dab102a36a22dcc82d104236d22d9cd491a96204c6a145afa0ba414c2798f8089ff32ac6298ca2889f06940c590568827017405a43c5878a3b9473c85f31d9110265bc8b7b10322dfa201cc45195253d46534401aa9e5c4ca598de487cf0d645e5882d17ad0f5e4098bac87ab498c00343d38fb217ca1e2cee10fb23b920b8c1712d3d0eee1dd8edf034244ea1ddc1a503463b3a1cdc0c918b10d6641388331799081e10381ff03fa3d8a1abc1db23050d5626c834dacaa12620dac059007606d218fce75018e3b72173c2e71d0e06947fc42e78332065c76f42c59876065c0c08e9c8587033c8bd42c1a66208cc96942838bee00e41e99697259108de0618f6083631634085415382a643d20b5c3ff07cd058611a8ba4819b03348bd415381823d020a3c0cd017e3d720a0c0d301bd038e05e8f4080a34f9c023d30912d9003e0718fb1008e0144071800f200205040a38ee71466417c0c394792311051e800866b0e6201a40c295d706ae417c30f9297240a1bc20a0c0e3008e014400781531dce05040a390af1466417c800846b02c23d9c0d891890c2e05acb80923a836319ac39885f90c3e4abc24986ec82c307c439882310509054e0a080cb2301051e071804700a20894aa541418362038e0238051001e463c07191890bca11540b790af028a19940a0900103da08dc463924d232645dc1e181471dce) (q (ReplayFast.packedGroup 6 0x49b4aaf828b10da4a6a024c05d00de01244aa8629003e0a0c18f8a33001e18a4a818a0307c2194c028c3051225012602e8051063e012400f84dd0b3613844aa806f001e0a14046809109fe585c6d085570ac2159c3fd806500c60f62032c14b1ce253bc21789612c1d018e1f0806312265cec42940638c4a3964a99842d087e018c03282d905c20ac2028c01f00ba01bc028862905060b4a028c05d063e007c4aa806f050a023427f8da100a1017618f8049003e01bc1158229041d01264aa806f003e003c18f81790bca012402e92970435179600f831f001e01bc4aa81790bca18a414184008bcb3ee418f800f00de25540bc80518296007c18f8285011a024427f805100b239c403a8541061203ec0824051803e003c028840089ff381c944887c80a3007c007831f09fe014446088530762244a028c14b0c4a01420bcc279043e08a40bc8c5a8507163c14143d7807658aa1d1d78722710a0e3fd86730ddd086e30f83310dde280c33a93570745083eb2a961681b3423c89e81d51fc501be4aa801f001e0c7c46a831907ae17941ec8283050a03640f1806f23ba086c107406f80de16b22f2c4e109ba0fcc5e882790bca5c2c0b7827918b61f74471860b2d7e218c38781871ff5182e05e893c8bcb481c968806e87c32414b8b8bce87af003c18c83d70092017400f976887b30f64652882919610f664178823194d086e1d8821a87af003c18c8049063e25541cac22f2ed90c6646a82d3803e10040074283850a078c142808d05062f4410787a526625b32141c3b1078a16b210dc0b30b59035626089f2816702ccb7d9048816702cc0c297891fc502ce74381831d9d01be03786fd1ff641640c28ee080df416c7fe81851dc5017602e917b0e1e45e202ec7150e36460a024c04922fa1bf48bd40498e121c548c5401f81660c7c04a804909a6017400f806f24d649343a98a330871007e02e80b30092134c18f801f04fa023c04a858d001e0a3c33d81c51f4254dc43a8be10b8a17541ec83770f1e100c347810b1caa380c10d8e4480bb02cc02484d3063e007c13e80950126163402e926b249a499436e875280bb02cc02484d3063e007c13e800f012a316c047858d00de520c33d81c51f4201743a985c50baa0f6423c878f0856100c3478939102a0304701810a80df0c7c00780b3011e025462d801f04fa0124269884d00de25c4a2296cc80df02cc04a808f001e316c18f801f04fa24e402484d300dd012600f80b301260124b15929a80930c7c00f827d0166024c04a858d00921b7c18f804902de1cf439b801f04fa003c059809518b6023c4268863008e0354af1897081ab316c3d28939081a2e9c1eb8baa80930c7c00f827d0166024c04a858d001e011c024926b249a49943a984030dea17142e394a708ce080442e821d01720dec08987d3247215b2024c31f0166007c023827d001e025462d808f0b1a1be406a875308da0124af188af25ea54da024c4551272012414181b11c423844724820b1c9d0a0e70f8e0f1c8e3934105c40b0505035613e809518b6024c2c686f90e9e0354af181791f4254dc23c94592e9905e64b8884c81ab025462d808f0126163449c806f038a3e84a9b921d00ba197423c81192e9a27f471095471cae392cb828e0480df032c426404988aa1e940378938803f02cc04a831f0092007c1158280803f003c3d8831f0fee231c059801f0b1a0c7c024873d116a159c23c83db0f9222dc0b7800f012a316c3ee82810e6e218c39e884d07fe1be40fb82312bb208bcaad88e311da053c8f18fe11f7a0c6450c84ad1435011e2c6963e803f02cc18f80490e7a29e404a800f05021b9c371801f02921f0c3d8401f809202cc04a831f05021b9c118816f001e316c47187b1063e05bc39e800f0166025462d884d14f2024c2c688b50fee159c23c93bd07c2011c4a3801f00e90126059800f0092134c3a9864f0c9a03540a6866881ab02cc04a831f0092134c3a9828124da5a240078c5b011e2134065882d25b225c2037c8630fba05e42f2861708160352024c0b312661d4c236800f012a316c04984550df20c7c14081f70416089c10f82292c56012446387f70f61012647688e310c605e449e80330092102c97688e111d6247c42f806f033e3ff47fd865f0c220e52105c0b31266024c10580752bc6016c169860a878b1a04473913b03063fe2169d3b30166025418f8281001e316c45a88b70cf61fdc12888c7071a218cae688e701fe0b4a105c0b3012a0c7c14081f712661d4c236800f0df2082c4ae88c707ce0f14080495d801e1e941f3420b801e316c33d87f7118e082c0bc49399be237bc0d8893c926702cc18f874f0c1629e404780930b1a4f9c45a856708f25d3429d8933170603bc07585d3005524ce27288b50aba561a456cffd03aa42aa416c31f24da1d3c00780b3012a316c7718005127a0884111867b1db239d49ee880108fa355c6e2882d1b7d205640a905490a722b48c28f5f043645921aac05f2895082e43187dd04160d542058ee084174d6c49c8e8682f3214c8b940b38df20c7c00780b30e7a1cdc46a817912aa09fc13e820a8f372604499420ba49a316c0b780412abe025c932807b0b86178c0bd886d0f3645e4001917b20aa42947ae916f04164d6a436c0750a82118421a479b88721e6c851905310da) (ReplayFast.packedGroup 6 0x1d9c93f4433ade610ca063c2d704fa01bc11580d7003e3ec45e885ef08ea11c421c80c68bdf0b5c06b801f1f6209f45e8891304f201bc1828433a95a557c0be42d785ae1ec406b801f1f6201bc0a582d72b9a054c01d867508665b94a0786a30d560f14013807f0f9a1f2498493b32ab613fe0b984fe85af035c037801f0cf6038c02c8fb1007658ac2f786730a821d6c238841f053209341be817d0c5651ac16b821b086619d43e242d78d56503c62d808100fa382491c91e482af0b5c0ab467b81ae01bc00f8bd105c601647d8803b086658ac2f785410cea0eec9f787c48ceb4e2471546738482527ca9246698c0a07cc35f44339c9e38b40cc8e1085c73ec40a940d780de052c00f86250bf219a43a1872b0e8236843398657028e3ec406b95130866108412682e305ca1ec4355930318b613a470485268ce7007c334872b1b421d043a1806f028e035c538824c8cd3007c5b4806e863f11c427040c792960c7c063879b1b111986645849f191119262e686be8c4f3ff478e82131f79179e2f391748be701bc425801e8bcf3d6c10990a28bcb552c10344ff871a09321e2c6a907890f6625184b91a9d0a660f583e0841f163c08a856c83f311c42f341e5a2f23b74205916e80df007c037947903ca2f440fc8fb1058907e65e8805d28f207c414282311f621e9401d85e5018a5a3c23896b52e4e557c9cd41e5803e0794355806f0e561cc47d883d883cb007c0f28299003e01bc398872b058a086c0f2803b00de007c3958731058a316c35186a9281e0f8400b807b010201f470492390b1e07e42b687c92ab610220f2c21d00de007c3958731041e086c0f2801f0d5201bc3958731041e316c397955f09fe24bcaa581f9133e2de425c8b7689ff007c39886e92c8252e407141e5803e3ec40f2444f949228dc4098a4287cf044c518429187920f2c63741e5803e01bc39587310be501be0f2805d003e01bc96292b080cb0194502881b1042369a0f2c01f1f620a4400f81e507ce11c43ad43e780de007c0f286a90ce213fc3d841e587ce0a440f283d9858a086a0f2c01f00de0f9c0f2829107b2086a1f3c01f07ce113a305c58f2af1113e148844f0be70b14ae6444f803e01bc1488671089e13fe13e8200889f1aacae683d987c21e92148c01f1f62007c03782912b060f62148c44f00de007c0f28671052217e435c92b10b164bd20e1c37706fa070a227c01f07b20f9e1f3806e87b30f6400f96e50f621aac354806f07c301fc96843d987b20f840bc8bd087c30f6402e801f00de079433882910b164ac423884751dd210fc32c862307c10f9e95896332a950f6600f874307b2560c03743d9803e5b943a181792b99083e1079037041e113c74e43c58b1e4d92037c06f043b3ec400f414387b217ca063c71b0e124612037c06f252a031c5e880c700de007c10d827f04fa1aa4497885d0811031e0a18179043a01bc00f85ef058a05e4a78817f2d7e0f1431384e71c06031c71543c589e2196421994168287007c10e81f107ce1e940a183c487cf07c4142927d2e6613c4ba3847107ea0f840a19367074603147968f1d03063d3a1f0c541086d0876037821d02f20b1400f874107ce0f84330840287cf092c12483812a2e01ecaf180b508425954a0a421d803e01bc1f0874304fa0f141d8821d08050f8635486970d561a8c1f094f102f20b1400b97272abe00ec2c7921100ea503c32696d301024c2494043e18d561aa43a1874904fa0f141f0968f076208742d08ca9018a20044978f5880df5b94037860b09fe0f9c00f86ab12363a6432444ff80de182c27f94f30cc3096c324d03720f2083487d44ff803e01bc30584ff03f21d8a305c60b2b99189e87a964d20a90b163ba903728f643da0bcc179058a40da305c01f00de092c3d884ff8d521aac62d807b25a205e47ec8faa80df007c037835983e20a02037c4ff00de0d64ae64561a61a558a1acc27b003e1d0c9b387a480df21741ac8561296201bc41a881f195117964a68f2c8ac3007ca7986ab05010d661ac84ff803e10060f8828a86b3007c3a183591e5a3c747af81872b990d6600f87490e861be442e840109fe158482d91851ffa45f402685eb23c6360425f84b506b21aa45d845618df221742b090551fee42948bc804d0cce17ac6c0881b0cc1158637c847d0ac22eec9ee92cf176212d45d3456188fa208441984bf0db6255c49f924f0c92531c82b44ff8df221745cb84ff20aa3fdc8529179009a17ac6c0881922fa199c33044ff897212b45c893db1725100600f87430e920314b4743e1a0b646140c38ffc8777016407e830901fe1f12103c2071cf50b9e1dd90f721c6069c75e415385ce3f3c75e819f21ed051e0a381531d790e6e218803d2c550e5648982d110a50c7e2d0894a81c731741cd80e286330ffc27042d9819645ea169c61f091e4882101c2030f064c72141c0ff01fa505a0fcc1f92df1086ea7594e7104a203c5e7420fa7ae06340c58ede82f30b143e78fce80df321c40e8c7e80cb352c6a188191a8d017602e840080c7484c31386ec8093137cb7084e0803f003c18c801f0092017602e954d1bba20446ed405d902e20bc4118dde8093011c02e8049063e07b400f828480bb0124020831f03da007c02e84e109ba025c14583f3072a481a02ec31f0092007c0f6924d0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f2473cd1f1606013c68948e392fe36ba460cb4f009e36a245ed41f242122d609d8b08905b12e441648af8cc2462244dd131062642e244ac6612259173e2e78cea90f70dbc1b0486d98662ae242fc86d10be5cac67a487986e630f243acf0f1df213cc73e486d90be3a540c08ea690bf3b1cb958fde90bb2d345a88b4f187a2d02425d783109633ac61e8ce290b7086c42b441d994a100c20e4857ab862af2429c4b92cc9203e09d861485d31e543de880f0ef20ba49b8484b81d222f44a845cf99de203c67642ed93f60bb2151c2a30b9d1e36185853b052e4fdc3dc82af0f1a54ba41ad54b08f11e5e33586ec8f072bd455b825b0f051e4e3cb879318412086410941316b520be00e9418905b130c597429b86f20c2c078829b1de5208640c881d16a5207e17c9370902b040401e82b6900320a44098b568c2b5c5441286148fd309cc1318b748fcb1b3ca0d46738ce6264a3eed2f30f611dde3bb81008fa712fc69847d1a33e0c4486447cf895a3542362c6c5104a1b144098cf88f934acc0808777003a573ca9785c7054a4e1a3e1c9251252230c49192fd1bce2f6c8ca8d9689571964255946327e11e0e0b282f920691dde082854100ea005401e95ce8eeb1bec88a46c9ab6e25aa362ccfb103233da175cfef183a1b2436287770ee2491214dc29b05d51caebc591428a3b144428e4715894230da0a1c8110285080e0c682028dbf00fc5f442d38dbe22d211ec23d05a5083e275820e8de3072c378435584520d52387c51f1ad91aee23a86ba8e13177c9f246fda5ea538a377cb6124e11b7e77d93f88dbb023c53646dba04e3e92055c0b1014202aa357c7d1183519ee139863b0f5e19ec394468f84c62f4a340c36f257d19ee3b7867f260d19d6414965c8ce7261c9f64009801243fa330c80d0011041e2a081068c9304e456b447f8a5a11fa315c36b0f7a15e423fc0e90f3a138c2ca847f267918a62568d3e8c4f12e45ea44a596b62ca457f84a50f3218fc61c45f38c521d6a252cb29094a2cfa103c353040d15465a5850d8272358a23fc0e909c6044429683ef0a1a154443d847f2e1117be09d8b0083530be48ca863f00da25f444d81a88bcf2df48ca8c8e8bcb138c2bc89148b7712fc25c8d2e89ab0d8c088809b09aa586228ec50f02164d0491a44d590f25c22241c823009d041e18380f100e6041a219c68b195d0476408811c881314b444a43d384de4baa1ddc1871d4d05ce65f8172872b205c241437f8f2a29d21acd345276a3322171c6870d162cba16bc80710121ef43e3879d19790a2e9c8895e843b4d1c8f4420786d60da45724087810e35ca0b9c17329b233320b9ca7d02e5079629a8c2e82f71e649b84173a9ba2bca0a3cbf52359050e36684af0fd104763428e7281f336749888d8481af13547be872d1f7102de54a890110ad021e58e804f1a9501be2c191e90a2e16aa028c5790fc9007e15080dc801f0ffc32b400d801e002600f806f00120034114805105020a2435587b080a301bc0068051001208a4a77862d1ce2007c51980b70e92021c1bf811d01ae524205bc06f00120034028822929de18b47388a33016e021c1bf811d0922035e2b48958810f08a405c887d010e124205bc06f00120034028822900ba007c14286b517a239c407894ef24064a5c26e84e1085e583c1828e4d1c1e067471f405180de0034004801f04520d64004801f001a01bc114805f01ae0144398874904fe4c5470385c30b9a18b435f9337017202dc07c837f0b75035e004801f001a01bc11480510d52035a028c21d001200340378229252e381c0288bd0801b051c0378009003e050c01d807b0019051e037800902e6017c72c8147003e3ec40f24173828e1ec4037820702e6007c0a3814b2dca198c0bd4207803e3ec40378009028e017ca8c81e582a657320bdc76d2605051e037800902870f049a783be81af1aac49740c78f360792006d6e5281e1ec2004c0c70f62035c037800d028639c4004801f2406031c02e8403043609fc0a381c32de5051e02c8e591466189c4798ded033a4d52063c06f01ae0164006801f028653bc7388e590c5a031c35486ab0e920a041eb96f10a8256aa0a1c06f01ae003400f94ef0c52050c6f683c0828717943b140d780de007c06b81432546086c02e87491f62051a0bbc5c30c91051e4a580cb018a39d20a1c17701ae003400f8143028e552c3a0820705c60f4a0a1c17701ae003400f85e5028505de03780e3001a007c33592a881af0034037801f018e1aa435580d70e861cc414087492a963ec4aaf817b02ee4a243168497144210e414583950bce53a44f08f5c85171d0c3a484390812252c3cd866110b5035e00f80c70d561aa4006806f2a963ec4aaf8e5902f6054c31482070811031e006801f14be031c006801f2a96081c70e40c78be6003600687b100de0b5c115814b018e368402c801f001a035cb72874904f61a8c35483d700761504908828b086a4b34986428b8b1e052c28c851d0c5a4c249b240c7801a1ec400f82d7018e3ec43a4800d00de08ac06b86a92b9a01944a584b5094612e414592cf1b7e353c40d8dba8517362c6c7881b1a69031e00f82d703e20a2c006c06f05ae08ac6d0822701ae09f413c80c700ba01bc1eb8541003e052c219847508e210d428c851d0c5a00341dd86af2576) (ReplayFast.packedGroup 6 0x6a60958b5b04fe04ac1858c2b16ae130c0d4830b18562d5c07896f116920254ab28b35125223d45278b5f165106a613f92c70122130c13f812b061630ac1dc859105da27345778aff04a618ec0b282f90f3206a43498b290ae6483c9d58b34852b5104571412b861609fc615812b2d1a0a5409d839106e24b2c6ea4391a59632921b8c27f02560a541b8813b04c6026c120830b2596347c04a93c91b4e266425d88672a0e03421b8c13b2596377214ac27f025604ec14a804f04820c2cb468c2b07264b2c0789667012a1f0c64992cb009e0c2cafe809516be35e214ac13b009e09fc96580951b550906185837702322ecc946412b824e09fc185812b2d8e20ec13c83bd16e20e42095c13b052a09fc2cb830b185633ac6ee80e906e2127468f811125fa1f1c4ca89991336258c360812b0186026c04e80c5194a36ec13c83b9012a285c6d380991baa072c6e494bf08821114b0f86c30476090439387250cfe115c0fa804521ce40e483e8617032249ea24ec30b1856375409380950a9e329404d867310ad0a5613f92cb04fe049c1858c2b052a04ec04a88ea852b09fc1858c2b07260a5409d841d812a1f0a14ac12704fe0c2c09d804f052a4b1404a8d1325fa265c50b89230b4a14bc97d8856852b0254bc140d5852a035216bc63d1b2909fe13f8b6705ad09fe16b9289083a12945ac84a5083a0b5c9448b4d0616127413f8e23012a15d416b84a5083a4a245ad8b310f7a12e494496f10f6a4a6c5b08b45069601a429485412aca2644593944726f624a224ec4a505ae4a2424e8505169620445a8450585ae1274252928910011276252841d05ae4a245a68b5309864a245a98b4d06165bc4b468b4515d6559449288c316b620fc9e4849d160d129628284a48c4f046419a40d581aa362425a8da485df4dac048808d0bca05c417745e5812243b22b7d3c90d9e098c9d744a58276107416b928906165bc4b468dc9194a026c25280951b4e4a6c5b08ea10a822f2c6c593c304b60f3c7a283b51ee11386b2a8efe883b141416b928906160e4cb4684e1012a107446088e304fe4a34b78890102762ccc5ae8aed0c4e2c2220ec2d7251215bc185968d0726138404a87c304fe4a347958905268a265432587772de210745918b2d100a2d0220ec56f012a0b5c944830b072613843e1827f251a239cb468f2b120a4d144ca96f1133224243de859507821ddc20e804f022235e42d285e519d24a6c23084411b320234b668efe8f8725fc6d2456f8eee025416b830b251212941a592b50aea14cc09d856f0f7a1e544c88783897212fc58f456f96922ca4abb8b3489c3025437c877709c220fc2b7863b0cb203548e04777ac6e0b5e18582d701221ddc29f93988eef0c2c04885832b8a483c05089372c4a4842377c2630d9e19d21efd2cd07be2462315c4c30fc9179e2618bf08b5b0f7c966459186164dda2b7c30b0b5a0f02282c30b101a55f402e44a5861624521b4c30b04f25daa16bc0911886025416b85892b26588a16bc08d012a4a6c621809106160b5c13f82790b5a07b449f883f00ba39c437e82b72b6256ec0908557274217245018ea12c3e585c47d8d77202a45440c1906a85af0c2c1e0883f101a567c1a5808d012a4a6c621809106d2164428283910ade4e6403a882f0a52573c0f395170d861ba4252885b120a239c16b8995132e248c2f38ceb1b92376c5a68d8b0c5636ea2f3c8c10bce338c57b94c519ad179e17c9195187a361a252c3910b2215bc03a882f2b9e079ca8b86e90d8620341a584a51272574c09d8b5b1662317c59d4505a76603b402a8776894b14cc4808591101a0d2c1c8856f0a0a01d441795cf03ce545c36186e919aa168c49284a511860b5a252c4a51709164602c817501d61dda282c799072214cc480880d069615bc03a882f2b9e079ca8b86c30dd2141442985a328361f0c69645058f3214cc48085910a0a12e42d1941b124e1294b428ac5178e2e34088920c894b04ec25245058f3224042d2850505f204ec55b45058ef230f428284ad1b3d15be92f95f5294e15042b781050c86091407584cd209d15be2a0920f0dde04140f380eb049600ac37480a086d30c2c1e0883f101a567c1a5929b24be57d4046809518861184a5380912b7604842a792f51d420da40158e710aae15bc907897b1dfe14a42f3885b120a1e0c6758ddb1b4e32946c592151b751e0e482940b0f06335c6338a7b19b91e0e48288c1268a265c49182f9232a21744258c8a8bcf13642f38c9b0ffe12e43c147ff9e5e3d1c7a8818901591e0e09d8b308bcf179c3ff8cd50b46249449488c311ea4d145c28ce719b6256c66945e78f06214c2d189291246179c09d8b5d166630cc59e4783928e2ab409d8ac510da1e0a4a3c79902761e0c25284b92c7124fe18581ed0dde573c2a0882e909f1a14427945e8f071e0c5734939920250946f38d2919ee36c43ce963c8fff04ec57e41c98ffe0722499c71121ed24be3bc8c0086d30f241e580a113f63bfa1b0c36106ca0da4633491fabc6093a48dd01b22aa066c783468185f205944c9836f0d02337c4cb487b86c221ec1b28c708ce70dbc3678672922b32041dc4913a7e21962482d78316a124062b985710b4923ce4bf8b2e91d7283457b8cef19d6335c40b804e904304ec41048bd82ca096c0d443df87be)) (q (ReplayFast.packedGroup 6 0xf24238965704620a421afc35f1365179e05084c90dd23ee22c8c26d0c3514ee2c889df2112075c89143ab82720d7e09f89be86bb0eac33042ed81420bb42648acc86b7112c4288478828f051c5718c7706be31b20a3c14706b637aa0a3cb0b06ba2c02052c147014a04ec09f8c0d15bd1056a0f87e4858f162429d959d0616310c4f583c7020a0b1c96643958a6650120a3c5e7082a051c1ca80a518b65bf4b78945902762b2456592fd132e266c491892d0ce62b442da8acf18b621fc8ca8ada8ce7029462d85730972168c2998ada8c932dac1d28c3c828f051c20a85e7827e02922a3c52b0ae2213a0a3c1470bce4a242a39637159d179e052813b0cf619cc49489230c921e742f38c5b258a2b7443f881f15b519eeadd85e68ce7316c05295650bce151c052813b098612e425695bb02322b4c4d08acf13462b64b388ad08c93179c05295bb0ce5179e05285e70276591c56545e78c921e742f380a50a5615c462d8365288212b4052813b0cf65bfc569467b814a15c4295879d18b60d94a2084b90276151c375858d0e1619ec9608ad88e175bfc56746ebadfe2b4233dc0a50ae214ac3ce8c5b06ca5104062813b25fa266445496890d865aacb23887f23e22b1a324c5e7014a316c5068bf302762b243249565097251145fc464998b62494461864917ba4f843ca8bfc8c93029462d813b1592044c13e92b715ba19245fe45e7814a179c09d96471591179e33d8add0f7a179c3ce80a50a5615c462d84c30276168c3498acb124a2f7c08988c307c629dc603467b8bce029409d92c31595179e3ce80a50a5615c462d85e68ce704ec56446498f2a249449488c31246192417993708a8f051c2a34649aa3a4d122a3d6ff15b65bfc052857118b614ac25f85a30a8e2b244948923232a21fa2a3d6ff014a15c462d852b097e168c49288c3117602945658adb26b20d2c3da4147827602960528147082a160c092856b0a8e024c621853f061623dca4a80a112c1151e05281472a0a1052243c03b25350dfe3759678828f04e40a34329a87202acb514147814a051c2c192c115b5051e0a38119126e02920a3c0a5185a051c3bc83930faa316c09c84870a7e13dc699837f0652303c402920928d90dfe2c1837f25822b2a1bfcc2d06a60cf433940a586fe105432481130f86151c1bf93b3265e0e2c05294450e16025a2a3c7c318120dfc20a8c5506a6316c33d8ad70226535462885472b721dd474c899d11ba0ebc19e87168cf75c341bfc77706fe19ec56e437f98aa1f5418587c31812316c1b5880117f65bc43da8b61072a31446a0837d0a8215e43bc804f0a8e30a46008c3506fe57f433f858d18821bd462748018e161f0c4f689ef18b60ae4628804f186a4eac3ffc0ef0f911f0e62d87c32b762b5c7198c35009e31423f2c09327551f0e20a8649082a0464449932f17f60d2c62a8c510f864b1456e47c385ee30f4b7e83948cf7163c33d92f5181119ee6288c5b0cf630d402787768cf7314462a867b0eef5bfc56b467b8f2a024c4f689ef18b659244cb89991246258c18592b727564bcc2b5920f291650ec43f8c29189e130433d477585f621fa38bd2b715b91c2e01d80432b3a0e5462a929b082a1924089932f02024adc628834b05e630f456e46c18306415a349c5752c7119ce6168b6b028d0ce60de8338828f0e5424383ff028d0e561ca867302722b52339c673254e311a1cac673188e10541ca92a715a90e566268673188e312c2438c2d0f7a316c02785a52ede31241ca8c3f0d03131c99a467393ee04ecb7f8ad487bf094c1ef841c8b2f07740e890a7215a1eac847459193be073c0ee90d68a9f5d7c2a7902103ae3f2a2a7c1d303be435a282cf07030a41ba106c20d1f46084c78b420d8432083478c44ab9c3639b40cf8dfc894b5c3c89291d50e3e472224ec07525c51116222911122321bfc88d4445888a1c44382911e888b1dd4889441da37e1c3438c91cc87bf1c1c38f91c287231c2c38b91cc86e34a3cb2988cf1d190da60eb8f18852b088c142427faa6e216213cc22504463682120cd291a5634546398d111a32574c618412b84fe163c095880d256e15acb1441a9a612514a095c12b04fe06a412092cb25862d32120c27f03520c2c615824125960e4c20e424184fe06a409592c325960c2c13c968d04822d445748f2b012a2cb425d8965157909e604892cb011a2af49658af7137a26fc1858c2b04e618ec17c8b510d022ba413c90e91c52389c32c84ab241e56320d4c12b061609fc61581a92d1a0da42a78095052a0e445a989c715f62c1c7128370872309fc1858c2b025606a413c968d06d2153c1dc8095052a0d2c1c9859f061630ac47987950a6620b41c883df28822ac21efc573156d0e463ca85330c760e4417c92f315e22404a2043918f2a14cc349854525fd0a564168aff166a2d5c5ad85730a66168c494892325f62b120d4c1a9258609fa0d4c12b061609fc61581a905da0a545758b5306e22494461899327922bec1208b0686e3130c4e29565168a02541ef42958b3e0c2c615839306e20e4426182410f2a14ccb788095120211142c8834b0c560a52222c4c30a66168c49589631252248c3ca867b256d0dc62cf830b18560e4c1b88391812a23ca1b8c4c306e258d42c843718a664b1431d941d12ca2b8c57087c72c89) (q (ReplayFast.packedGroup 6 0x19560e788cc86bf44641af90ea8ca3172c9e0461b9d023e8c0c78fba8337077c0cd8ed503063a920cdc19b030a41322f6d05720da075c100902c8bcf179c80b81d32195179e0ef81d71f85177e2ef819d2bc1177e7d581911fc5176e89d86c11ff10ac619082b08baf246c2eb819d033e3b5a2ebd2e71fe10d5e2eb8ff906ae43da2ebc5d703b2077c88c45d7a02e07747eb45d1839e3a022e7c12b2b2917260eb907c8b7f2d040278dc88b431b142e745919ffe407c0ee8fdc84ff04ac13f80a48a1335cc6418cc90a12354a263c3ff0ca91316047809304390f2e86d8f8309e6430210ec01904390b8e17183ca89034e543f3437586ea235c43043f191e62d4a1e5cb550d122cca1e4c3cb0792128c2568da4879712bc25d84c31b310f266dc84b91b350f1e35580a48757025405241f583ea2164052439f8b422a4a18eca1b0986287a176c7cd2a91023604680a4852344bc05242798ab250fa099c019029a4fa206bc7cd26810286a3e9188812f19848b64029856e0accbc89264804f573c93285c70f12566a010c30b0256163c95b929b0ad600ec37e92651f624b5200cd4d30052304c00c8393004221040508029099e4cd200cc021003229140958097005200842eb85c91efa009c35c40978032008438b8a448033006404b80290256175c2e480210d723df4b934097863a006600c8bed1481009e06b9402803300a42ed85c900421e3c05083c70796006404b8133099e3ee437480270afe035c7be88352326436c3568731014a073c8934027814200a42678fb90dd2176c2e480210f1e175c0138a2d0256029441e81c50d7e464c86d81d723b504ce00c81330e2e28b2099c029004202842eb85c90afe3df426386b9025655ea04bc0190052203404b813314d2208c53341338e1600a204bc2792ede2a2453440198052176c2e480210f1e028400c83cb0bae0f2422a80970266133c13c812b014a1afcad6868b24ca583213cc481148104ce04b81331482208c51e413382561154b9340978b92115404b802901421c5c099877b229904ce5208a35144e318451e4097805202842678fb90d86025c099883d148228d45268a271fde095644788048267025c0508029099e11542ed85c900421e3c1e385d72376472c22c91db0d7e04ac5f74097a65200a601080a1079600a4ad48097026609545228a41146a28b43bc84b1144e0a449e988430d8609e2148c021005209545228a41146a1de40998a2d2b52176c2e4878f0bae1adc4248efd147909e60998097004200a4ad485db0b921e3c05083c7237609e48e5890b099a296213cc4b9012d097e1cf867484ab04fc04b4133814204cc04a80a509923ee453c87310bce0f1c1e5858d106a00a401088432b52172400c926512d504ce2eb85c9004227540148021109256a405085d10b9204cc1f8809514f20294262865104aa177c55296c314810956052859123a244748c4828703ae09e486841338052008442495a90bb617243c791db012a02942c89127050e09e486d81d72325025e01080292b52176c2e4878f151e2a5c099809704aa2a34424825f012a476c34380a484bf008401495a9147209545468275151e04cc2ed85c90f1e212489385d70ef9095601480970b1a2a3c0108133147202841e380950bce1bd4052879104aa0bb204bc021005256a45408a8f026628e42ed85c90f1e16fc53180970e121e4412f82ed0522210c05083c7237611641e791cb099a2942176c021005256a42ed85c90f1e210c33d91268523008401495a90bb617243c7884323b5025e5318a8f004204cc54b80292b52176c2e4878f0bae2a3435b88491df900a60108029012e2a3c099812b0bb617243c780a10bae174438b82910d7229e42629588812f2a5c09580a50d0e1a2c546829114c500a60958021063a0bb401480a50032009c41f80970bae172401086b90bb61e3c05083c70ba229e424d84c50ca20eac8ed91b723a20fc42ef8a8509e63e7a2efc0210c72269a1f8c02114b62a721d5c0210d0e2a8454e8a8314a61e544858a5b2aca55a436189271262368444e8869013217b40ee80d086bf1eac89042ed85da0c76010812b0032009c04b82918142166c26485e70b1a0a447dc8a7913f619cc39683f085db00840148aa9150e2a9409580a5014200642eb85d10b9220fc35c8a9f04da130cab2892b12c61c5c53c84c50ca2295c31c93eb223a1e4413c92650a9d00a6010802905da0c7455242ed904a2a9a014c021063a2a3a010c2ed0052167c01085df01420d7c520804f0d0228b21afc13905db00a401090852586177c05089c7136626ec4d589cf2b7214bc4cb892324924f3c4e189b516ce18e43db89a880530084961835f0042471496183aa8043028401080190e2e00a453c84c52b1d00a6961871705da186c96185df210a04ac38b82ed014202942c783cb079211c4a0a8fb10d921fc41dc812b210a00642ed8029123a198e18282a48b7f2a3c2df89be8bbf177c40680a10b1e501c33185df1df61c5e00c80270e2d1c2ea9d80a08bbf20342eb85db0bbe17442e4870b182655b238bc12b012d1c2e38592bd15191c2e2eb85db0bbe17442e4859f2ada2a7440c8aa0875b1c2c1d383ad22791c2e87c83a521d51bae0ef8fde8cf71d243988fb88ce702841e383c90dea1cc4b2b43f18226510c1f8461b8142) (ReplayFast.packedGroup 6 0x216a06bc1cb01ad00a60e580289367072c94149ab839629ba328c1cb0ca1009e0e58026852b072c14a40a5a9f602922f2c5e501490bbe17780a4935350c405247c983961f22095c12b014905de0e58176934f072c9c1451d839614724d1c1cb17c926860e5955e878b072c1e241c38396070a1f0c1cb07c1191e0e586468023072c008499d83965d5a4c9c1cb277106c60e581b093235d2c052497792ee0292350c6a10149261e0e596c89303480405248e9839623a24becb2b014925c60e595b692cb072ca5649618396457a4aec1cb1bed256e0e5953692b3072c9d8495783962f824aac1cb193111960e58464929b072c97847e78fce02924a5d581014912160e58484928f072c9e3493f839654ba49cc1cb26cd24be0e58be28a93072c2a44679839619e248ec1cb2681246e0e58fa0802f072c00b4919983e029248ac1cb2cdd23ee0e5966891e746bc05246c98d92029246fc1cb2a6122c60e5926a8fff072caaa478daa52029235fc1cb1d991af60e5949c851f072c14746b98396493235ac1cb248d1ab60e588de8d4f072c90e467b8cf6029234fc69f014907ce0f980a483df07bc05241e783ce02920f6c1ed014907c60f880a483d707ac0524091812202920f1c1e3014906ee0dd80a4837306e4052428183960a02142c1cb050907060e581c0850f072c143469b8d36029213dc27b0149183e35680a489ab072c35e448783961afa0e3c1cb038d07160e581c488ff1a9c052415f82be0292231c1cb0d71042e0e5810a836f06dc052409582720252219c6b50149039e0738b16835306a4052436b8882159c97b846281cf164c9774051805a4af4016858300a202562c992de80a300b499a802d00a2025402780e70537024c0d5c583024a15ac29f8c4306161df408240e780a200b453287fe812b37846f1809519fa349204ac7bd1536126c09580a50222242c6e784e30af202546c884d1099636b42198dc0812b2a6c4858dcf0256029404a80b796ce283204ac5790a7e0dac3de88b108fe26546e0889d11ee2a546d64051a59600b602b8dd7012a04ac052802d1a3a0cfc3308051141a039c3da929b16960df441f8ea1193e328a016c051141a0254184805702560ddcadd878d052e2d8c8fb829b2c264aec0b0802d093206aa028c487012a01441bc8057107e5db2028c0571bae025409580a51a3a0cfc33087c1090e02dc1c08b4b1bb222c44ca82c7113a371c0288dd4816f015c6eb80950256029468e833f016e2d2c1b1809517920c2c89a82f91ba902de02b8dd7012a04ac052833f0cc2121c545811307c613146dc80b71b49121e04a812b014a328c12b80571bae4a6cb7f8ea11696135404d8d1d1c661af4b1382851e95015e04a805702562a2caaf92b7090e1ac22a8c661215d015e04a830b0aa22a2c94d92b70ae2497cafa805900ae157c489886113722f222a8c095025600843da837d05091436095828483572d2c651809b1bb20dcc7b58db8812b37642a88113259a371c0d580a5012a3694998834b1ac64b0c6eb8dd5187a183c17b8d1d070a28320d5c50d169606ac4798c031a3923ce6b1833b0cc214345a581ab1ac64cc49d98593045a09a487f41ab9ac606ac6eb834104d7211400641aba58a358c0e5826b194634740d5833b0a1a2d2c2ce811311e6163c1438e2b196a41e2479c1cb1ac609ac68e833b0cc20a1c42290fe8b270fc4b23859287e304344e08b1707e22d2c41d87ff96ce04ac67e830b25361ffc49b803b0d6115c604986c487e3043458b880d0b3e23cc5ab8b5307e200849628b052de22d0c2b8830901e22704080801924be2c94b1784bf06960e52479c59f107d0436086839316ae164e9618840821b0e4c0868845258604fc5a5410da54e4cd41c9880d1382242c5a18b6711e623ec95b8a0d06a22c14ab8810d0f8e4bf45a98995132e0bdc297892325fe4e5c3b788e708e22cbc2c9922b279e2ce2485c4fd2b3a16b45fa96a491f713dc42248f399fa4b1442248ebaea601fc0fa48e78b021ff2471d2a702e5235e8288ed922c245949ad9166919f10e42698846919b376c19f8d1e919351c495894728cc7046408a86629183372409d8b44917744f43d591829153075c83d485d9152217488c48a9839e0774865435f86be22a40eb96cb2e4a438a454d08720ee1eac840488f82560ef41dc8839050921fe304952f020121b692c8b6090cf468485981d722c92186095885a90bb075c840485b8b1e04947d886470c124c1a1ead27707a9214e330918e909f45ec7fb81db21e9105633b85e08033006420a433980320ce22d6c0190b5906a600c81a88bcb00642f242ef80320bba054c0190151029e00c80a682e300640b846d780321b5a36ac0190da904de00c8136909700649a6482f80324d8a416c0192e211a8600c86a0904b0064ad04823803257ea40fc0191bf1200600c93508fcf00649ba47e580324c0a3e1c01927fd1ede00c94228f3700649a34791803247ba3bec01912c11dee00c88c88eef0064663477580325a9a38bc01919c91c2e00c966a8e13006499646c9803256f207dc01901f5048e00c812281ef006407b46c580324eaa360c01926111ac600c92108d57006490b46818032486233dc0190d61178600c85e08057006401546758f363b7216bc2d71bc218fc6c942d78c760b5a339c579125d)))) (q (q (ReplayFast.packedGroup 6 0x18f42a283ec85fb2af4ace9565157502ce1db83b50212059c507812b033608ac09480d901663fec17e9058816709f408483b5076e0da47d582bd05c602cc2ef96bf0bb50da609581d520560bf60c182bd05c71ed4557422b947223b20cdd12b1132077c1b44167825624e408040a381460362026c3b7025609f426e847b14a60132051c0b300ef066c288861b031e075c7d9404d8256268400b83b701b2042413e81f7076a28d49be86b100ee028c0268167214207547f94167ad46059c78e81290455059e0ea8f33205604a40c183f10d122ada026ca4922563fec82c812903060af4026953902cd028e1db812b01b204240fb83b5072628e405181d303be40bc0c182fc81470ed40958a39076e28d49be80771342005c35896a301b2042413e81f707260da4094822b1f663f1415e804d06220dd4051422ba56e0b8a084c27d076e04ac10f822b045218b452d810907ae28d49be80812c3e585c1e4884d909a29140eb81df1f81291686281d320250f5e94d812b076e15e440a80530b860f5cb1b95108213296c13e81091227218441f41098c5a08a410f814b025604244898369017a259428849138256087c11481d303be3ce45328a448a233a040eb8e9086d30da48954109843e18b40958a630bce189491c827d076e299495281090a22145c4894a6582962592531c3b70c5a296c114822b029609f43188571241e012445c8057107d296e1db8a5b0201297eb5c82c894b700ec0d5496580b215c2317c7ed130d18b64b292a3076e150413e812b0c5a18bc084496587ae0edc080462d92ca18b42388475086904269928109254a301428f974094b34bd49584a5185362db40958a5714b2304c1db883b09aa036447d8583008654fc97a8a5094b3304c5b6812b107613540fa88fb00fe160c02181252a7e4bd40e385c50baa5a1cad886630569295e095858305e6005c4d08125146a1ac2528ca511369294e51a89a694a31714ad84a4da1a6462c0e9901c949328e48b34a45817a3ad2521cc7b167e027c5774863ac1a075c0ef8fc88bcf179c43149ab9356598a395c72b2f1644ec3d391409483008c00a937c947b075c7d14a3b83b23efa51cca3903ae074c8034a399f7e077c85a4a358076040248ac12b122a09fa06bc58f01ae1fea4ffc12b2afe25c240bc5cd102d273eaad875490f7067c70c48298d62049240bc5d513fd022e045944d03e9204e3d5916481771c1405d45479052151a1cac8190729097e414825e8673053419c469390261a4a2b7c8110add0d8618683608fe70ae443d41e5902e079216bc2d70fe521fea4481f48e431c844e74579855a21fa174c57905d1278601c8d008e6b052c4f04415829a10520e1c1c3025508f639a823c9463053c3b385e0878b0f141e34897831a225a3bdcc430ef505c60a58170945b18142ff875293ff1f9436087fa906f20dc6094937acb210e4327870a906f33f441b880d2ba24cd49948739099e1d143a892a7072624dc17990e516ce0e3249bd5cb278614fc1c98b6702e60e3487289370aca045c4a595ef02722d145908abb13fe2d1a4a5c5992d0e4cec62b82ad2e82190ca38824f1295289e2ac8f5485ab15941f380f10206041401d807505aa25ea510d4571d0527b60c38e9e934b27b475f45b38b662694aa84a1f8f1e0ad250ec0670055286e4da86b50b8a38322f9c6250be5286676a81d71d55036606c8a191f76077c84c4a1983a6075c7f54a0d87062d8a502ca051c1638540ee8e0e940b28140ec81df1c69281672881db1c550e2e48d838b2da121e66a48d47161e352c2d2887918f1095612a934494072dbc61e49ff8a6a18fc3de92fe93ef27dc88949fb9da6177c4fd819b0326069c7d449fb83363b4c74281911cfd27c64fd89ff13e23a0a4ffc1db03ba3a1a4fdcec51d22076477049f783be3f524f9cb8f096a2e424f8c1df1d7927be0ec900c93db076474549eb83b2402a4f2c66700f23d0a4f0c07b00be00aa30fca5d1ab1105630f841493bf0a5c18382ae93ab1ec44218f7e939f273c386871923b1273e8e38701239127362d284b9094636da4e3c4ad097204fc69f448d8b3612324e2c3d51105216642c824c9387187c3128248938312e4aae49bf897212ec01647cf8f9e26ee26184af1a9d26e6aee8b1302763562485ce89017a3c7a454c22304425a8a105ceb92066434410590c090b30b44125428b8efa040a0a1c4af0516050a410c0dd005514763e68626888b19dc0e3441d8c0a118a1efc3df083a440c0e790b4883b077445443dfa2ce42840e890f0871719dc0e243518c0a26ca07ad6f701ea0e2a13cc44507be1c4c20e410d8b161ae402982792c2903a615392d281cf198472e40bb8bd21014308969a816f11c4ba44095827e00b202bd2c500ae008404a80570256163cb7883090f6a2d841be83b50a3a21849d38858812b26e402bc0b700ae0254961961c816f02546b78a3b0b3e304c99a853f01ce35ac406812712161e547518d5b11ee13442978d511a6e02741f78cfd06a202ec07480b6812b163c04a8821137e0432410cc13104226ea4dfc13d00ad26ee609800c9043208402b89bb027e25fe6a2897f1ad526ee961961d25860eac719833b027a2c124dcc12b00424a54613828490435b9402b8021251220820e5c1cb2b6921fe0e5887e936b072cb5e485b8396) (q (ReplayFast.packedGroup 6 0x76418d43259c32076471d42d786160b5a191d47719d90c765e6833f17150c6e2e88e8285fb0ee402483bc8483090464d841105fa1f046528dbb1b4e24146188d8a85fb04eca2387831edd0b5e16b8fb1056d0b8e86483cb13990b5e16b858f024a1594a53812b0fde28d416442d78c0204ac24382c72d0d01be163806f04221fc41858a90852b1c7c3828a09052a43ea15ec14310a2261cb8e87ed12dd0a560e98fda84230c2c15b4209916a34820eac325064625ba0a1c7f508ee1352084c09303a901be0fa80498422050c104806f021201241da83b702560a143a3822b109a0d9c18d807b1d4221f40514211876a4cc20a1c049028604aa104c06f076a5a0a0eac08f005501be037859b021201241db812b123601fc4ad82010d4e04642e289fd03aa4b0cad841d5825601fc024806f0716050e3a88284813b400c0e990b080df0edc1da8049111e042402483b5076e0824037875102560754108814d1236256c10085c5146a0274a2c858d02860fa441a421182560c6c42641d583aa1212104ca5b0e8e20fa0eac0b92082131207bd439014e03da084c049076a0edc03786f9107a1d1c39d874d0ea220e408481ab80d24a6a0a2d6a3098a269a084cef702561ae40d5893f0b86178c30494ef02125a0c0a2909721324254849908f2052426c84e8459080a28443ef8ca7192e323c25696891939051635c814503aa44ec89e9049227244dc8a086650c2e0f0c22c840504120ea47c6420991c2490c2e0894f12861a343b8864083ab075c8ab904d228e4564108831118e231cc63a813b0ef20b5c57192ab17110426095893f0b8653bc30481d5052a042481590ad0322398a084c12b0d720524084905120b6414c82e905920aa084422c84050f5632340a18c948213064405693850412042214ac12b0d7245e48b891872306116409586b922e24c847c941d5825624fc2e194ef0c1217140ea829510ce17b418882bd04125a0c16bc86d18c50a5609581d7052a04ac0eb906320e641c418887ab04225a0c6394295832202b49c287ab0412469a0eac12b127e170ca77860903aa432c8179607032202b20eac12b127e170ca7786090b8a075443385ed219a433c15e82170fbe21b463441d583aa40c485b90d90322085c9c241d58f561f7c6ed813b2c8e2d620d5c6b902a210e40d58e8d03aa0a5416b8eb51d5e10144638eb70f561f7c6ca42d78d72075c7768f091dea084420288c7191a1eac785429583561ae421c8ed91d5a3b8c33a8211191a1eac4638ee483ab286476741ab9e0a3b7c0eb8eb2826b00dc05d4109a2d6204c89a40f99342160c41440b386c21fcc65c406f80921432028c49b079247fc06a40498092126c13e83b5016604d403781091076014425784bb098203e2084c3b50092126c059813504fa0f2408484af098629cc26241098166049c13e859280df02cc093827d0b2601bc3ea83b5009202cc13e812b0d0e042209ac0b107c604d42b4896882135a8c45480b1079213140a79305063a1944845406f8166012424d83b500dd02ce024849b266a012413e83b70166310c084814305ae1304016813b07e104265c0802d09762ec2059c27d12260124084827d076e04ac05981ab00ae0a540ea82fc852b0a5417142fd818a3d4c79181831e61075637f82fd03aa0ca47da818f1d2624e40628f2486530894118831b818a066a0eac1d503be060c82d822520550bf606c82fd044a077c89f42fd81b208947f642e39272028a0d5c27d107d02ce059827d076e06ac27e8a9085670fec0578492835704ac163892e81670edc3f882b680cf181432340498256012413e806709aa11c499a883e80cf0ed43da80208093019c02440518b3e0142014c1c70b8a1754014406790c209f4033883e80ef0134159406782560edc2bc88150355013618d87c8809301340598a51044608940a6827d076a0edc09580932d4601dc03381430cb201d4aef8049015a0b8c55f922b117240440ef91bc85c704ec0168bbb290a272216bcba702762ad2033c04d044602cc049807f029a04241db8067009a05342b880b282cf19e42b641298a3614642758a1c80cf1f0c289851700cd01de059804d021209f41db816700ee177c2ed96bf074501de1db83b504fa04240268225044602cc0b396a302560b5c03b81df229e4134b5f81870ee501de7f38fed1fd63f9478d96bf025201dc37d83f085af0edc13e8109009a02cc0b3812b05ae077c0ce81830ee65afc83442d7876e09f4084804d044a2944059814d0ae20b5caef920f0322137c7d742d78ae2577c90784df0cb240420b3c14d025627ec32c8143a41e15c2059c04d076e027651a967e80ef1dcc2ed81df1fd10136084827d076a0edc09580d9109a08ac026859f1076014403b80a312725afc0cd8a0f0bce04a431d8191033a2d643438fb280ef0edc51a827d0b3e01442d3883b025603641da80ad14ae4c4447b865b0bce0b5c31c89d7175a2e8c1948143013a48aa026c12b076e0ed4084884d02ce066c115812901b209f450780b3009a075c0ef8fa3057a0b8c03b819106e9013609583b70212036442680b3101a013423683b502ce066c1158129141e09f41f8825304a21b0c3928967125a0bf403b806911f2257c46184672b3a310c2b8920f09be0da4591863d06eb5afc2f34369aaca2d2459092850a62) (ReplayFast.packedGroup 6 0x12d45d64027a4d20bd404e85c504f609f401381350142181442187b1017503060eb90db21a21eac30e40bb817605cc4da916d2352075c85c40bb9c664bd4b6c9450814303043a4809d0c061d0c13d80270e621a942e189a102fa06fc21c8747026a0bd413e86f90f62082c11180a106e225b405d420b84fa04d417a87b1013a0304301827b0d4a18041e887490e86009c39885c3134205f40df874706e24b8c24b89cd019621d20dfc3e10a19030609a82f5013a171413d827d03ee1be406085fb0c0e210c3d8820b0a9e088c10f81bf0ebd0306013827b04fa030411582e302e6046499140c1813a17143af8223026a0bd413d827d0182010c47d84c58b1a1312060c60d0e9a1d3c3d880c0898b02742e292f50ebd06fe0df83e108f711bc97a42e38456189c0b9420b84f609f442187b10ea608942a74135a66a1d44609402784fa0e3467e827d05ea09ec04e8221045e04d4013884304161ec42a786090f62153c35c83d10e9e47ac4dc872b07e2075c1e5420b945a082c2a74135813a04d4301827b0d4a567452085db0c0a1d243a18747045e08b411082f50b9609f43d882e308a2598424b40a1814213142a281d30b1504d613e838d061a08bc116822105ea09ec23d86b9118e49b415383d119fa1ec442181350b7247ac2ef8f7b03ae3cf230ec1d70fbe0f2c6e845df93720f2c25389e503ae22848e891b723b63e7c929863f075116e6348834102722b0a23dc22105ea09ec13e847b0a9e1d4499a884288f720342dc42f5813a09f4bbd85c30b8e172c3f2847b0e9a1d4439d827b0df20bd223dc85b04f504d6429889506ce45dca068f96813b04d43a89335026a1d343a8873b04f6191c04e827d0df2210c17ad2f303ee49a42c792c5256e05cc1c6807d022a08ac0a68223043e1d7c32e82f500760f8400c8a1a85eb08ac0a692e32be600ac02188d71216077c8d290631ed23bb43b0919a826b027413e8135182608520a8c15108f60bd4288419383263e8a2b0c07f00521ec2105c7b113060e3209ac27b013a191c2a78223044209f46099269012e05cc09a874f0183153c71983e1041615847868f7b0182471a2b0c1df202a3c9c0608e94841746047b380c11dcd04d604e827b0c8e153c1128c13043e088c0fb86f90ea615840df83e108aa04d20dfc1bf0416077c7868f7b20ea47443ec91b68ac311b430e420ba31e22bc8bb905f26b63b9a0dfd01b201e3edc74a935b2041025e804809703be46a209ad59d24d209ec04e86470a9e0894110814d04fa11bc09a85d5037e205c3c7817323563e649909196826b38cc4da409d813a09ec2ed864704fa009c3a487310e861d1c2b092691c66177a05dc0a1026a3e6c1059181232245dcaeb80ba826b2754811900f202a151409a420b83a6082a2b0d2690ac2177e958838d02e6402404b81d321711586a5381190bbe121c338866d0cde1abc116849513fa0b8e15d837113562734171856103a6186e7cb917709e60d9a2b0c9d5201e13cc8124371a02a47048e491810bd6074c7cd90c90446087c1f08f7920d60dc4a72409d84f6176c323827d004e1d243a187470cc21ec43ee86a90ac249a404e85df9de2046415485de813b4ac41c68173013917760a785dd143d158603285e30a8217b42b0889e8bdb128c25c83d91b76206c6df45e3897212d44e08d8b1036363a2efd42f044250822edc7490e8e5d222e8c5d1205a061475945d1833e061c74b458ba1a2067c75c451b8a3641840c28eea8a37067c4f6415183be074c0a885e7033e3ad217ac193147905de0bb9004839704e409f8abc82ef3eb40c98e88821b22b4526402784f65894086802702ee29047d894a7056e0abcae7860114621aac08c866f13fa2a42086cfb1004e11dc23a84fb1521009eb1280268053163c4c181ca804f4b14013810d04f629047d895ce804f043401482f504f6146c2c58a410082009a2c5c8c72a59146e13d80d90442162c45492c5197d043601482f504f61aa428d8751021a036411092690b1638cc65f458ba26a451c0ef8fe48a371aa42c588b70fee231c4b880d880530bd413d827d17fe163c9348029258a05cc1c68e411c8644d428d91470e8e1d0c3a486a32292451403289c107b215041f9843d00e62094164451b83be075c7f296d9212100a693482f504f609f435492c502e60e3489a914703be075c7f2909100fe231c014410d8082043217ac2f50ba22ffc13e851a8ba3174417c8bff04fa176a2e8c2f504fa49a45ff85d085eb49a42ef82f505f604e457d45df8bbe0bdc5608bd9106e04ec5e545df82722aba2edd26923d51746579813b1989151680d8fb703263a52298c7d32e71146e93486908a1b24e412844c5a632067c0c38e9c88f73ecc80b81931d21119e8c191b922e503e607c812a86c301041b044598b9e0efa208c72b07e2075c84f90cf0f52434205bc0b705ad0fc61f896c122b21e9c8a943f187e2476c3d591d087e31eb43d491ce87db19dc33581f487c70c1c1ebc07b146a04041e1c05500550ef617b8c3c876f25ec35843b58b1e04ac91c92b7294e28d42b5943b05910e8e52e964f0c3d0e4e35c84e5075601121c5c08d00550dd61ba826f04e6356a1bacb9504ea2f0a1b4ca1506d240943d6901886d31eac3d4901a86cf19848c9436180a604aa194c96b133e1c6c823431b9442))) (q (ReplayFast.packedGroup 6 0x385c50281b08423584c35a406f80de0ecc024959e80df01bc10882ae80df090427b806e848301241dc806f0256173c0dfc5c50c8d01beb23806e81f341fc0eb90f480df012403781f5025615e403793bb01f220fc095804900de07d4120830b01f20aac1dc83790ef60464092929b08c238cc2ab88df1d42011477f835f037d0aae08c82ab144e049217fc4fb081d0906024830b01f201bc29f82410b1a0ee41be81f505aa04ac95a8571241e165c17f858b0dea02e40dfcc9b037e2302120d29b00d2012403781f5061620e429f80f90b220b5413d804501e204ac020937d010204341dc837d0696203408285130a823bfc26c82408b2f15e40954591809201bc095830b0a69162e09581f506be237c94d453f8256012403781f5061620e403bc6470af2171c03b453583ea191c458860906bd0a6e0e78eb481f301bc02481f500820b5414d80f88a37144442e81dd03ae1c4483f45118a221c644994511a2f21c4c87a450d819e43e2284d0f923061c1c8c5435f86be13ec2cb86551175103eb65840f224113eeb6581dd039e4352207c1d7210d019e033812a80df103c7d8806e89ef04ac1d983610b8a26d497a82a724ad103e16b847714b10cae02f96ba837f08cc19581cf037d0cae7a68f4509e63c4a119cf351e7613cc78842118092084403784f704660aa41dc4233809204ac03f82110ece0c8411989590de62454acc840e81b704ac2ad80db0656198c085951b054913de024812b042201bc27b8a051c2e01fc3b3858d012606c409286632a361bf227bc12b05ae11dc2098124891b4ac4196896e882715ac2af85650ab60cac4b043fd87fa5ab2207ca41054910062c788ea87fb16440ef81db21f90f661ec8d4286cf1f3c4dd802c869304fc5a743398c7214d420742f182321634425428b85965322140c11f070e3b4419c833484a31e6c40042038f2203ca0f9c027139d07963909123224a1bfc88b417581f60bc209ac281004e5dda087c6f9257a5b92052c5f50bee46ca02bc135256e044c08c8b6702e60f9c02b80a50a7e04d4980895510b6232202bc0570b0604945b383e680af0d9c09a820300ae0ab4ab881f311cd015e99880a50a7e04d498080570faa304c40685830b3e3c04ab883ab2bfe05d40f28273021d07968788fd11f0e44042fb8035069105d629f81351e0255c42c183ab2bfe080c052930100ae05d413a8fd1220200d44f0888910e25cb4072971f21bd05d67c783a71f0d043e5cd8d07009e2aca052c53f026a4c0420082030a7e04d4980805718264cd42c1859924525ddc04680a5024a33f45b38f0106ce0244ab883ab2776159408a83e703c607b4aff8785021e052c0ba80590515043e17982511be65b7408780fd0efa50f40bb89e713a2278c4eb87c703c9043e081848d0a4e107c26d40a596ce04d429f93012eee080c3c080a518264cd49148229011a49a402b880d0b0605cc78080912ae20eac9dd88c70ede043c4f495c5264d043e29f81030efa104c0bf95c502ee276c4ec89e3021e275a1dbc9c5136d080eb1283b6826b304c99a84f7026a1d1416a8203076f14fc2c18599024a57d492f8101146a0eda16ac149029a07d2101c203110214fc2c1859905aa0492101c20306cf33f45b388e284070bcc27b95d11102572c9e19335099e304c3a2874b0e7204d495386f9101a14fc2c185990b3e049467e8b670aca15ac08b894b06ce040c01d81b52bc60b24127820307fa21e4a7f854d009e14221fec135254e20dcaf7965a8407468c882916b1eda41941d3820286cf160c092856b18264cd43a2813501de1df4364804128e105de28d817685bf11c426a427d909e27dc0ee81d9202502a6054965f005509ee27e959d0b5a5a92104c0a7270102863b6867a804f009c050806704f5009e050827b0c8e171401381a780fe071c71996d8804f09ec05081a705ea082491c94a705be009c13e95d10b06191c0208a5e84fb0bd435c866110a645dc463926d07a20d9c1838f970e5613cc990868b1ba1082613d80a1034e0bd416f83fd04fa49a410484c5067e5422262c5ef1a0908261a0833b04110ff60d38c1285eb231c3fb41bf9eca3d6c2798f14834f069c0df42df941a009a10ac0a908a106fe13e827b0142529c91c86470082009c50688432d7257442c182c8834f028446393ba821b01044d34107949a04340eb81df1f8d028608380270142024c0478170814309ec01381a7060e041c050874d0e8e1cec0df813504fa09440498843011e592cb1282b7055e00ac3f582df0cfa0ff438b41a7860e08a4116893924b21ee2083c27d014204d4421827b294e06fc05087470e9a179c91c8751109a04d417a858f060e036415b87eb059200ec083817d034e103417140a184f608543a18731098a009c0788511060e13ec00b925d0f7214340508697103d13ee013821508ee1aa423a84fb0a19144601382150d46180427e850d860e2a42262c027098a0adc1578767042a1804b1280f10a1a4acc3c7450d80761d2439887430d521a5ca07881f142e2154b9b80a12ddd13161838026842b04d40df827b0a9e09f410a41bf837e582401341bf837e088410f830710d906fe13d8221043e089426281be86e317b403242e3974e12e45d0420b819621320bec93d0a22077c0e98eb48177207c24340a18a2a144cb1d409d9772) (q (ReplayFast.packedGroup 6 0x1be414482290446416485483d52d7e220c9999182819b3fec1098f95006a0ac409a803f2bc60ffc21891830bd61844535403f84263fec361917b019a3b8402a80e102aa056c1588141026a3e548c188b9006a17ac3089333111a248432283ff080a01d401f917282b714348bd41559ff6055487c81f5033206048c1974f20b105567fd81412306061c82c814b0452381c166877682833fec7ca8035056204d47288e5301fe08648b985f72bc60a0c1ff828b231e1d3421f918d182e0ea2070c2131ff644f40708195033a060c099d0f923064a5c82c40e18426033477080551ff63e54b12803502aa03840a08bbf02b646342fb9173291e00fc27c813301d604120a0c0cd1dc2084c7fd8f95006a222443883c302823e52070c1551ff63e5401a8213019a3b8402a917b0d86460c45c85eb0c222ea4444888d056e21c4490864507fe10148b9803f0c0e0fa409984ed01a603820aacffb1f2a00d4b128213019a3b848bd86c300760f0c0698155230622e42f586111752222444682b710e2248432283ff080a45cc30383e909da03820aac1f505620e7c441813502a90e7e9319277042642a40fa82b1252e416409a800682ab05547fd40cd9ff60e7c066917b0d86460c45c85eb155503361cf80cd21f2084c7fd929720b20efc0f190a8877f061401883d5110605521cfc0cd21f20e260d5813486db02fc770431fae3645ca171d50f02b2460c9289172859306d489e4213842608dc87c42139ec23fec7288e53057a3b8401d82b10592078c85492991142492c927821322f60b8c18f9059244e58ac0da9183084e44f42f59173033a00e48ef431fa98e0c260c396bf23050b8e3a8805710a5084e1648f6103c642a494c88a711b2084c33382bd1dc211f48e9918305c61be401386d91cde186482c42e385921b0c15883ab00ae0142164c2b102690af60348f61017a3b82158c0491826214a10cc42b291e498410c428b901a16c4330425b9162079a10cc97910a5083e01e95110b86014a106c06f0781082ea3981cf1475074e01386e709fe092a06ac58f256e15942af866d0d3e1a7416480430076035434b82d724ce015c18f85412725035634e869f0cda03540e980410b32163c2d5850f0591074e0e9858f0cd619bc06a8e770d3a1a5c9bf8d7683a71a7416b869f0ce204d44cf40d581aa19bc34e82d70cd64b9434f86710d2e171432383c92eee267a06ac0d500821a74336869f294e163c0e985650591074e91c885081ab1a7434b82d72dca1a7434b866d0cde171434f8671294e083c06a85d503a61fc410592390579082e15b82b502320c1c15241d3a02a46040e990c8841325b417184bf176107163d8884312d505f642486b312d5054620883f10f5a075c84f40018c2e000432240999aca4b0c3d881132752351c25c92cd1aba55944928931118621a4998834b276602649618d71015a05f4068825b19060e240a8417d80d201b4ab385411a7105461ac8d72828b01bc42340db86ba57a2012c0db0289004e0a280132cfe269c0cd80970ea203144264013828a025c3a880270076004c4ad820b02f9004e0098097004a54b44214145812e009400984011085025e0a2809701b607d4009823900fe0ad415b828b01e6162a0a2c0db03ea01fc1fe87f7004a004c15a8145136a11142ea87550eb249441e881072ec650e4152414582320a3406d81f5065a025c08c807f140a385c1fe87f7004a004c2b689fd0b1a4df40218c03020f47ac4dc87792bde542204bc0db03ea01fc5028e17004a004c4ad86bf036207143aa937d07c20ad42b08321012e1ab4afc933110be15045b0836c81b7004c09a402580ae004e009810711f600942c68a051c2e01fc15a8145136a059c2ea80da828b004c0838e3311f5041e009807f00de009400a82b7056a162c1df40258562004e0a881f506121d3c024884d0fee153c33088630fb600941cf8012804b07d40a8874f109a00ec2bc401382a207d4013874f0e6e01243fb83090a9e198443187db00264df4012801d020e4a240a286d52a660ec41e180a30435041e083819b2dc216ca083d50d089202e2012c15103ea009c3a7873700921fdc184854f0cc2218c3ed8013003715c49be4013820e213400d80130046009403d8e5908a2066c23e8c9d041a086410981df205d05462c881f50bce009c02487f70a9e0c24330815110c6006c0098023004a01ec04087a70fb6066c6588bd70136027c5ac8dc3041201d46ca806d02f90c260fa8049182505462c881f50092153c3fb85e70cc2165c43187a70fb62a8c5eb815112ca0c240ef818703a640ba184c1f517ae009c65880490a9e198426481d706123eca264c1f517ae009c6588fa3061307d4024854f0322059406c83090b4105460be81f50092153c3308151017a032c0cd884d09920d520a8c1510bcd165e2c881f5004e4df401d82b702fa0ec405e819b266258422c8c06f0b220ac6013895b06160ac417e459180fe1d5435f96330889162e1658321054a17540e34579819605f21e1c03b00f60f0a29fd43929550e46381871d0721144e27b91d523a21c0488e44fb8c2a5cd227bd06722461bec389912488c743d4b0190fa88c3172c2ec86b705a9103e8cf839923010ee6236804311f502de03780b6876719c4231435f9d363e9a0b3c6b502cd0aae19381668483) (ReplayFast.packedGroup 6 0x5a64da85c506c1011e430802182de05a41d5806f0782011c354828502d205bc17e837d0041011e0b4806f008d05be185816980ae056c423805702b60eacb72813512d5058e22688ee82b70eac354813503e90556075802a828311c40fa412985a20b6c15740f3803a03cca2580f3045a50e204ec96b2562056c0a08dd300fe04a416b89a10532217c0aa8601056a0c8404e872f049e04b4998869104d200241cc9106825b4a9c138409d92d623ec021812d087227cc1048837013905564b592b1025219c40aa415b92d64ac433881290bf205569628486825b04b48c0414192d619c40a68129028217e431280ba828325ac4a3828f02521d6c1f083b902aa04a44b5828f0eb60f844a386f90cfe050488796011fbe44940b18ec70bee00e475d861102b5058e4b5828f2a821be433f910f2c0238ec7ef91250bee00e40da86111d8e067c0adc40b289105567b38ee7017e43fa0a0c1d91d2a02fc79341298252183c4b592b108ee11c42358dd30d4a1a644b5814d2a825744073832702821b9cad785f3123d04ce209848c8253183c4b592b108d611dc099847108ea374c35286990126529c08c81f712d6053403f95d108aa1dd438589370dce17cc094815b02aa46048008ee722ee46440f0905e82b7443c7638fdf222e410c0f0912482ab07648049015072e14c2073c32501cd04a60a682ab047204a20a0c1190e1504ce09582d712d61a6422c412dadbe445a066d117039e4322044c6c110850216a3d90f703023fe203cc4e107f6127202fd56f0f1d00fe37b803d923a0704b43808913f900d605c8c9b1ecd00be0378840800300d487c82370002462c01f805f10a61ce401a848f286a137c22a83ff005e3fec0fa921f047a547c35e846d0f4a00f2017c001231606cc01f80012316017c4298739286a00d4236921f20b201ec87c936f22ce42a40fd848f08aa0b5401784671dc214fc1e1402f807e00048c5803521f200bc066405f806a43e411b92a7007e00048c5848f006a43e403d94ab019900fe0ad8035856200d201ec90722e500d609a803520b200048c5803d1dc200fc8bd80c51ec20154118944b00be1cecaf1962110a5017e01a90590002462c01e8ee1007e45ec0628f6104620a2201fc1ed1ff600048c5816f21521cf401f8f6100be4ba48b983091149017e21884272306236c8b9403f80aa08c4247944a807b00048c580cb017a45ecb858f60806b00048c58a331dc200d490f82bc806b00048c58a3305b23b82000c03f21f20b0c0008ee1007e032487c4001807e43e411b86c3006a0004095803d02920f0c03d810d2bc65a24a55972107020872000c12d20b201e402a803f21f2021485481ff0cce00d401e805f0d8627a473283ff084e460c28491730bd2000444b8455021904b601a8149007e021403c83c300aa00f487c805f1ca2394cb1581b50a8203ac20f913d0f8a2dcc293823f05c2459c197908b073a2e1a03cc03f010a42a401a803d21f2017c7288e531ec201e409690592c560e6c0da83ff084e460c89e91730bd2533449d894124c623149a5820f0a6a0ae4181412d9ec243e4854866700be1b0c0b1861904961bc493d4085806a079c01a803f21f20524061812d1ec100fe01f803480bf00d401f805f1ec243e41b68035010a44f4156918d1f2a04cc0f396d90d72115499091728267021489e80ff01fa43e402f86c31ca2394c85481332306063482c805916e621643e24133810a44f47ca80ff006a03f4156918d00be3d847288e530bfe22c414192992e7a561c450917307fe07f2042c035008243e402f86c31ca2394c0d181a10312460c770905904b6544c312962b29de09342a080f108420b94293405f806a0214770805f21f20e240f6405f808206940c5918320b2017ca8c964b0e69021601a803f21f201ec0a483c30282460c12d90a903fe22c409586c3026602120a0c03d01d6015403a85411ca2394c0d1818d227a41649a787c52872055c1f994aa826700d401f803d02920f0c075805500ea15047288e530842149c01a81490d861ac4b2595f721064a74124408580aa00f403a97231d421e7c9d6403f856204d40f640359ff6084c01f8035010a3b8402a8e511ca639948c18187033a0b2482c4085833e065c0c28132806b00d40fa821302820554042905902d2024439a416985820caa042c1550282084c0b48ee1010a3a820b4c03521f200fc7fd92ad23ea0b8a042c0350282055410982d521f205a48b38085075a07d41e192d306420b2c5114085a1f20814095821303ea00fc24d8e511ca603247708ea1275a122c042846f0dbe31e42c1858f0b1245cc3308c7f190a31f47ca84f309de3554a3041698696032477083c328723a820aac141006a07d487c82d5007e084c7fd86c303ee08d411c81b720b2459c1d080c91dc20f0ca1c8155112249dc44288ab02b209dc8b992510a11055687c83a1025605a4559813b06c6015c6824141842600d40fa90f905aa0334096c0550ae20f82066c0c91dc10216042812d064e072201ac141006a3b8401f82131ff6055409582e303c6220c85483d520b20d5414492290199055677081ab050e152442995d1099e12120a0cffb006a3b84018803f042607dc114905929b6224444282e3063e03862368043134d03362678852806b0ac401f82131ff604d47ca8035019a))))) (q (q (q (ReplayFast.packedGroup 6 0x4466542f98022281a17ac0111a950b9e0088b9085cb004458742e38022351a170c0111a890b6e0088a2885b300446a142d7802228aa168c0111a990b360088d568597004458842c980223302163c0111a9d0b0e0088d608583004468142bd8022330a158c0111ab10abe0088d5c855700446b3429b8022357a145c0111ae10a1e0088d4884ff0044559427780222e52138c011173909ae0088b9e84a30044684423d802232da11bc01119fd08d60088d048467004450942318022210a115c011108908860088d74843300441c7421380223212107c01118f908360088c7e8413004463242058022320a100c011163107fe0088b1483fb004458b41fb80222bca0f0c0111625076e0088ae483af004458d41cd80222c720e4c0110719070e0088d728383004466441b3802235920d5c011190d069e0088d6882b70044685413580223312051ca2106363a1c0e68eac80fb17944178526804b11d40d086b903ea028c03e846d026a009408c809b088a17343ab80192ac104d623a8011029205340ad95d1034e210c2a740a38d7204d423a81a12ba207d403f80a30cf1069e008835d089d04d60088475034e0e4c09a8a04834f11a423994a70ad906961a08000813b0274097c43901b1015e02b8113025e511408640578342025c7d881a5012e3ec40d08011060e015c008853523d506960088173071a0f7a0d0c0110269066e2e581490bb906664068049078e4eda0cbc11f070a0a5c19941958b6a03620c5c44925ca03620c4c4c12d3905be342800081b3004402b816f01b1060e1fc837e82df04fc008816901b205bc008816901b234f469c8a25030616ec29891d70ae1060e0089331069605a406c87950a661a4c9618d3a82df04ec58641698022015a095c387260a0e1c08c89a9053a0244046825081b300446c5812b1a1e34d40b48d8d02de2c8c44996fd2662333c6c3834b01b105be00881391a6905a60088d35258605a2095cd8f1b16004469a812b02d304e4591412b802234d41a9830d2dfa04ac9618d8c82cb592c1f193b282a302441c5412b9b0e363c687833d16d503661de8d8e81af004413540c1a1ea3af420390f2816f43dc87182e70322067481b820f1f9d02ce042903703323eaa051c0110f9a1ec44218012813b267c823840d0636031a04dc9b503e901de8bb8ee7080e4602037c1eb2bc6092a033c6b11041017e08c868080bb00441ec84b90c51013600891ea80930044b7240478022542201ac5592801004e04e803c802301bc1858011025600d46098013008e153c4c1805d006a00440238c1300264f44095854f2ee213ec201821b0136066c750832b0145011e17e8011041a088402382010b8a01242c495b08093304c97a8012808f235401ac0b7006a0b5a01ec03d0092011c800404982de5a8201ec00902de448a01ace330025004609586470b8a069c0378c13025601bc7d888b10c8e1824185803d05fa1ae41e8804d00822184009837906ee0dec1428011015a4a6c71992f51d4226842ab8075270200d464d80c1080616840b28f3103ae3ca201ec72b02a20fc406b803d0f561042023c1db000100a64ad854e8027004c03380132562004c16b804706160b1c548401386160134059926d0082017c0248029002604ac06c80270d72231c1e8929b2c8e01dc7508b610a8201d44d0858d0dea00d40c48c9b101e0306b6080c11ef5036602680b3005201240958285184e01da059c12b00be013400980490a9e00a4b23880e80bf013402489452ed901360379294807f00fc14d8ec4807f075c0ee8ea8805301bc46a4013807e004c2c7806f13fd004e0148013005a0134095403f8052004c016812b009a00fc014812b03ea01bc430805e809b376c4668687000100a60098029009a02cc037802d025614ec330812b10c222c418e863b10b902ce0268029002600b4095804910c249b4463830b0e56104431d831c812f06fc4da404d825605a4014c06f009a004c0168029025626d41f692670722144a014c04d00520884bb6404d802604ac0fa80490a9e01740fa803f80922352014c02904fe012446a8013005209fc024812b012e01742a7403d83ae436a014c01302560a1409587ff0a6a01bc014401380de0034059812b007e009c009803d0ffe01bc17a804d063a0be493688c70616035e0a896c08167004c01f8027025601bc17a88cd02561ffc4c9855080bf14ec4668660807f004c037812b10c200fc10682ad0d720f444668dc90cc2186a01fc01300de0f04014c12b055a191c45885c508b214ec17f86610f4e2172009c06f007a04ac01f801303ea009c1d880b30455004e095814d012e009c4da807f0b8a17342ea83ed005207cc32b875909a610b4212805f0025025e4ad812a809b33b419f8cb8807f04ac04b94a7007a00fc0fa83b50256232c3b3804c807f04ac04b83c1004e035c35a803e807b04ac3da806f06fa060c04b94a7007a1ed40c1818b060a01bc09580d90a9e179c3d686611a3e0ed419f8dda83170df40378305031500f635a80d7007a070a0c5c27f0256025c1da88cb058e48c20c1c30500de0f040a483050f6a01bc1be92892c9604ac17a86b90ffe010432385ff0c120f4494d8b6107861504b9b937d0b1a1bd401a8183031305441f880c12d81060e4c98c9b0466372201ac6610e5600d20b7c1dd0dd5) (q (ReplayFast.packedGroup 6 0x3240fa804b12ae038a025c1a303ea0ee405f80d9015627c481b817900fe3e140258fcf006207d400095db1106222493b887101ca5cb406f95f121ba034c2fd8767082a43ec30c94db02da07dc10b82b9129251c205fc9f1206e012c0bc80011f9e00c41ff95db0fae222a05cc07f022e059a05bc1690cc203240198ee6816719840048ee7002602fc0868f6681573af405990f680fb01f4b738d1e80fb206c4198d2280f340041d38fde80db145c07d9742806705fc019816900da0eac04981a1004a0b542b8801d00f20644071838504ca02ac045407980da00cc1d581a105aa15c40b4817f00aa01c49d983f101b2022c3a581590c7e0132036c16902fe00cc07982d504f601b407193b307e200ec045838f0e961ce49a9815900f2150403880b700fa04141e885530aaa06d416296d9049502de07580f101fa054413280b680fb00ec16a80710d62150403e8125058a154c2aa8b7280fb150491c83a90286030415685af031a57c203cc16900f21362036c03301e60b5413d816902fe051c04580cf00fa3a8405c832b034605e43a584cd008a036403683e71d7a063476f40cf81d603bc1e18151034604343a5815280fb00cc07982d500fa50dc1eb407d819e05a401980f305aa09ec0a3838f011601ec0bf819d03ea05840bc82c529e200ecaf184e7295603fc14183e10e96521cae484210c9e4c6c03e95c7039506760678169006603cc16a827b028e0e3c045817f00825b6402282ad2be207e40ce818d0b5e1cd408a82a72bed07e63a587331386100412483072a21033e0b4803301e60b5413d8147071e022c0bf823f047207d402282ad2be216bc067818d033a1d2c7c8916f09e645fa0cec19d1f25051e0b4821d258103ce0b4817f0ea2009c39d874d034207b4048808d028e07e408980f32bc64eb414693d281e75bf40638be710aa15042db85cb01e61dfa0fcc08b1d420cac3d2414782fe1cec013875102d24ecc0fc85690232125410c82431eba458c5218207028d090e062805d074629fc7ac421d8b1e08c20fcc169256e08c20e5c1732bd9068e2008412833b45c4279918683233af487980cb21ea134c3a580d9081643da0bfc1690289056687b80c31ebd050e0d18191206d030689d90e3031a4122042d3110b7a4e92019c0330806021407140b3881643ca042c40302d200cc9d983f31f62022c12c8e2d1e82021406281f921e902160428fcf1c563d0487b9037018a067406090f4806700cc20183f31f6205a40ac80552bc609647158143043a072c09f802d02fe43dc2318243016505feaf1854129a200ec0b4822b2a4205fc3f683c1282d096612c82730276164a10ec14321e9072e2a0816905c20d9c23a857102fe152a0acc1532a4e05e20a1ce2d1c563f3c02a8e6521ee067405980c1836a438a019c3f30cfe2034019805502d2022c09381132dfa164c060830b064a09dc2b88901170255941738125124e163c47e889d090209c2060c03302d2022cb7e82bb07e6049c2c980ed0226100c13a813f13ba2f041e195f72be20aa4a1b408b83960e72019c3f300660aec0b484fd0fe208aa019c40300f60fcc7d880c128ea11c40a1809103d600cc0648def1d0e3b6c7568159110608742c787ed0742044cb4a808a874305a41ce813f04b1087606484610c6a104410e8ed9074205a41ce44119e924dbc74e83d51dc500ce0608471028607ac04883f3080601ec7d88fcf1d7a43cc83c815911062224438803308c218d421984110f3647a47a4936f206e0f5487d443387e65c62208d0f31d7a43dc20580d904564da42d39693016900ce3f890f300663e14af880e48287100c1f9814309aa0e343f881252cee57c4089827702722aea060c40307e6030406c84390bf21042209d0f501963af2208c0c101b210e42a0843707ea194a201c1a103e103060608401819e032476e43f387e601ec3a38403019e032c2008ebc88070fcc03d87470e8a43d40648edd080300eca0783fd82d208c21f9c7470e8a0fc61f880cf01863d721f8d0f5018a3d020dfd0f521ee10148794117822e04640df81c687cf3a74829840b20ad0f8e87985c922190f7e115919e818f10e406380d8811707d404587ed0ad90f662c78ef1132205121e8c125283e20c435843c18b1e1df21dfd61b01b10bfe1f980d880a701047d880530b8a1e248fe89b505fd0ef60b981c928e1069634381a4876b14f406c43b18b520362170c9bf05b2130c17043ad8c1e10cc01743a9a94e2dca04cd64b02a10046008809883a700440e94089802202220e2c0110389041e008810682fb00440be43a38022271a1cfc0110fd10dd6008837486e300441b8439d80221a421cdc0110bc50e6600884c4821f0044087439780220e8a07ac01101e90e4e00888ce872300444bf436780220d9a1c7c01113710e360088954828f00440a3435980220d620b9c01102e5081e0088206810f0044043438b80220f9a032c01100c90e260089754870b00443784259802209621c0c0110ec50dfe008854c86fb00444a9437b802234321bcc0112b990dde008957a86db00443d84363802255621b0c011117d0d7600894e086ab00444d84333802226b2193c011145d0c960088b96863f0044525431d8022291a18dc011135d0c2e00889d28613004451f4305802228da144c01105110c0e0088ccc85fb) (ReplayFast.packedGroup 6 0x22c442e85670d722fdc07080d8813306847d8816900261cfc3a281a12a461aec04c954b0139004e0118012815f3ac4202840d1d5d028e86190bd080e3aca04fc43901b2027c05180bf1d81028e202840d1d7d027e21c809f01b1026621c80d90096028c04c80af080e3b0c0ec8e8e815f27bc88540a38872036402580a3015e10344f580be815f269402540a3880a102c002409fa2223b0c203910a813340440ec91108107267c8238405037e56fc7e9407da382102c8d8406f819a4602032c0f92b49014626580d8809b06ec0054049808e04e41a4402386da01244068023116e1f34032858f1de20bb44c1811912ee1dbc300867f0d2e0fac05d839711fe0364a5386972bfe0134266923908a5013632683f52cb210d401d850f0789008e04c808300de008c03e82c706da2034024804d06f6163cbbd8305102e207c0d981a70f2a26d404780508133020c037802300fa0b1c1b6880d009201341bd858f2ef60c1440b881f0366069c3ca81c701320146032837100a20e0496181d281330db440680492ef60262041c06f004601f41b6880d009201342c7977b060a205c03d81c701060266323802081070db44d08083256d01f61b6880d009201bc1bd858f2ef6008c1828817103e069c3e385950f160e5c27182d30dca0fe4032857700fa07fc088809f00f60db4026806f06f6163c40680490f160e5c2718023034e16543e3977b060a205c40f86e507f20b4c032857700fa07fc088809f134e01241b6804d00de0dec2c7880d2ef6008c18288170f160e5c27181a70b2a1f1c40f86e507f20b4c032857700fa07fc088809f021a01241b6804d00de0dec2c7880d0f160e5c2718023034e16543e3977b060a205c40f86e507f20b4c032857700fa07fc088809f038e00ec04c409f86da012440692cf09320e6c22093cd06d50266011806f00fa07fc1b08049009a1984b0880270146082c0e4823f060e1b6c1bc818f1f9901f6961836c80470db40378023103204ec96181cc8047008c037c04d0cc20cec03e405188861b4c405809f26bd01361b68199256d008e008804c8037008c00d40318a820362011c33b0682348200ec15f08fe07d200dc2ab067e08d2005c5cd001600c4a8883ed006201bc12481c90132008c2e685d90baa07d400d87e707da002c00e866d2a2e0544275866f0062035403786a100a215b42c180490122171452a80b1079213748649117239246c480a906b13c206044e240998bb20fb4005801d03ea19b400d951702a213ac337803101aa01bc2e685d50fce1a84028856d0b0608aa042cf790186445a028c59d0b3251d41ae94d1009201440e483de804701bc01885d90036024404683ed049a1b540e4400b803617642e685d503ea1a843f3866f07da008c2c1800b2c2e014400288f101923d1a005c5cd0bb217540fa801b0fce008c2c180490122171452a858900de0354018800b005e598c0e48173020e46aa005c5cd0bb217540fa801b0fce160c2ad8091011a1a843cd80b102620f2426e823f0015008e09281150226006c048806f00620fb404287350392092200dc1690035007601d95170d61006e0fa80d500361a640be401b80de00c42ea801b054a07d406a82b50bb209ecb31401b8bb20074011801500350216037803107da0724126406f80de07d406a811900c2160c0e2406f82324ea40fa85c50b9a176402f80d50cde0fb42ea87e7011a4bd42c1822b053a012404881510152545c26e83c91e06012426e83c90192445a030c1f50cda19bc91c8e090ad900c60fa80d500de0264018858d07560ddc0be40318b8a07d404c83ed0182023404880e50bb200c4b2583c2806302642e281f50182024403785d90cde0fb4ae080af02a2085439a8061001635dc1e4853d0109002e1f680050192445483f8fd5207600c40c2830107aa3e24005886a815f0074a5c92e30921026603781f507da17542ec85cd0d36208c08b899f1482032c1e180a280df07d406a806f01321a6c3a2896b02d2086a04cc1f508e203541f681050496026405784dd09b600bc99540998bb2035416f8098820b07d406a82df012202340b8406f80de07d406a83ed0d36041408bc24b02520932082c1f508e2268403d812d038901be0fa80d507da176416f9475011a024408281710492045c037951709ce0f0c20f85410d620b74afb41178b9a13c449a4105812203960b8824a81c707d40dd8019940a07d403f94a70032038c2c7810502ce044c0724105a58a038e0b480e281e7044c03f94a70362024c3cd83870502200419680dc803300640fa8e3307c100660fa83e10b1a05a4502807f05aa529c04d81670226006404595f901b2013431f835681cb58241de40e384620db401e40e188160f8c0e781dd217d033e08c8336817f44242059110816717dcaa2404b8342012a055c5630aba15ac317404b809602ac30184750182068c02580ab0d7611d405940b788760362055c1a3009611c405f80cf016e02ac87980d90166012c06790f71f9e3af40a9847109aa0354b8e860121fa111c7c240cf88e217e43a080c1ae3a035426a40bf809611c4020860526fa529c05f874124721b7205fc04b294e11c4020937d0c0a02dc0558e2b01b21b74059c74509ae02ca025c0e3016e012c45880bf015603640d1810d09a20e4c00640bf83460384071404b93e2))) (q (ReplayFast.packedGroup 6 0x8bc11240bb80da08a408381f1004e00b42fe88f1058901b6021806c815f1294044c75b005901b6083806d011200b411f810f094a00bc1d680808113041c036823f0c1e05bc42a875b030216f4118406d815e041c0b7830f009a02ec01180430756521c42a816b09ca03ec044814b0bc21da4073851f0e1e01b460c81b92a4e07d2073c4e5294e0a4a044c14702b2008c187804d1bd2217ca9082d503ea178404481b901ce149c118876528fe1ff2073cde90a4a039c0aa40fb8086041c0b783ab02d6521c05d8023015e0c3c3128131028a217a05dc30f020e02bc0b3859902de0a7431286230c4206dc13c95d10afe060c0dc802d02f205640af80bb075a09cc16089f90dae05fc07d41b7853a041c0b781b70262010c0b541b7820e05e40ac81fc81f7093c12581b9036e03ec0e442cf826200b214ec10702de003c0ac8043051b0a342d541678ba6053416a81672a4225e2146c4730afa21520bfc04302fe0a32057c29d2dfa041c0b78043015d0a760b4808a845f189414e42258d560a420b7c6030bfa08fa0b0c22f047607d20a1c33d02dd041e0b481430676041c0b09566832707d4190887e82ef0b3c9694167857607d20a1c08b00460cec0b38161061e0d2449a80c30f4a1d441448143044a08bc0c981770622056c28e822a82870cec0b38161061e0d2449a802301861d4414487a50286088c116817703260c44b41815a8327174474081931f85050e19d816702c20c3c1a48143126a008c061875107560d3426e43498676041c0b0814b01d6040a0abc5d70956055c735887b1bf5055e0ab96ae815315a408a80a886770cb419d84fc8433046408982188677181c103c043040d0cb602183ab02f90cae30381a302d50b8617084630e3e1c348c2416d82da00b2187c3ab008a052413d430b944e056a180c027005902be1d588548147028c097405f80be056a051c0af01450bb6016822b094906f60de815a85bf0b7c11e42e188c645e4383917c85bf0b8444d414f829e0534982815b28ca0b7c170c311061e423216fc14f029a4c140ad889b28c90b7601689bf09862982169d15b22aa1bec8ae407d804652dc03e84b5104d05fe1da853702fd0b3631e84c123810b167bb8f730df63dd2160ce2f1c6a1bfc71c42b780e60ada15cc2cd25fa0b2215bc07100550ad60db815a81cf03bc07342a59232056a0a8c605127d03ae07780eb02a10a7607280d88533008c01680b709820c6403e428d8dae190a141c5170a4605ca140c377045509e623a81f484e317c43ef950b26b909663e6823084a31d74016424d8e7e574400942498b060ed42d5424383960f0a120c33d02b508fe13c8757005908f6197815a846f02040b940bb81760ec211ac0f924a908ce1da80bb0b55077622481dc83fb16c42d58581005d056e0ad816903f9087602c807484375744016420b860e58920adc59f027e0e64b7e823300464b0c0b2815b047a09441c494450f3208dc10584b90062142c1798886842f1ba401642158c1e00b2105c2c1046e0e2425840e781ce149a103c3ab02d5080e0b682ff02e507f668f81fd1a42080c1a5836126622c0a0fec1fd25862c0a101cb8b046a0bec6918c3d1a365bf409c8b0283fb04e411a409585fe125a016c02d02d202520fcc0f5033605420e3c0d92bca05c2016c02d254e071c2c692c10059077617f849283a723a412041d180a60f620e5c1152bed04ce09981ea823719fc28d40f5823603d20e3c0230721071601188568143014c05040ab8ab202aa0b1c58d02c5006e029801a812f025c0f341bf80a60eca052c5eb014906ee13a839e802b005410141b580a60d420d8c053083906b602989b28353014c4ae41a380a60eaa0cfc05311e5067602984d48333014c046419180a619420c7c05313450636029899c8303014c1e3407587fe01d20bfc3ff07d105f61ff83e482f30ffc32c40d9887a03620b9c43501b105c621b80d882db133406c4167884a03620b0c42701b1057e1ee80d882b310a406c4153883603620a3c41901b1050e20b80d88263193406c412d87b60362094c64f01b1045e21680d8822310ac06c410d88620362083c42301b1041621780d880e301c406c407380e6036207cc53901b1039e1fb80d881cb0fd406c40e3903a18aa070c05312f9035601185be819b008c4824017802e2532064c053035100b60b4802c818b0d04025402d812a00b2005c00b0ce2038a016c02d027607f203ec07d1e05030e2a28505033e0eea060c6330d961c8a05fc4a3286502ee26880d8813b009c18380f100a609343d081bb0f6e079c15b40998a220002040c58f024a15ac97995fe80a7068400b885b003100fe42e800121ee0744853403d84da4b8200bc03d0342005c0a68299256211c4235803f00a6182c2738e2f018a37fa029c47129a238c40628e00807f00f400b82990d520e3200bc0171f62008200bc017007a00ec4d086b1256d00f60b4885b007e06842c7802300a625ac4b8803d01ce55043e687f90c0206b40604053828a00fe0d0858f013200fc3fd87f70f961f343b78053013500fe05d81a101320b54020803f13421ac42c7937d010248e4a53856d0fd64eea01fc0bb0186025c05d81a10132012c2c7803f013a02fc3fe40b9a94e02e2061c0bb034202642c791fd017f1dbc02940bb8132068400c409d8342) (q (ReplayFast.packedGroup 6 0x13047098133039500a600b867108ea063c00181a300ae00a40b9806d0d7a07740a540298006015c00b867108ee063c0d182ff02960a041198023015d005e02b826d000611d40c780170652020c4cf9047052a006c17f80e68037000c0d1805702b65aca00bc057000611d423b818d0322063c0d181b1036a1814a53923906b60b84178811301f5000e1d581a1000600a402f83ab00ae5d2413680570046002488b84c30035000e00b802900c20eac2c6804b000613041194003837e09b402b80028097018401483ab037e005c13680570096000e4cf8f4711be02f4001404b80520eac02f84c3003600ca00bc1a30052012c91c801680971664b59401780c200a42fc83ab015606440d6858d00be015c00b8163022a044c025933707f60422025c1a3016a015407d804a80c30eac014826d0b1a017c02b808f00c20bb416080b9003100a602f80570b1a00a409681370756009423c844b1162026a096c0290436008c02b8141028e04b40aa83ab058a14ea0a0c0291f6205fa096c21b0046015c0a383ab0d7e14ea014c21b00460504180815f24da00a41d5405f875606a402f812d026e22c400c412d8b1a086c0098fb10436004c2ff80250046015c29d8479028e1a5420a812d047608420d4c1a1075505fe126821480bf0eac1a2805f034206fc12d801880bf017c0d08061916207d202fc1a10bf206440c7817f035211ac23b84750982015c08c805f061e01846bd94a703aa237c28c8170868b015c1d5826d034238c47178345133e01940a485ff031a063c178434587560d140dfc5f9037d0d160a683ab04da015c0d08e2f0346444c34380f301d5056e1da817280af015c1d540e78df21e5a036c6f901cd00b6036815a804f009c016424d849a00b2031c6f900c50cee37c943486331be418c409d813a00b219bc6f909b90c36ac5802c85bb1be416e42858df20a12140c6f90501096612c815a82f31be40bc40b9861a02e2094c12900590a6637c82988407080c01640cf819e056a00dc30d003507460e8815a81571be405542f185e2056a19acaf902b503ce079815a803b0074016409b861a026a012c0250059004e009802c81af1be406b41d583aa056a0cbc19702b504ae095815a80530c3401441bf8df206fa198c6f908c10cbe37c837483e707cc016432193be056a0dac6f9036906c637c81b0862326040ad430f8c4e056a176c30d08890b1618689b4833b1be40ce4181830200b20d6c6f90359064637c819085470a8c0ad429f8d5e056a0c7c6f9031d0a2637c8288831b1be40c6429d8df20df214bc82f00590a4e416802c81c303840ad42918df249d20d4c6f903510a3637c887284f34f74016424f861a11920f4c6f903d1005e37c80168497300c0ad42478df21612120c89302b508be37c9718845b00b43ba815a845725cc01642298e16056a112c6e10059088e9ed802c843b4b140ad42078df218d20fec90d02b5074e37c9674839f1be4b3e41c98df259ea0cfc19f02b50486090815a83731be498f41b7a8b2056a0c3c29102b5060e37a802c82ff1aac0ad417d8df20cc20b7c7cd02b505ae34c802c82cf1d3c016415f8e9a00b20aec73700590566396802c82ab1b8c01641538dce00b20a5c6f90dd9051e3ac802c828b1a9401641418e8600b209bc73f005904c619b815a823304640ad412d853e056a091c29702b500be37c802e823f1be40a2410f8706056a04bc30d0391015e08f8169004611ec04981a108e20b5402b8053288a043c00086c5012e14eca8b80eb0e721a1c0164097812e006208fc47b02b6014c025833f01d611bc96041118d0e03aa087c05302b603ee19f80eb82d2012202bc1a1011e03ac719805681d7074c0a040e7876a008c17640bb8096027c0e780a280db0e1c08f8247026d009e3ae8151002500861d5800d800a010c083800d0b7a05f2006c0eb000b01b40028027005a008426084bb0986003409683c905b202c4040c13916590036083806d004e00b401084c10976130c002822d008600341d583c910aa0b6417f80f9092208dc0f885671b5222e41488240801b02040368027005a00842608111000a088c116829102b60514011800d01963ae41888eee810301b4013802d004213040a381070ace124407340218046025403680050446009c187822b0042020204ac06d000a088c1168107230247248cf87d12192478445188d3081e0d0a002c0bb00da009c0b48005012a03ec0118107061e048c115810f0bfa081c088412387560202087d01520d6061c8e040fb82d24ecc04540058176041c18780fb012a001408780bd1e5e3c847bb8f751e6e06141db410f83c601b204ac16900da009c0168107098212ec25784c3012a0eac6cc40fb83e201b205dc06d0452041c013802d0176130404a80e7005a1304075c1070491039e1d583c8817701b410f82270296010c013802d020e07c405d8059043a00c40888153021e056c3c6832f02460cd42b180e72a2203c41a240e7829603ac0ae40bb80da07c410f8227004e00b408380bb02b6043c2fe8625098e041c0368027005a089c10f81f10176056c087815901ce03ea087c8b923320c4486290c30df6431a07dc107008601b40138227043e07c405d815b051a008c0168653028a1f4445c40e7806208ba05dc3ab00da041c19d82270296010c05d885501f2) (ReplayFast.packedGroup 6 0x129c03b80cb00d6199c7ce91cb04e24052025d6fd00624b042c78033065a00fc18093310096475c0fc404b800605a4118807c801f000c703858f02d24cec15492d30616029ca5b800f018e028c19e8313179a0c8c1af403f80065bf419680912582163c08082f30336059402593b302d200fc99d82a925a6029ca5b809f001f17ec007404b8006007cb7e8169004a09bc5e58bcd17822ec4a059232807f5bf4960858f003e05a4118803e808305a40128dc91782328445e8ce2807f05a4012802914162f02019d643276500be009801f001b000c009956700764ecc03d96fd2582163c0cd80550056034c076806726fa221c9988169004a0a8407482a9005e4eb418082450472002c00e8231001a178403c94551f360294916888910e2037c7cb83a71f1500be960858f26625bf49d980b103f1007e0b4801f036500b60188886803f000cb7e816905620b64998834b2582007c2c78031055609540d3401fadfa05a41589331069603b4960858f0556280c0d34013807e000c016801f02d2020400f8139000605a44de802f02d22d343ea801f004a13b429787790066004cb4381fd15ee3cfc4ba88c311662d42019c169169a1de4297801f004a243c4c6898b1222248c4fa8f3f00622d8457b401389da05a45a687d5003e2d44324801f02d20d2cb5496b1002600ca016c00302d200b45a88b2d169e2d3410e80030f2a4bcc0b480d50a5e060400f80252b72265c49181c505f64f643d9403f827e007a01ec053023205bc190812303ce04c2019c307064207f415282a327a900be13d80d4805b04e400fc169003604ec00f402784160be200fc003005e05a401282e503b600fc2b984b9124a249c49489030c96248c00f81d7039a080405f8bd50f2a14cc16581d10ede1ebc3188027245e0782013c02510ee12c4013401f80060c6c13d80030faa00fc4948923124e192c172802503c208041bf88052b4e0f3400f804b03f5007e001803105ca00bc0ed831b004a03c401682cb003e0732016c59b040605b417f8129059e089414b802c805f000c012813b05ca00bc02981d7007a00fc493889d152a00ca01fc00305ca12e418d80252aca09ec0f0403d800607343ce805303ae0b9425c82010a661a4c1b2811900260d2c14f40138006014c1808169004a08c400980410cd24df40de853a805f000c09d82e509720094017959d03c2559449288c3007a00fc0fd92fd0399012e7ab827e807f000c09d802f2b3a078401282e50972559449288c3007a00fc100831b0096075c0e687c70f2a200c3618307013a592c17783c30a2a1ee2025c003027600bcace81e1004a0b9425c9565124e0804325880500622d8201fc003069600f4012813b05ca12e4017959d03c2559449288c304024d640e6403d8006009409d82e5097200bcace81e12aca24944618301056a073401e834b021e07ec9da81d70302163c070819e807b00d40c3402f80060b9425c857302d20094017800505961b0c22185070a02073440188090f761f1c1a58186806712e401293790ede13f40fe82bd0ef20702017c169042e0012016d7650bc100a601283d2804f0f340188202804b05a4011401b803607fa00fc49f0ae6110c36985070a024db4b05837303ad006e001802305b2013c0d94017809a1782001c3ab0342015c00b80030436068c00d82310111006e00d8017011e0094127811911d205ac0a28027003e163410d802302b2054c71e846b0451009602b80170006086c0d180248037015c00b80030436068c00d80258462094200dc017004a000c02b801f013e054400b801b0436004c704923900660cfc08c825912dd009e02b8017004a000c00f81a30292053404181950335007e00b821b00ae09a400f8149029a0b541828013133e056425f84ad03160c9a00fc2690b1a006c00b80250436000c02b801f025e031c05d81d9067e04641168027005212fc25482c68053015c001812f1d1a28040794027802e099410d808a803f009c00f808f00aa00bc05a4027870a099402b8017011e086c0018093004e00a4016808a8053006c19f8032803f09a412b8057002e00942c6821b08920c341498093003e083413c82b3042e090c358876b0455007e2c68017004a015c224830d052613a400f81830b36023c10d8023097e00a413c822302160564037401f80ae163400b80250892024c186829300060a0c0ee805507861ac400f402f80524eca00dd445003500a602a85708037068c075401784da006c2608057002e09f4020806500fe068c001823f05da1afc35e802d0222444a00dc0570006005c11f81a30036010c014807f0d7e1af4176802d022200a402b8003002e08fc03f82ed0036010c08c86bd03ba1afc11d828f08d211cc16a809904da068c71b91131c6a40fc8818335095e438403182bf02ea33841a082c88053005c00d86b903e9006e02b8003002e09b400d803f00ca046c38d9123034600ba00dc01700ae09b4001809f007608fc16a86bd0d8a015c001809f00b6056c00d8023223a448c3888084802f09b400181a300ae063c23a846b013e005caa5802900b60acc01e817301ce01b201ec05704da000c23a809f0052016402a80172a9607dc0d181e9098200f47ea91091e8e272c81d8039016652d2014c05704da000c23a809f0076005c03f81a303d2064401584eb0052)))) (q (q (ReplayFast.packedGroup 6 0x1de40d9805b2aca2494461830703824bf40e1407f82760dfa03bc7d500160064007857b00ce004c158805b2b2214cc4948923060e0d8c08782bc802715ec17992550b1203e402e80132b2202e4494406789fa0aba007c7c10af602243f08985131a230c496800f00b658b4ab295910a524954157405583ee051201dc1c30ef20b0a010c02b011208c408992cd0042005c064803b027e37743bc8dcc8077002c01ad1db01e2449a010c08902264b34179802103660ac417481a6804300ac044811300b24b342bd82f3004224a4495892312c6015400e8035055e0b0c29980a506c64e5a01ac2f3006a057c3dd87bd032e0c0c0bd81c2806b1de40e1809b04960812015c113259a0bcc04e80a300561f04192836302be09da015c09d0052027c044812b040a083c17481aa8013002c11880590012445c19f8107032a443c8938f8b1416184a00ac01501ea471a010d5910021003e1068021001e04d2010d5c10035005e00b80198f820cf40a180d3027e26144c788c311ba08c41798115231200645e780a51bb900661a98807015e0eba00bc00b03fa04fc00580171952319c00c93b509fa265c5bc8ca1194a248c7ab4017802e04ac044800b05e613f406a80cd05d247b200cc34b266206ba006c13b00ed002e00685fb001605e4073813301f255bc0d080210289002e00685fb294e0ab4154803b004608c403387870b1200640b1811f03d600ac00580348033008c00c81f5002a10540cf406781ce003201dc00d01ce0034a9f92510b7900d610c81ac802b065408380148057180407984e5025900360b4802b01ae08c401182a9055a4b8c01d80c3001a028c0188035030100ee01180ad0116559c018819502fd00d6006815701b206a40d2810680570aa41fe80ff0056148429282ad02d2008c01a803b02e604040b381b7029a062c899403b832205fc056403582d2008c01d819517d601c4ab780f30336019c03f854f011900aea53802b028a06341fe816924d200d401182a9060e06b404b80ce805705bc07e803b055a0aa491c897b0d620374015807f03ea058c04641ad85be519411e41a9843e089c16f41a59fbe43fc0b181df22450326026809d01360322094d2db01bd032606f92db025101ae0b4806a81431db4050801f27fa0322006d6eb0019068e169800c8287050c006400380060cec006419f83ca00320cec00327450306060800c832b000c18c800c83230b34006418f801a000c19b418d80065a020c5c00305ba00320c4c2850019061e001823682f305e400641838006071a0c0c003053200320bfc1890019035e06b800c82fb13dc0064175867200320b7c00d00060cc20b6c1bb001905ae197800c82cf000c13d416380060674006415f8a8e00320aec25f0019056e2b7800c81c7038c00640cd800603320acc6ef00190556527800c82a72f4c00641518d1e00320a5c2eb0019052638a800c828f120c006411d823a0032043c003010d0516144800c82830a7400641378da20032099c291001904c6133800c825b0034001828c82530d3c006412389120032022c00300890486472800c823f000c123800c82375d640064115801a000c117411199a20032087d2fb0019042e612800c8213003400182068203000c9d040fb8006074c00640f580065ada079c003039e0032078c00303920032076c003250d03a6877800c81cf06e400640e1a71a003206fd33f0019034e8ce800c8197525c00640c7801a000ca4940c59312003205fd3c9001902f622e800c8177307400640b9897a003205ac17d001902ce363800c815f1c1c00640ab8c6e0032052c63b0019028e139800c813f09b4006409d84ea003204dc6cf00190266366800c81271a24006408f8d060032044c6850019021600188548107000c17340818006369a03ec0031b5101ee0018daa80f3000c2d2407780060b9203ac003165901be00182e280db000c16d406b8006335a032c00305b1018e0018a6080c3000c16b405f8942003202ec4b30019016e25b800c80b312ec00640578986003202ac7250019013e408800c809b20ac006404b80060a1a020c727001900fe12e800c80670984006402984c6003200fc11f00190076394800c802f000c006819d0349005607c956e80275bf400d400fa5fa069a006c00f027e000c0099331069600a400796fd120200940068529006212fc2d18925118600549a28543124e23f4961829b23ce0a1a00ac003001e004cb7e8901004a00342948031097e168c49288c326620d2c014801f06124b042c7828b02ca0d62006c003003a005400680130b3a4ecc07693312586066cab3888700aa01ec273941726fa090c1e1807503f20a8415381290602005a00ec0130076559a00ad6fd00250036001800d002605a49d996fd26624b0c03d819b2ace00ec118824326fa0f0c15080f5002a0c0400e81f2801b000c014800f002605a40c093b32dfa4cc4480819b06960034ab383c3024203d4058805d072a0042014c0290026007c017d2c3044100a600180132dfa007c00780250faa066c17a82c309725594494892302ca070c1818f5704d5007e09f800f802600bc018801f02d24b042c78033001e03140d08bcd046200a2007c033020200c4b7e92c10b1e066c0b2801f27660094048832d007e0c040f881ed03c60104007804b02be059c0ae88750796) (q (ReplayFast.packedGroup 6 0xfe00081368077048c0054037818a002201ac3cf001100ce22b8008805f0274005402d80020d1a015c45b001100a60498008804f017c004402580b20022010c0011b79005e0008dca802b0bdc0054003800203ac012801705fe000c01880148007003c08293b300160094046802102de02440078051004602741188e3b05fe1b5c4438017223a000c053817d02ee03ec08487a2804b00240058021001e0274028802302c6024c11891228043000407592690289005e007810d022e559c00f400f80420bfc00c8031001e05c40398071004a00240b4802300b24ecc96080b10b1e08c400b4025803e163c0058169027e26f4414400f8002008401882ff004a011402182bb033a003c04281870b8a172c07593b3266202c43bb81450325009600096fd01d60efc010c02100a60244012832d065613f2012c00b00125674010805301224b0c2c7816900b2027400c813f024a26f45a085690d620f3c1598145221100860058001001205a40118059003e4eccb7e80b1003a04fc1fe832d2c62372a00fc00101d50076005800900b202740b180930312444a00dc2270289006609c800a800305a40058009009a0002006c13f0017003409d800d024e002a006c1690046006410092c3001900660048169003a006c02d80230ae6564449488f5124600040eb80530a664bcc0f0801f003207ea00fc00906360c1c0aa964b002300c400887b8803b0074004400b80160094043401d80460004005802e8033043c13f401380120fbc221805d0aee14b41e7942b08bd002e01281690016059c966801f04160e2c0a7400b8012002c012805900320084ab2892511864bf401380bf002604ec00e819900a61f1c01482cb03b6080406586c3256e02440544029a5860072010c169003a163c960801a803b002400c8169004a007400082aa803b00240b48059004a002c09d80132aca249446180bf003a008400081d68043009400581132766535405882b8803b00240b480250002084a00cc00902d2002c158813b0026078416893b3258202c42c7820f02b60a6a009c0090ae6110c070400b843a004c005824b01d5004e027800902d20002005c21d0015004604682b6801705a4004800b00ba008c1188195002d002e004802500b20044005801300020904023401182d2008c11880108027008c00c80130555006600485730032084c17e813b0f3a0dbc0eb80e32dfa14ac14d4019801215cc04487bd0032082400e89951336227449687e12aca1dbc27e820e803b1e744a89343236a076a00cc009013600a40ac815d12be140c461811a802f05140b69116802b036408380b68027002409a820d0052530c04d81288023002402c818f028202d48e4400d80120004145400b80a20922004c00b02d20194006800b00124b0c025400b8012002c0b4813f258601f2007c0310305002e09c813f02d201d2004c00b001205a4031816700f2020409c8075001e0594035400fa6620d2c0b4800905ee30f403d400b827e00260b4806102ce01e4011806500ae55944958963125223d449189270c9614ac2ba806d0106028c03792dd0ef2029409084f52482054c3d7865f006e023c3c94001801600243ea82310112000400d8059001e471c0ca802c801f006c0d983050faa08c40b196fd056203cc3bc91cb031e024407b834b0ce6069a000c00901121f5411880db01e2456c1d28000801704ec00487d50462003c0088017001600542bd805b2b22249c44e80890fc21eec49288c30a6624a449180bb1256258c009831103563cfc0cb8c6a802b005c005857b00b60044ac8892b12c6249c00780090faa08c4044876f0ef2004c09f812b002a083a005c57b00b60044ac88927113a1f5404487c101a62a543f087790ede08c4ac8892b12c6005413b816b0015005e2bd805b00225644493889d001202243ea80170f82034c3f0876f06fe162407640178af6016c00895911256258c4948923124e227449288c30a6600243ea8231002604fc2bd833306aa073408e814b2525004e044816302224de43d5915a801f003c008c013027e0042009c13f0401003e044805b0af656444958963001e030449380090faa08c401480df02a2056408586c3016618c40558013027e22742bd8089063e0c7400b876f26f21f843df924511a20d0c3f14017863a0c7c44e88fd0af6022400b9379017a1f8489391db0f7e07bc2e0886f06d1005e11a803a802718c42bd805b2b22249c44e80890f822a543f0876f0ef21eac0d180e922a207bc08383692d22452a007c03f0017029400e4009801e04fc009800f0faa005c01980090042046400582310112051c96685870069004e3ea800f001200848f6800f0faa005c0198009004206dc09e8b450a56057404d8b5a801f1f5400480210036016c0db800f002608041579565124a230c00c81c112a2070a00cc7d5001607f2009c05b0af65644009892b03c2083c4b18019057a0a9409882768033564449288c312a20b0a007c7d50012008400d805b036e15ec0079591124a230c00981e12dae0b0a009c57b00b6564449380892b45003e3ea80090042006c09d820080131f5400580190012003c03387d500320024007801b0016004c09d81e0801f006c3e0800f0ef2057a007c4ed0f821f540d9807f02bd002600787d500560154004400f8faa0064005800f00ee) (ReplayFast.packedGroup 3 0x5bf40b48195001e00340108013002d00060b482310036001c0008023003a000c0c781ed004e051400281610015006e0038003031e008c01380010c06031c04a803f2391001e000801d03e2000c0c78023004e000400e81ed202a46c401c91811cd2399c12991c7006600ac0f190c913c2220c444927724c6234c01691330fa20c5c18a891710ca257c003806900360344b7a906a800f094c781812f0c624a84020906b030a001a00ec003004e008c017818f0462445a000c169003a0002013c057004e008200ec003254e00940b1809f0052063c88992690039002e207800a80030004024400982920022021c4090011))) (q (ReplayFast.packedGroup 2 0x160008169001a4b0c4de8195000900260008169001a4b0c4de8004800f000401e8169001a4b0c4de802f004a008c2c7800716a2028400787c7166e002401d809912be266402089090c6200dc01880e5030d001e001964b02d2065400840058002000c018858f0d9203bc03881028007014c000c01f0002) (q (ReplayFast.packedGroup 1 0x22001c00100060094961800d02d24bcc5a0800715ee00140078b37001626f40cc810301221c22005c00d02d2008c0188b4d006a0fbc00a879902e9) (ReplayFast.packedGroup 0 0x320004006816925e64b0c5a08005001e2cdc00180690086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38087 : (runProg 6 (evenMask 217) (s38087,get4 s38087 0) p38087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h84 h90 h94 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3220,(R Z7460 u94 94),(R u1 Z3 1)⟩,⟨Z1153,Z4414,Z1153,Z1153⟩,⟨Z1838,Z5454,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6124,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3467,Z7573,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4676,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2015,Z5547,Z2015,Z2015⟩,⟨Z2744,Z6780,Z2744,Z2744⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z3677,Z7660,(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R (R Z1436 u12 12) u26 26),Z5258,(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨(R u43 Z2212 43),Z5710,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2844,Z6872,Z2844,Z2844⟩⟩,⟨⟨Z990,Z3866,(R Z7786 u94 94),Z990⟩,⟨Z1606,(R Z5358 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2358 109),(R Z5795 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z2971 u26 26),(R (R Z7206 u74 74) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3274,Z7485,(R u65 Z27 65)⟩,⟨Z1176,(R Z4544 u124 124),Z1176,Z1176⟩,⟨Z1873,(R Z5472 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R Z6368 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3521,(R Z7597 u94 94),Z320⟩,⟨(R u90 Z1290 90),(R Z4720 u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2052,Z5572,Z2052,Z2052⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨(R u109 Z663 109),Z3739,Z7683,(R u109 Z663 109)⟩,⟨Z1503,Z5279,Z1503,Z1503⟩,⟨(R u107 Z2238 107),Z5745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2860,Z7076,Z2860,Z2860⟩⟩,⟨⟨Z1006,Z4194,Z7808,Z1006⟩,⟨(R u16 Z1633 16),(R Z5382 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u16 Z2455 16),Z5823,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u107 Z3045 107),(R Z7291 u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3312 u124 124) u127 127),Z7509,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1192,(R Z4580 u124 124),Z1192,Z1192⟩,⟨Z1890,Z5489,Z1890,Z1890⟩,⟨Z2649,Z6538,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z360 8),Z3581,Z7617,(R u8 Z360 8)⟩,⟨Z1374,(R (R Z5205 u84 84) u124 124),Z1374,Z1374⟩,⟨(R u8 Z2068 8),Z5665,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2786,Z6823,Z2786,Z2786⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3797,(R Z7739 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1534,Z5298,Z1534,Z1534⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5762,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2878,(R Z7109 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z1089,Z4238,Z7836,Z1089⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5403 u84 84),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2505 49),(R Z5847 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3115 45),Z7417,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3386,Z7541,(R u65 Z127 65)⟩,⟨Z1210,Z4630,Z1210,Z1210⟩,⟨(R Z1966 u6 6),(R Z5508 u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2686 49),(R Z6600 u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3632,Z7639,(R (R Z483 u12 12) u26 26)⟩,⟨Z1401,Z5223,Z1401,Z1401⟩,⟨(R Z2101 u72 72),Z5691,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2816,(R Z6852 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z932 u84 84),Z3828,(R Z7769 u94 94),(R Z932 u84 84)⟩,⟨Z1583,(R Z5317 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2322 109),(R Z5778 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u49 Z2902 49),(R Z7141 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1122,(R Z4300 u84 84),Z1122,Z1122⟩,⟨Z1774,Z5422,Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R Z5869 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3179,(R Z7435 u94 94),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3236,Z7467,(R u1 Z9 1)⟩,⟨Z1159,Z4476,Z1159,Z1159⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z6300,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3493,Z7577,(R u65 Z237 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4692 u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2021,Z5552,Z2021,Z2021⟩,⟨Z2750,Z6785,Z2750,Z2750⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3684,Z7667,(R (R u76 Z616 76) u80 80)⟩,⟨(R u76 Z1445 76),Z5266,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2223 43),(R Z5714 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2848,Z6878,Z2848,Z2848⟩⟩,⟨⟨Z994,Z3875,(R Z7790 u94 94),Z994⟩,⟨Z1615,(R Z5367 u84 84),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5807,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u90 Z2990 90),(R Z7232 u74 74),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3278,Z7491,(R u65 Z32 65)⟩,⟨Z1180,Z4557,Z1180,Z1180⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z342,Z3540,(R Z7601 u94 94),Z342⟩,⟨(R u90 Z1337 90),(R Z4732 u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2056 8),(R Z5580 u127 127),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2774,Z6806,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z732 16),Z3760,(R Z7700 u94 94),(R u16 Z732 16)⟩,⟨Z1507,(R Z5284 u127 127),Z1507,Z1507⟩,⟨Z2242,(R Z5750 u124 124),Z2242,Z2242⟩,⟨Z2866,Z7082,Z2866,Z2866⟩⟩,⟨⟨Z1014,Z4208,Z7814,Z1014⟩,⟨Z1640,(R (R Z5387 u84 84) u124 124),Z1640,Z1640⟩,⟨Z2482,Z5830,Z2482,Z2482⟩,⟨Z3065,Z7401,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3316 u124 124),(R Z7522 u94 94),(R u1 Z89 1)⟩,⟨Z1196,(R Z4586 u127 127),Z1196,Z1196⟩,⟨(R u109 Z1918 109),Z5495,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2653,(R Z6576 u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3591,Z7622,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨Z2078,(R Z5669 u124 124),Z2078,Z2078⟩,⟨Z2792,(R Z6830 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3811,Z7747,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5302 u127 127),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2307 45),Z5766,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2882,Z7113,Z2882,Z2882⟩⟩,⟨⟨Z1094,Z4246,Z7841,Z1094⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5408 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5854 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3137 109),Z7421,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z141,Z3399,Z7553,Z141⟩,⟨(R u8 Z1215 8),(R Z4640 u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1976 70),Z5530,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2700 49),Z6671,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3639,Z7647,(R u43 Z531 43)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5698,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2823,Z6857,Z2823,Z2823⟩⟩,⟨⟨Z958,Z3835,(R Z7773 u94 94),Z958⟩,⟨Z1587,(R Z5323 u84 84),Z1587,Z1587⟩,⟨(R u109 Z2326 109),(R Z5782 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u113 Z2934 113),Z7148,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1128,Z4330,Z1128,Z1128⟩,⟨Z1781,Z5426,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z5972,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3184,Z7448,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,Z7474,(R u65 Z19 65)⟩,⟨Z1163,(R Z4512 u127 127),Z1163,Z1163⟩,⟨Z1859,Z5464,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6316 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3500,Z7589,(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1276 u26 26),Z4701,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2043,Z5559,Z2043,Z2043⟩,⟨Z2757,Z6789,Z2757,Z2757⟩⟩,⟨⟨(R u45 Z634 45),Z3713,Z7673,(R u45 Z634 45)⟩,⟨Z1468,Z5270,Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R Z5722 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2852,(R Z7040 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z998,Z3880,(R Z7795 u94 94),Z998⟩,⟨(R Z1624 u127 127),(R Z5374 u84 84),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5811 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z2999,(R (R Z7259 u74 74) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3282,Z7499,(R u1 Z38 1)⟩,⟨Z1184,Z4564,Z1184,Z1184⟩,⟨Z1882,(R Z5480 u127 127),Z1882,Z1882⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨Z346,Z3553,Z7606,Z346⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5197 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2060,(R Z5584 u124 124),Z2060,Z2060⟩,⟨Z2778,Z6812,Z2778,Z2778⟩⟩,⟨⟨(R Z773 u80 80),Z3764,Z7711,(R Z773 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5289 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),Z5754,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2870,Z7091,Z2870,Z2870⟩⟩,⟨⟨Z1065,Z4215,Z7822,Z1065⟩,⟨Z1656,(R Z5392 u84 84),Z1656,Z1656⟩,⟨(R Z2486 u80 80),(R Z5835 u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3074,Z7406,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,(R Z7531 u94 94),(R u1 Z102 1)⟩,⟨Z1200,Z4604,Z1200,Z1200⟩,⟨(R u109 Z1931 109),(R Z5500 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),(R Z6586 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3601,Z7626,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1391,Z5214,Z1391,Z1391⟩,⟨Z2086,Z5676,Z2086,Z2086⟩,⟨Z2797,Z6842,Z2797,Z2797⟩⟩,⟨⟨Z883,Z3817,Z7758,Z883⟩,⟨Z1575,(R Z5306 u127 127),Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z5770,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2886,Z7131,Z2886,Z2886⟩⟩,⟨⟨Z1099,(R Z4270 u84 84),Z7845,Z1099⟩,⟨Z1749,(R (R Z5412 u84 84) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z5860 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3151 109),Z7426,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3417,Z7561,(R u76 Z176 76)⟩,⟨Z1219,Z4652,Z1219,Z1219⟩,⟨(R u70 Z1985 70),Z5537,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2714 113),Z6700,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3652,(R Z7652 u94 94),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨Z2174,(R Z5702 u124 124),Z2174,Z2174⟩,⟨Z2836,Z6863,Z2836,Z2836⟩⟩,⟨⟨Z979,Z3848,(R Z7777 u94 94),Z979⟩,⟨Z1591,(R Z5328 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z5786 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2947,Z7157,Z2947,Z2947⟩⟩,⟨⟨(R u70 Z1137 70),Z4384,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1807,(R Z5430 u127 127),Z1807,Z1807⟩,⟨(R u49 Z2529 49),(R Z5996 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3195,Z7452,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3270,Z7481,(R u65 Z23 65)⟩,⟨Z1167,Z4526,Z1167,Z1167⟩,⟨Z1866,Z5468,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6346,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3506,Z7593,Z300⟩,⟨(R u90 Z1283 90),(R Z4708 u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨Z2763,Z6794,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3722,Z7678,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(R Z5274 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z5735 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2856,Z7069,Z2856,Z2856⟩⟩,⟨⟨Z1002,Z3884,Z7803,Z1002⟩,⟨(R u16 Z1628 16),(R Z5378 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5818,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7271 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3305,Z7505,(R u1 Z45 1)⟩,⟨Z1188,Z4572,Z1188,Z1188⟩,⟨Z1886,(R Z5485 u124 124),Z1886,Z1886⟩,⟨Z2645,Z6482,Z2645,Z2645⟩⟩,⟨⟨(R Z350 u72 72),Z3572,Z7611,(R Z350 u72 72)⟩,⟨Z1360,(R Z5201 u84 84),Z1360,Z1360⟩,⟨(R u8 Z2064 8),Z5658,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2782,Z6817,Z2782,Z2782⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3773,(R Z7735 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1518,Z5294,Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z5758 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2874,Z7103,Z2874,Z2874⟩⟩,⟨⟨Z1071,Z4228,Z7831,Z1071⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5396 u84 84) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2495 49),Z5843,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3078,Z7411,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z7535 u94 94),(R u65 Z117 65)⟩,⟨Z1206,(R Z4620 u127 127),Z1206,Z1206⟩,⟨Z1955,Z5504,Z1955,Z1955⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6596 u94 94),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3613,Z7630,(R u1 Z414 1)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨(R Z2097 u72 72),Z5683,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2810,(R Z6848 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z906,Z3822,Z7764,Z906⟩,⟨Z1579,(R Z5310 u124 124),Z1579,Z1579⟩,⟨(R u109 Z2316 109),Z5774,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2890,(R Z7137 u94 94),Z2890,Z2890⟩⟩,⟨⟨Z1106,(R Z4282 u84 84),Z7850,Z1106⟩,⟨Z1768,(R (R (R Z5416 u84 84) u124 124) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z5865 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3169,Z7430,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3462,(R Z7569 u94 94),(R u1 Z206 1)⟩,⟨Z1229,(R Z4664 u124 124),Z1229,Z1229⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R (R Z6755 u74 74) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3658,(R Z7656 u94 94),(R u107 Z557 107)⟩,⟨Z1422,Z5254,Z1422,Z1422⟩,⟨Z2195,(R (R Z5706 u124 124) u127 127),Z2195,Z2195⟩,⟨Z2840,Z6868,Z2840,Z2840⟩⟩,⟨⟨(R Z984 u84 84),Z3860,(R Z7782 u94 94),(R Z984 u84 84)⟩,⟨Z1600,(R Z5335 u84 84),Z1600,Z1600⟩,⟨(R u45 Z2335 45),Z5791,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2958,Z7162,Z2958,Z2958⟩⟩,⟨⟨Z1149,Z4402,Z1149,Z1149⟩,⟨(R u107 Z1827 107),Z5446,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6008,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u94 94),(R Z7456 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3232,Z7462,(R u1 Z4 1)⟩,⟨Z1154,Z4416,Z1154,Z1154⟩,⟨Z1840,Z5455,Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6134 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3488,Z7574,(R u65 Z231 65)⟩,⟨(R Z1249 u84 84),Z4680,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2017,(R Z5548 u124 124),Z2017,Z2017⟩,⟨Z2745,Z6781,Z2745,Z2745⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z3680,Z7663,(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5263,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2213 43),Z5711,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2845,Z6873,Z2845,Z2845⟩⟩,⟨⟨Z991,Z3868,(R Z7787 u94 94),Z991⟩,⟨Z1609,(R (R Z5360 u84 84) u124 124),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5798,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z2972 u26 26),(R Z7226 u74 74),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3275,Z7487,(R u65 Z28 65)⟩,⟨Z1177,(R Z4552 u127 127),Z1177,Z1177⟩,⟨Z1874,Z5473,Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z6404,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z326,Z3522,(R Z7598 u94 94),Z326⟩,⟨Z1293,(R Z4722 u124 124),Z1293,Z1293⟩,⟨(R u8 Z2053 8),Z5577,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2771,Z6801,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z664 109),Z3756,Z7684,(R u109 Z664 109)⟩,⟨Z1504,Z5280,Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R Z5746 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2861,Z7078,Z2861,Z2861⟩⟩,⟨⟨Z1007,Z4196,Z7810,Z1007⟩,⟨Z1636,(R Z5383 u84 84),Z1636,Z1636⟩,⟨Z2456,(R Z5827 u127 127),Z2456,Z2456⟩,⟨(R (R Z3047 u124 124) u127 127),Z7398,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3313 u124 124) u127 127),Z7511,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1193,Z4582,Z1193,Z1193⟩,⟨(R u45 Z1892 45),(R Z5491 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z6540,Z2650,Z2650⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3582,Z7618,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1377,(R Z5206 u84 84),Z1377,Z1377⟩,⟨(R u8 Z2069 8),Z5666,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2787,Z6824,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3799,(R Z7740 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5299,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z5763,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2879,Z7110,Z2879,Z2879⟩⟩,⟨⟨Z1090,Z4240,Z7837,Z1090⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5404 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z5850 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3117 45),Z7418,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3388,Z7542,(R u65 Z128 65)⟩,⟨(R u8 Z1211 8),Z4632,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1967 u6 6),Z5521,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2687 49),Z6630,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3633,(R Z7643 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5693,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2817,(R Z6853 u94 94),Z2817,Z2817⟩⟩,⟨⟨Z936,Z3829,(R Z7770 u94 94),Z936⟩,⟨Z1584,(R Z5319 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z5779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2916,(R Z7142 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u70 Z1124 70),(R (R Z4302 u84 84) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1775,Z5423,Z1775,Z1775⟩,⟨Z2522,(R (R Z5870 u124 124) u127 127),Z2522,Z2522⟩,⟨Z3180,(R Z7444 u94 94),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3237,Z7468,(R u1 Z12 1)⟩,⟨Z1160,Z4496,Z1160,Z1160⟩,⟨Z1853,(R Z5461 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6302,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3495,Z7584,(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4694,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2026,Z5554,Z2026,Z2026⟩,⟨Z2754,Z6786,Z2754,Z2754⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z3707,Z7668,(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5267 u127 127),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2224 43),Z5715,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2849,Z6879,Z2849,Z2849⟩⟩,⟨⟨Z995,Z3876,(R Z7791 u94 94),Z995⟩,⟨(R Z1620 u127 127),(R Z5368 u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 Z2363 109),(R Z5808 u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u90 Z2991 90),(R Z7237 u74 74),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3279,(R Z7492 u94 94),(R u65 Z34 65)⟩,⟨Z1181,Z4558,Z1181,Z1181⟩,⟨Z1879,Z5477,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z6458 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3545,(R Z7602 u94 94),Z343⟩,⟨(R u90 Z1342 90),(R Z5193 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2057,(R Z5581 u124 124),Z2057,Z2057⟩,⟨Z2775,Z6808,Z2775,Z2775⟩⟩,⟨⟨Z750,Z3761,(R Z7701 u94 94),Z750⟩,⟨Z1509,Z5286,Z1509,Z1509⟩,⟨(R u43 Z2243 43),(R (R Z5751 u124 124) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2867,Z7083,Z2867,Z2867⟩⟩,⟨⟨Z1044,Z4212,Z7817,Z1044⟩,⟨(R u16 Z1641 16),(R Z5388 u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2483 u80 80),(R Z5831 u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3067,(R Z7402 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,Z7526,(R u1 Z91 1)⟩,⟨Z1197,(R Z4587 u127 127),Z1197,Z1197⟩,⟨(R u109 Z1924 109),(R Z5496 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2654,(R Z6580 u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3593,Z7623,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1387,Z5211,Z1387,Z1387⟩,⟨Z2080,Z5670,Z2080,Z2080⟩,⟨Z2794,Z6833,Z2794,Z2794⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3813,Z7753,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨(R u45 Z2308 45),(R Z5767 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2883,Z7114,Z2883,Z2883⟩⟩,⟨⟨Z1095,Z4248,Z7842,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5409 u84 84) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z5855,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3139 109),Z7422,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3412,Z7556,(R u8 Z154 8)⟩,⟨Z1216,Z4644,Z1216,Z1216⟩,⟨(R u70 Z1979 70),(R Z5531 u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2708 113),Z6686,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3641,Z7648,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1409,(R Z5232 u124 124),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5699 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2832,Z6858,Z2832,Z2832⟩⟩,⟨⟨Z959,Z3842,(R Z7774 u94 94),Z959⟩,⟨Z1588,(R (R Z5324 u84 84) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R Z5783 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u113 Z2937 113),Z7149,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u70 Z1131 70),Z4332,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1782,Z5427,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z5976,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3185,Z7449,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,Z7475,(R u65 Z20 65)⟩,⟨Z1164,Z4514,Z1164,Z1164⟩,⟨Z1862,Z5465,Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z6328,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3501,Z7590,(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1278 u26 26),Z4702,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2044,Z5561,Z2044,Z2044⟩,⟨Z2759,Z6790,Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3716,Z7674,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z5727,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2853,(R Z7041 u74 74),Z2853,Z2853⟩⟩,⟨⟨Z999,Z3881,(R Z7796 u94 94),Z999⟩,⟨Z1625,(R Z5375 u84 84),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5812,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u43 Z3002 43),(R (R Z7260 u74 74) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3283,Z7500,(R u1 Z39 1)⟩,⟨Z1185,Z4566,Z1185,Z1185⟩,⟨Z1883,Z5481,Z1883,Z1883⟩,⟨Z2633,Z6477,Z2633,Z2633⟩⟩,⟨⟨(R Z347 u72 72),Z3555,Z7607,(R Z347 u72 72)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5198 u84 84),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2061,(R (R Z5585 u124 124) u127 127),Z2061,Z2061⟩,⟨Z2779,Z6813,Z2779,Z2779⟩⟩,⟨⟨(R Z774 u80 80),Z3765,Z7722,(R Z774 u80 80)⟩,⟨(R Z1515 u94 94),Z5290,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2248 43),Z5755,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2871,(R Z7098 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z1067,Z4216,Z7825,Z1067⟩,⟨Z1658,(R Z5393 u84 84),Z1658,Z1658⟩,⟨(R u49 Z2490 49),(R (R Z5836 u124 124) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3075,Z7407,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3322,(R Z7532 u94 94),(R u1 Z104 1)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨Z1939,Z5501,Z1939,Z1939⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6588 u94 94),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z3602,Z7627,Z406⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨Z2087,(R Z5679 u127 127),Z2087,Z2087⟩,⟨Z2807,Z6843,Z2807,Z2807⟩⟩,⟨⟨Z895,Z3818,Z7759,Z895⟩,⟨Z1576,(R Z5307 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z5771 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2887,Z7133,Z2887,Z2887⟩⟩,⟨⟨Z1100,(R Z4274 u84 84),Z7846,Z1100⟩,⟨Z1754,(R Z5413 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R (R Z5861 u124 124) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3153 u127 127),Z7427,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3418,Z7562,(R u76 Z182 76)⟩,⟨(R u8 Z1220 8),Z4654,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u70 Z1987 70),(R Z5539 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2718 113),Z6712,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3653,(R Z7653 u94 94),(R u107 Z551 107)⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨Z2175,Z5703,Z2175,Z2175⟩,⟨(R Z2837 u127 127),Z6864,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z980,Z3854,(R Z7778 u94 94),Z980⟩,⟨Z1592,(R Z5329 u84 84),Z1592,Z1592⟩,⟨(R u45 Z2331 45),(R (R Z5787 u124 124) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2949,Z7158,Z2949,Z2949⟩⟩,⟨⟨(R u70 Z1140 70),Z4388,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1815 107),Z5443,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6005,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3196,(R Z7453 u94 94),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3271,Z7482,(R u65 Z24 65)⟩,⟨Z1168,Z4534,Z1168,Z1168⟩,⟨Z1867,Z5469,Z1867,Z1867⟩,⟨(R u49 Z2590 49),Z6348,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3512,Z7594,(R u8 Z308 8)⟩,⟨(R u90 Z1284 90),(R Z4710 u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2049,(R Z5569 u124 124),Z2049,Z2049⟩,⟨Z2764,Z6795,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z657 109),Z3733,Z7679,(R u109 Z657 109)⟩,⟨Z1489,Z5275,Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z5738,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2857,Z7072,Z2857,Z2857⟩⟩,⟨⟨Z1003,Z3885,Z7804,Z1003⟩,⟨Z1629,(R (R Z5379 u84 84) u124 124),Z1629,Z1629⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5819,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u43 Z3015 43),(R Z7277 u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3306,Z7506,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1189,Z4574,Z1189,Z1189⟩,⟨Z1887,Z5486,Z1887,Z1887⟩,⟨Z2646,Z6490,Z2646,Z2646⟩⟩,⟨⟨(R Z351 u72 72),Z3574,Z7612,(R Z351 u72 72)⟩,⟨Z1362,(R Z5202 u84 84),Z1362,Z1362⟩,⟨(R u8 Z2065 8),Z5659,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2783,Z6819,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3793,(R Z7736 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1521,(R Z5295 u124 124),Z1521,Z1521⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5759,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2875,Z7105,Z2875,Z2875⟩⟩,⟨⟨Z1072,Z4232,Z7832,Z1072⟩,⟨(R Z1673 u94 94),(R Z5398 u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2496 49),(R Z5844 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,Z7413,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R Z7536 u94 94),(R u65 Z118 65)⟩,⟨(R u8 Z1207 8),Z4624,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1960,(R Z5505 u127 127),Z1960,Z1960⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6597 u94 94),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3614,Z7632,(R u65 Z449 65)⟩,⟨Z1397,(R Z5219 u124 124),Z1397,Z1397⟩,⟨(R Z2098 u72 72),(R Z5686 u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2811,(R Z6849 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R Z907 u26 26),Z3823,Z7765,(R Z907 u26 26)⟩,⟨Z1580,(R (R Z5311 u124 124) u127 127),Z1580,Z1580⟩,⟨(R u109 Z2317 109),Z5775,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2891,(R Z7138 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z1108,(R Z4290 u84 84),Z7851,Z1108⟩,⟨Z1769,(R (R Z5417 u84 84) u127 127),Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z5866 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3171,Z7431,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3463,Z7570,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1231,Z4668,Z1231,Z1231⟩,⟨Z1996,Z5544,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R Z6758 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3671,(R Z7657 u94 94),(R u107 Z558 107)⟩,⟨Z1431,(R Z5255 u124 124),Z1431,Z1431⟩,⟨(R Z2203 u74 74),(R Z5707 u127 127),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2841,Z6869,Z2841,Z2841⟩⟩,⟨⟨(R Z985 u84 84),Z3861,(R Z7783 u94 94),(R Z985 u84 84)⟩,⟨Z1601,(R (R Z5337 u84 84) u124 124),Z1601,Z1601⟩,⟨(R u45 Z2337 45),Z5792,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2960,Z7169,Z2960,Z2960⟩⟩,⟨⟨Z1150,Z4404,Z1150,Z1150⟩,⟨(R u107 Z1828 107),Z5449,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6026,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3208 u94 94),(R Z7457 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3234,Z7463,(R u1 Z5 1)⟩,⟨Z1155,(R Z4420 u127 127),Z1155,Z1155⟩,⟨Z1849,Z5456,Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6136 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,Z7575,(R u65 Z232 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4684 u124 124),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2018,Z5549,Z2018,Z2018⟩,⟨Z2748,Z6783,Z2748,Z2748⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z3682,Z7665,(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u90 Z1440 90),Z5264,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2214 43),Z5712,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2846,Z6874,Z2846,Z2846⟩⟩,⟨⟨Z992,Z3873,(R Z7788 u94 94),Z992⟩,⟨Z1610,(R (R Z5362 u84 84) u127 127),Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z5800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u90 Z2979 90),(R (R Z7229 u74 74) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3276,Z7488,(R u65 Z29 65)⟩,⟨Z1178,Z4554,Z1178,Z1178⟩,⟨Z1875,Z5474,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z6416 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3524,(R Z7599 u94 94),Z340⟩,⟨Z1306,(R Z4724 u124 124),Z1306,Z1306⟩,⟨Z2054,(R Z5578 u124 124),Z2054,Z2054⟩,⟨Z2772,Z6802,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),Z3758,Z7686,(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94)⟩,⟨Z1505,Z5281,Z1505,Z1505⟩,⟨(R u107 Z2240 107),(R Z5747 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2864,Z7079,Z2864,Z2864⟩⟩,⟨⟨Z1008,Z4200,Z7812,Z1008⟩,⟨(R u16 Z1637 16),(R Z5384 u84 84),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2475,Z5828,Z2475,Z2475⟩,⟨Z3054,Z7399,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3314 u127 127),(R Z7513 u94 94),(R u65 Z71 65)⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨(R u45 Z1898 45),Z5492,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,(R Z6570 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3585,Z7619,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1378,(R (R Z5207 u84 84) u127 127),Z1378,Z1378⟩,⟨Z2076,Z5667,Z2076,Z2076⟩,⟨Z2789,Z6825,Z2789,Z2789⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3800,Z7742,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1541 u26 26),(R Z5300 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2300 45),Z5764,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2880,Z7111,Z2880,Z2880⟩⟩,⟨⟨Z1091,(R Z4242 u124 124),Z7838,Z1091⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5405 u84 84) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5852 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3119 45),Z7419,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,Z7544,(R u65 Z130 65)⟩,⟨(R u8 Z1213 8),Z4634,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1969 u6 6),Z5522,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2688 49),Z6654,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3635,Z7644,(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1404,Z5225,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,(R Z6854 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z941,Z3830,(R Z7771 u94 94),Z941⟩,⟨Z1585,(R Z5320 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2324 109),(R Z5780 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u113 Z2921 113),(R Z7143 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1125,(R (R Z4304 u84 84) u124 124),Z1125,Z1125⟩,⟨Z1779,Z5424,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z5871 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3181,Z7445,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,Z7469,(R u1 Z16 1)⟩,⟨Z1161,Z4498,Z1161,Z1161⟩,⟨Z1856,Z5462,Z1856,Z1856⟩,⟨Z2574,Z6304,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3496,Z7587,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1254,Z4696,Z1254,Z1254⟩,⟨Z2028,(R Z5556 u124 124),Z2028,Z2028⟩,⟨Z2755,Z6787,Z2755,Z2755⟩⟩,⟨⟨Z618,Z3708,Z7669,Z618⟩,⟨Z1466,Z5268,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z5716 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2850,Z6880,Z2850,Z2850⟩⟩,⟨⟨Z996,Z3878,(R Z7792 u94 94),Z996⟩,⟨(R Z1621 u127 127),(R (R Z5372 u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5809,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u90 Z2992 90),(R (R Z7248 u74 74) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨Z35,Z3280,Z7496,Z35⟩,⟨Z1182,Z4560,Z1182,Z1182⟩,⟨Z1880,(R Z5478 u124 124),Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z6460 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3546,(R Z7603 u94 94),Z344⟩,⟨(R u90 Z1348 90),(R Z5194 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2058 8),Z5582,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2776,(R Z6809 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z764,Z3762,(R Z7704 u94 94),Z764⟩,⟨Z1510,Z5287,Z1510,Z1510⟩,⟨(R u43 Z2244 43),(R Z5752 u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2868,(R Z7086 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z1063,Z4213,Z7818,Z1063⟩,⟨(R u16 Z1642 16),(R (R Z5389 u84 84) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2484 u80 80),(R Z5832 u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3070,Z7403,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,Z7527,(R u1 Z100 1)⟩,⟨Z1198,(R Z4588 u127 127),Z1198,Z1198⟩,⟨(R u109 Z1925 109),(R Z5498 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R Z6582 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z372 8),Z3596,Z7624,(R u8 Z372 8)⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨Z2081,(R Z5671 u127 127),Z2081,Z2081⟩,⟨Z2795,Z6834,Z2795,Z2795⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3814,Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R Z5304 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z5768,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2884,Z7116,Z2884,Z2884⟩⟩,⟨⟨Z1096,(R Z4250 u127 127),Z7843,Z1096⟩,⟨Z1731,(R Z5410 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z5856 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3141 109),Z7424,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3413,Z7557,(R u8 Z160 8)⟩,⟨(R u8 Z1217 8),(R Z4646 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u70 Z1982 70),Z5532,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2712 113),Z6688,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3644,Z7650,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1410,Z5233,Z1410,Z1410⟩,⟨Z2155,Z5700,Z2155,Z2155⟩,⟨(R Z2834 u127 127),Z6859,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z960,Z3843,(R Z7775 u94 94),Z960⟩,⟨Z1589,(R Z5325 u84 84),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z5784,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2942,Z7150,Z2942,Z2942⟩⟩,⟨⟨(R u70 Z1133 70),Z4350,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1784,(R Z5428 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5984,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3186,Z7450,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,Z7478,(R u65 Z21 65)⟩,⟨Z1165,Z4516,Z1165,Z1165⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6334,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3503,Z7591,(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1279 u26 26),Z4703,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2046,(R Z5563 u124 124),Z2046,Z2046⟩,⟨Z2760,Z6792,Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3718,Z7675,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1474,Z5272,Z1474,Z1474⟩,⟨(R u107 Z2229 107),(R Z5729 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2854,(R (R Z7044 u74 74) u94 94),Z2854,Z2854⟩⟩,⟨⟨Z1000,Z3882,Z7798,Z1000⟩,⟨Z1626,(R Z5376 u84 84),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5814 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u43 Z3005 43),(R (R Z7261 u74 74) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3284,Z7502,(R u1 Z43 1)⟩,⟨Z1186,Z4568,Z1186,Z1186⟩,⟨Z1884,Z5483,Z1884,Z1884⟩,⟨Z2637,Z6478,Z2637,Z2637⟩⟩,⟨⟨(R Z348 u72 72),Z3557,Z7608,(R Z348 u72 72)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5199 u84 84),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u8 Z2062 8),(R Z5586 u127 127),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2780,Z6814,Z2780,Z2780⟩⟩,⟨⟨(R Z775 u80 80),Z3767,(R Z7733 u94 94),(R Z775 u80 80)⟩,⟨(R Z1516 u94 94),(R Z5291 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2250 43),Z5756,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2872,Z7100,Z2872,Z2872⟩⟩,⟨⟨Z1068,Z4220,Z7826,Z1068⟩,⟨Z1660,(R (R Z5394 u84 84) u124 124),Z1660,Z1660⟩,⟨(R u49 Z2491 49),(R Z5837 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3076,Z7408,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,(R Z7533 u94 94),(R u65 Z115 65)⟩,⟨Z1203,(R Z4612 u124 124),Z1203,Z1203⟩,⟨Z1943,(R Z5502 u127 127),Z1943,Z1943⟩,⟨(R Z2677 u84 84),(R Z6590 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3609,Z7628,(R u1 Z408 1)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2089,Z5680,Z2089,Z2089⟩,⟨Z2808,Z6844,Z2808,Z2808⟩⟩,⟨⟨(R Z904 u26 26),Z3820,Z7762,(R Z904 u26 26)⟩,⟨Z1577,Z5308,Z1577,Z1577⟩,⟨(R u109 Z2314 109),Z5772,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2888,Z7135,Z2888,Z2888⟩⟩,⟨⟨Z1102,(R Z4276 u84 84),Z7847,Z1102⟩,⟨Z1755,(R (R Z5414 u84 84) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z5863 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3420,Z7563,(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1221 8),Z4656,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1988 70),Z5540,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2719 113),(R Z6739 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3654,(R Z7654 u94 94),(R u107 Z554 107)⟩,⟨Z1418,Z5250,Z1418,Z1418⟩,⟨Z2176,(R Z5704 u127 127),Z2176,Z2176⟩,⟨(R Z2838 u127 127),Z6865,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z981,Z3858,(R Z7779 u94 94),Z981⟩,⟨Z1593,(R Z5330 u84 84),Z1593,Z1593⟩,⟨(R u45 Z2332 45),(R Z5788 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2952,Z7159,Z2952,Z2952⟩⟩,⟨⟨(R Z1143 u94 94),Z4392,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1818 107),Z5444,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6006,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3198,(R Z7454 u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3272,Z7483,(R u65 Z25 65)⟩,⟨Z1173,Z4536,Z1173,Z1173⟩,⟨Z1869,(R Z5470 u124 124),Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z6356,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3517,Z7595,(R u8 Z309 8)⟩,⟨(R u90 Z1286 90),(R Z4712 u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2050,Z5570,Z2050,Z2050⟩,⟨Z2768,(R Z6797 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u109 Z659 109),Z3735,Z7681,(R u109 Z659 109)⟩,⟨Z1490,(R Z5276 u127 127),Z1490,Z1490⟩,⟨(R u107 Z2235 107),Z5743,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2858,(R Z7073 u94 94),Z2858,Z2858⟩⟩,⟨⟨Z1004,Z3886,Z7805,Z1004⟩,⟨Z1630,(R Z5380 u84 84),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5821,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7279 u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3310,Z7507,(R u65 Z64 65)⟩,⟨Z1190,Z4576,Z1190,Z1190⟩,⟨Z1888,(R Z5487 u127 127),Z1888,Z1888⟩,⟨Z2647,Z6492,Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3575,Z7613,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1365,(R Z5203 u84 84),Z1365,Z1365⟩,⟨Z2066,Z5661,Z2066,Z2066⟩,⟨Z2784,(R Z6820 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z787 16),Z3794,(R Z7737 u94 94),(R u16 Z787 16)⟩,⟨Z1523,Z5296,Z1523,Z1523⟩,⟨(R u107 Z2273 107),(R Z5760 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2876,Z7106,Z2876,Z2876⟩⟩,⟨⟨Z1082,Z4234,Z7833,Z1082⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5399 u84 84),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2499 49),Z5845,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3108 45),(R Z7414 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R Z7537 u94 94),(R u65 Z125 65)⟩,⟨Z1208,Z4626,Z1208,Z1208⟩,⟨Z1964,(R Z5506 u124 124),Z1964,Z1964⟩,⟨Z2681,(R Z6598 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z455 u74 74),Z3619,(R Z7634 u94 94),(R Z455 u74 74)⟩,⟨Z1398,Z5220,Z1398,Z1398⟩,⟨(R Z2099 u72 72),Z5688,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2812,(R Z6850 u94 94),Z2812,Z2812⟩⟩,⟨⟨(R Z908 u26 26),Z3825,Z7767,(R Z908 u26 26)⟩,⟨Z1581,(R Z5312 u127 127),Z1581,Z1581⟩,⟨(R u109 Z2320 109),(R Z5776 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2892,(R Z7139 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z1110,(R Z4294 u84 84),Z7852,Z1110⟩,⟨Z1770,Z5419,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R (R Z5867 u124 124) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3173,Z7432,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3464,Z7571,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1236,(R Z4672 u127 127),Z1236,Z1236⟩,⟨Z2006,Z5545,Z2006,Z2006⟩,⟨Z2731,(R Z6763 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z599 76),Z3672,(R Z7658 u94 94),(R u76 Z599 76)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5256,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R Z2204 u74 74),Z5708,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2842,Z6870,Z2842,Z2842⟩⟩,⟨⟨(R Z986 u84 84),Z3862,(R Z7784 u94 94),(R Z986 u84 84)⟩,⟨Z1603,(R Z5338 u84 84),Z1603,Z1603⟩,⟨(R u109 Z2356 109),(R Z5793 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z2968 u26 26),Z7172,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1151,Z4408,Z1151,Z1151⟩,⟨(R u107 Z1830 107),(R Z5451 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6028,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3209 u94 94),(R Z7458 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3235,Z7464,(R u1 Z8 1)⟩,⟨Z1158,Z4474,Z1158,Z1158⟩,⟨Z1850,Z5457,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6296,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,Z7576,(R u65 Z233 65)⟩,⟨(R Z1251 u72 72),Z4688,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2020,(R Z5550 u127 127),Z2020,Z2020⟩,⟨Z2749,(R Z6784 u94 94),Z2749,Z2749⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z3683,Z7666,(R u76 (R Z615 u74 74) 76)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5265 u124 124),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2222 43),Z5713,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2847,Z6877,Z2847,Z2847⟩⟩,⟨⟨Z993,Z3874,(R Z7789 u94 94),Z993⟩,⟨Z1612,(R Z5363 u84 84),Z1612,Z1612⟩,⟨(R u109 Z2361 109),Z5802,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u90 Z2982 90),(R Z7230 u74 74),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3277,Z7489,(R u65 Z30 65)⟩,⟨Z1179,Z4556,Z1179,Z1179⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6454,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3525,(R Z7600 u94 94),Z341⟩,⟨(R u90 Z1335 90),(R (R Z4728 u124 124) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2055,Z5579,Z2055,Z2055⟩,⟨Z2773,Z6805,Z2773,Z2773⟩⟩,⟨⟨Z724,Z3759,Z7687,Z724⟩,⟨Z1506,(R Z5282 u124 124),Z1506,Z1506⟩,⟨(R u107 Z2241 107),(R Z5749 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2865,Z7081,Z2865,Z2865⟩⟩,⟨⟨Z1009,Z4206,Z7813,Z1009⟩,⟨(R u16 Z1639 16),(R Z5385 u84 84),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2478,(R Z5829 u124 124),Z2478,Z2478⟩,⟨Z3063,Z7400,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3315 u124 124) u127 127),Z7517,Z88⟩,⟨Z1195,(R Z4585 u127 127),Z1195,Z1195⟩,⟨(R u45 Z1899 45),Z5494,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2652,(R Z6574 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z363 8),Z3586,Z7620,(R u8 Z363 8)⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨Z2077,Z5668,Z2077,Z2077⟩,⟨Z2791,Z6828,Z2791,Z2791⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3810,Z7744,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5301,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),(R Z5765 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2881,Z7112,Z2881,Z2881⟩⟩,⟨⟨Z1093,(R Z4244 u124 124),Z7839,Z1093⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5407 u84 84) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z5853,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 Z3121 45),Z7420,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z139,Z3395,Z7552,Z139⟩,⟨Z1214,Z4636,Z1214,Z1214⟩,⟨(R u70 Z1973 70),Z5527,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2694 49),Z6669,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,Z3637,Z7645,Z512⟩,⟨Z1407,Z5227,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5697 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2820,(R Z6855 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z957,Z3831,(R Z7772 u94 94),Z957⟩,⟨Z1586,(R Z5322 u84 84),Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z5781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u113 Z2928 113),(R Z7144 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z4310 u84 84) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1780,Z5425,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R (R Z5872 u124 124) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3182,Z7447,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3265,Z7473,(R u1 Z18 1)⟩,⟨Z1162,Z4500,Z1162,Z1162⟩,⟨Z1858,(R Z5463 u127 127),Z1858,Z1858⟩,⟨Z2575,(R Z6314 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3498,(R Z7588 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1275 u26 26),(R Z4700 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨Z2756,Z6788,Z2756,Z2756⟩⟩,⟨⟨(R u45 Z631 45),Z3712,Z7672,(R u45 Z631 45)⟩,⟨Z1467,Z5269,Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z5720,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2851,Z6883,Z2851,Z2851⟩⟩,⟨⟨Z997,Z3879,(R Z7793 u94 94),Z997⟩,⟨(R Z1622 u127 127),(R Z5373 u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5810 u127 127),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z2993 u124 124),(R (R Z7257 u74 74) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3281,Z7497,(R u1 Z37 1)⟩,⟨Z1183,Z4562,Z1183,Z1183⟩,⟨Z1881,Z5479,Z1881,Z1881⟩,⟨Z2626,Z6470,Z2626,Z2626⟩⟩,⟨⟨Z345,Z3551,(R Z7604 u94 94),Z345⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5196 u84 84),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u8 Z2059 8),(R Z5583 u127 127),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2777,Z6811,Z2777,Z2777⟩⟩,⟨⟨(R Z772 u80 80),Z3763,Z7708,(R Z772 u80 80)⟩,⟨(R Z1513 u94 94),Z5288,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2245 43),Z5753,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2869,Z7089,Z2869,Z2869⟩⟩,⟨⟨Z1064,Z4214,Z7819,Z1064⟩,⟨Z1647,(R Z5390 u84 84),Z1647,Z1647⟩,⟨(R Z2485 u80 80),Z5833,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3073,Z7405,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,Z7530,(R u1 Z101 1)⟩,⟨Z1199,Z4600,Z1199,Z1199⟩,⟨(R u109 Z1930 109),Z5499,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R Z6584 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3598,Z7625,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨Z2796,(R Z6839 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3816,Z7755,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5305,Z1574,Z1574⟩,⟨(R u45 Z2311 45),Z5769,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2885,(R Z7128 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z1097,(R Z4252 u127 127),Z7844,Z1097⟩,⟨Z1742,(R (R Z5411 u84 84) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z5857 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3150 109),(R Z7425 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3415,Z7560,(R Z165 u12 12)⟩,⟨(R u8 Z1218 8),(R Z4648 u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u70 Z1984 70),Z5536,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3649,Z7651,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1411,(R Z5234 u127 127),Z1411,Z1411⟩,⟨Z2170,(R Z5701 u127 127),Z2170,Z2170⟩,⟨(R Z2835 u127 127),Z6862,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z962,Z3847,(R Z7776 u94 94),Z962⟩,⟨Z1590,(R (R Z5326 u84 84) u127 127),Z1590,Z1590⟩,⟨Z2329,(R Z5785 u127 127),Z2329,Z2329⟩,⟨Z2946,Z7152,Z2946,Z2946⟩⟩,⟨⟨Z1134,Z4352,Z1134,Z1134⟩,⟨(R u43 Z1789 43),Z5429,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z5994 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3189,Z7451,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3269,Z7479,(R u65 Z22 65)⟩,⟨Z1166,Z4520,Z1166,Z1166⟩,⟨Z1864,Z5467,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6336,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3505,Z7592,(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1281 90),Z4704,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2047,Z5564,Z2047,Z2047⟩,⟨Z2762,Z6793,Z2762,Z2762⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3719,Z7677,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1475,Z5273,Z1475,Z1475⟩,⟨(R u107 Z2230 107),(R Z5731 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2855,Z7068,Z2855,Z2855⟩⟩,⟨⟨Z1001,Z3883,Z7802,Z1001⟩,⟨Z1627,(R Z5377 u84 84),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5816 u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u43 Z3007 43),(R (R Z7264 u74 74) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3304,(R Z7503 u94 94),(R u1 Z44 1)⟩,⟨Z1187,Z4570,Z1187,Z1187⟩,⟨Z1885,Z5484,Z1885,Z1885⟩,⟨Z2639,Z6480,Z2639,Z2639⟩⟩,⟨⟨(R Z349 u72 72),Z3559,Z7610,(R Z349 u72 72)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5200 u84 84),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2063,Z5653,Z2063,Z2063⟩,⟨Z2781,Z6816,Z2781,Z2781⟩⟩,⟨⟨Z776,Z3769,(R Z7734 u94 94),Z776⟩,⟨(R Z1517 u94 94),Z5293,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2269 107),Z5757,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2873,Z7101,Z2873,Z2873⟩⟩,⟨⟨Z1070,Z4224,Z7829,Z1070⟩,⟨Z1669,(R Z5395 u84 84),Z1669,Z1669⟩,⟨(R u49 Z2492 49),Z5838,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3077,Z7410,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,(R Z7534 u94 94),(R u65 Z116 65)⟩,⟨(R u8 Z1204 8),Z4616,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1949,(R Z5503 u124 124),Z1949,Z1949⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6592 u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3610,Z7629,(R u1 Z411 1)⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2092,Z5682,Z2092,Z2092⟩,⟨Z2809,Z6847,Z2809,Z2809⟩⟩,⟨⟨(R Z905 u26 26),Z3821,Z7763,(R Z905 u26 26)⟩,⟨Z1578,(R Z5309 u127 127),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z5773 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2889,Z7136,Z2889,Z2889⟩⟩,⟨⟨Z1104,(R Z4278 u84 84),Z7848,Z1104⟩,⟨Z1756,(R (R Z5415 u84 84) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3163,Z7429,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z194,Z3460,Z7568,Z194⟩,⟨Z1223,Z4660,Z1223,Z1223⟩,⟨(R u70 Z1989 70),(R Z5541 u127 127),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3656,(R Z7655 u94 94),(R u107 Z556 107)⟩,⟨Z1420,Z5253,Z1420,Z1420⟩,⟨Z2178,(R Z5705 u124 124),Z2178,Z2178⟩,⟨(R Z2839 u127 127),Z6867,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z983 u84 84),Z3859,(R Z7781 u94 94),(R Z983 u84 84)⟩,⟨Z1599,(R Z5332 u84 84),Z1599,Z1599⟩,⟨(R u45 Z2334 45),Z5789,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2957,Z7160,Z2957,Z2957⟩⟩,⟨⟨Z1148,Z4400,Z1148,Z1148⟩,⟨(R u107 Z1819 107),Z5445,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6007,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3206 u94 94),(R Z7455 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3273,Z7484,(R u65 Z26 65)⟩,⟨Z1175,Z4538,Z1175,Z1175⟩,⟨Z1870,Z5471,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z6366 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3519,Z7596,(R u8 Z310 8)⟩,⟨(R u90 Z1287 90),Z4716,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2051,(R Z5571 u127 127),Z2051,Z2051⟩,⟨Z2769,Z6798,Z2769,Z2769⟩⟩,⟨⟨(R u109 Z660 109),Z3737,Z7682,(R u109 Z660 109)⟩,⟨Z1492,Z5277,Z1492,Z1492⟩,⟨(R u107 Z2237 107),(R Z5744 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2859,Z7074,Z2859,Z2859⟩⟩,⟨⟨Z1005,(R Z4192 u84 84),Z7807,Z1005⟩,⟨(R u16 Z1631 16),(R (R Z5381 u84 84) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2435,(R Z5822 u127 127),Z2435,Z2435⟩,⟨(R u107 Z3041 107),(R Z7289 u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3311 u124 124) u127 127),Z7508,(R u65 Z65 65)⟩,⟨Z1191,(R Z4578 u124 124),Z1191,Z1191⟩,⟨Z1889,Z5488,Z1889,Z1889⟩,⟨Z2648,(R Z6534 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z359 8),Z3578,Z7614,(R u8 Z359 8)⟩,⟨Z1371,(R Z5204 u84 84),Z1371,Z1371⟩,⟨(R u8 Z2067 8),(R Z5662 u127 127),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2785,Z6822,Z2785,Z2785⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3795,(R Z7738 u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1528,(R Z5297 u127 127),Z1528,Z1528⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5761,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2877,Z7108,Z2877,Z2877⟩⟩,⟨⟨Z1083,Z4236,Z7834,Z1083⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z5400 u84 84) u124 124),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2500 49),(R Z5846 u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 Z3111 45),Z7415,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R Z7538 u94 94),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),Z4628,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1965 u6 6),(R (R Z5507 u124 124) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2682 49),(R Z6599 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3620,Z7635,(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1399,(R Z5221 u127 127),Z1399,Z1399⟩,⟨(R Z2100 u72 72),Z5689,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2813,(R Z6851 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u90 Z927 90),Z3826,Z7768,(R u90 Z927 90)⟩,⟨Z1582,(R Z5315 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2321 109),Z5777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2893,(R Z7140 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z1113,(R Z4296 u84 84),Z1113,Z1113⟩,⟨Z1772,Z5420,Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z5868 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3176,Z7433,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3465,Z7572,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1242,Z4674,Z1242,Z1242⟩,⟨Z2012,Z5546,Z2012,Z2012⟩,⟨Z2734,Z6779,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z611 76),Z3675,(R Z7659 u94 94),(R u76 Z611 76)⟩,⟨(R Z1435 u26 26),(R Z5257 u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2206 u74 74),Z5709,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2843,Z6871,Z2843,Z2843⟩⟩,⟨⟨Z988,Z3863,(R Z7785 u94 94),Z988⟩,⟨Z1604,(R (R Z5339 u84 84) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z5794,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z2970 u26 26),(R Z7201 u74 74),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1152,(R Z4412 u124 124),Z1152,Z1152⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6122,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3210 u94 94),(R Z7459 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38087 ok38087)
