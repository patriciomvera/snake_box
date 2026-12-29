import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32428 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33878593) (lf 8175030041076784) (lf 3589)) (node (lf 22051) (lf 17065558470700) (lf 22051) (lf 22051)) (node (lf 7664855593) (lf 12390725860380) (lf 7664855593) (lf 7664855593)) (node (lf 111317) (lf 7473267276291124) (lf 111317) (lf 111317))) (node (node (lf 22722974343) (lf 197939) (lf 22722974343) (lf 22722974343)) (node (lf 31319216805) (lf 17488075881592) (lf 31319216805) (lf 31319216805)) (node (lf 8471211551) (lf 17482429013020) (lf 8471211551) (lf 8471211551)) (node (lf 27576869) (lf 14522663851022) (lf 27576869) (lf 27576869))) (node (node (lf 27824823943) (lf 204131) (lf 27824823943) (lf 27824823943)) (node (lf 14911036943) (lf 7048850952969232) (lf 14911036943) (lf 14911036943)) (node (lf 15694935983236) (lf 8953894180286494) (lf 15694935983236) (lf 15694935983236)) (node (lf 31871060140) (lf 8389841758244872) (lf 31871060140) (lf 31871060140))) (node (node (lf 77335) (lf 26212317208) (lf 77335) (lf 77335)) (node (lf 7932765715) (lf 6133646028722200) (lf 7932765715) (lf 7932765715)) (node (lf 16383207118022) (lf 7472304129867820) (lf 16383207118022) (lf 16383207118022)) (node (lf 65400551) (lf 8315214016566292) (lf 65400551) (lf 65400551)))) (node (node (node (lf 99979) (lf 205711) (lf 16241715605554) (lf 99979)) (node (lf 30783394469) (lf 14594748753972) (lf 30783394469) (lf 30783394469)) (node (lf 16257413673) (lf 11980286482460) (lf 16257413673) (lf 16257413673)) (node (lf 42523) (lf 8950598866604086) (lf 42523) (lf 42523))) (node (node (lf 7048439728771716) (lf 212283) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5372023466279846922) (lf 10877012555792) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34276212407) (lf 7048715393062942) (lf 34276212407) (lf 34276212407)) (node (lf 118375) (lf 16795916888106) (lf 118375) (lf 118375))) (node (node (lf 12853769) (lf 199029) (lf 12853769) (lf 12853769)) (node (lf 23802498703) (lf 7471613176998928) (lf 23802498703) (lf 23802498703)) (node (lf 9816541705) (lf 6767791512250408) (lf 9816541705) (lf 9816541705)) (node (lf 17486885526702) (lf 11288799365132) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 6564361) (lf 23128201244) (lf 6564361) (lf 6564361)) (node (lf 8527424342803602) (lf 8737564460603416) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 54894225) (lf 7471479764576302) (lf 54894225) (lf 54894225)) (node (lf 6777925770114281528) (lf 9023436949084180) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 43324037) (lf 211225) (lf 8177094309748804) (lf 43324037)) (node (lf 24607806119) (lf 14182433463354) (lf 24607806119) (lf 24607806119)) (node (lf 50165427) (lf 17065815596060) (lf 50165427) (lf 50165427)) (node (lf 48671) (lf 8951011720338490) (lf 48671) (lf 48671))) (node (node (lf 72205) (lf 214345) (lf 72205) (lf 72205)) (node (lf 14641550861) (lf 6344063994313744) (lf 14641550861) (lf 14641550861)) (node (lf 8950050334534814) (lf 7049265148880926) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 31773225) (lf 8313150821636104) (lf 31773225) (lf 31773225))) (node (node (lf 7330463521249416) (lf 211867) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8386960926004390) (lf 8950593766330384) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31329718981) (lf 7473265665678376) (lf 31329718981) (lf 31329718981)) (node (lf 12956659814015024) (lf 8315625259687948) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 41760395) (lf 28496930844) (lf 41760395) (lf 41760395)) (node (lf 64318131) (lf 7471476811786264) (lf 64318131) (lf 64318131)) (node (lf 32939281045) (lf 7472304398303278) (lf 32939281045) (lf 32939281045)) (node (lf 130811) (lf 8385997225615396) (lf 130811) (lf 130811)))) (node (node (node (lf 52236935) (lf 207141) (lf 52236935) (lf 52236935)) (node (lf 7661178377) (lf 17068653080640) (lf 7661178377) (lf 7661178377)) (node (lf 98997) (lf 13768878748700) (lf 98997) (lf 98997)) (node (lf 118501) (lf 8951013599386696) (lf 118501) (lf 118501))) (node (node (lf 10615529999) (lf 217429) (lf 10615529999) (lf 10615529999)) (node (lf 62218925) (lf 7470651104317456) (lf 62218925) (lf 62218925)) (node (lf 34410429616) (lf 8738527338591262) (lf 34410429616) (lf 34410429616)) (node (lf 28087851) (lf 8385581150655496) (lf 28087851) (lf 28087851))) (node (node (lf 4974933052512019460) (lf 12391421077520) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 17064465) (lf 14176633763864) (lf 17064465) (lf 17064465)) (node (lf 28609037) (lf 6767792049121324) (lf 28609037) (lf 28609037)) (node (lf 13096641922902068) (lf 8601223407130636) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 25543128206) (lf 13423427475496) (lf 25543128206) (lf 25543128206)) (node (lf 5588619561984091158) (lf 7261195211407384) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111315) (lf 8738255413472308) (lf 111315) (lf 111315)) (node (lf 17347436095) (lf 8389845784776742) (lf 17347436095) (lf 17347436095))))) (node (node (node (node (lf 9735) (lf 67501817) (lf 16791205081136) (lf 9735)) (node (lf 87715) (lf 12805219316782) (lf 87715) (lf 87715)) (node (lf 8739122713) (lf 13765120637980) (lf 8739122713) (lf 8739122713)) (node (lf 111305) (lf 8953897133076532) (lf 111305) (lf 111305))) (node (node (lf 22720877189) (lf 212277) (lf 22720877189) (lf 22720877189)) (node (lf 15966585310372) (lf 5921439209238544) (lf 15966585310372) (lf 15966585310372)) (node (lf 17062196767) (lf 6063278089326622) (lf 17062196767) (lf 17062196767)) (node (lf 30722597) (lf 14522669618212) (lf 30722597) (lf 30722597))) (node (node (lf 7259957204161670) (lf 199017) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468059663) (lf 6415944567515152) (lf 8468059663) (lf 8468059663)) (node (lf 20746823) (lf 6556135522326568) (lf 20746823) (lf 20746823)) (node (lf 29150799) (lf 8313288797461516) (lf 29150799) (lf 29150799))) (node (node (lf 40185491) (lf 13424765463576) (lf 40185491) (lf 40185491)) (node (lf 5516420680164066322) (lf 7048439709847576) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383071587470) (lf 7472853885685804) (lf 16383071587470) (lf 16383071587470)) (node (lf 66973367) (lf 12251945788436) (lf 66973367) (lf 66973367)))) (node (node (node (lf 68101) (lf 218023) (lf 13494536666168) (lf 68101)) (node (lf 8034429471640226) (lf 17480966798388) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5624718865320142888) (lf 13217241782300) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 6237280849675981850) (lf 8951423500331062) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 11279883) (lf 211265) (lf 11279883) (lf 11279883)) (node (lf 23533541003) (lf 12388846811152) (lf 23533541003) (lf 23533541003)) (node (lf 25684700847) (lf 8948671500015646) (lf 25684700847) (lf 25684700847)) (node (lf 6453313995429153830) (lf 31165818424) (lf 6453313995429153830) (lf 6453313995429153830))) (node (node (lf 4902734445166467080) (lf 203659) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 32124526223) (lf 7049675586696208) (lf 32124526223) (lf 32124526223)) (node (lf 14112033289) (lf 8738253802859560) (lf 14112033289) (lf 14112033289)) (node (lf 33873513) (lf 9018488072980492) (lf 33873513) (lf 33873513))) (node (node (lf 5047131659050690568) (lf 26219669532) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15718443571) (lf 6556270813797400) (lf 15718443571) (lf 15718443571)) (node (lf 58963) (lf 6767929756511278) (lf 58963) (lf 58963)) (node (lf 33484559065) (lf 11429459545124) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 51714693) (lf 212253) (lf 8389851421921360) (lf 51714693)) (node (lf 6415535501558918) (lf 17480968371258) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 49112731) (lf 13218315528220) (lf 49112731) (lf 49112731)) (node (lf 131288) (lf 7261750335934528) (lf 131288) (lf 131288))) (node (node (lf 11811341) (lf 212301) (lf 11811341) (lf 11811341)) (node (lf 14641547789) (lf 7047751441333264) (lf 14641547789) (lf 14641547789)) (node (lf 8740696625) (lf 8949221255833630) (lf 8740696625) (lf 8740696625)) (node (lf 33481412265) (lf 8313700577454088) (lf 33481412265) (lf 33481412265))) (node (node (lf 13380115) (lf 219519) (lf 13380115) (lf 13380115)) (node (lf 90673) (lf 8740312165951504) (lf 90673) (lf 90673)) (node (lf 7614145052117128) (lf 8953895522463784) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 30729779) (lf 12250872046604) (lf 30729779) (lf 30729779))) (node (node (lf 12803069781130) (lf 34134096924) (lf 12803069781130) (lf 12803069781130)) (node (lf 47532693) (lf 7049401782529048) (lf 47532693) (lf 47532693)) (node (lf 8599858840176788) (lf 7472854154121262) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66975419) (lf 16377276035108) (lf 66975419) (lf 66975419)))) (node (node (node (lf 52252295) (lf 202023) (lf 52252295) (lf 52252295)) (node (lf 7661177353) (lf 17480969944128) (lf 7661177353) (lf 7661177353)) (node (lf 97855) (lf 17479744648220) (lf 97855) (lf 97855)) (node (lf 120551) (lf 8740320487450702) (lf 120551) (lf 120551))) (node (node (lf 4865508142411944966) (lf 214359) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 62216845) (lf 6345026066995216) (lf 62216845) (lf 62216845)) (node (lf 101059) (lf 7472302250819614) (lf 101059) (lf 101059)) (node (lf 62248619) (lf 13074970472456) (lf 62248619) (lf 62248619))) (node (node (lf 28628560531) (lf 13425300239376) (lf 28628560531) (lf 28628560531)) (node (lf 23802499729) (lf 6062590089247768) (lf 23802499729) (lf 23802499729)) (node (lf 11688645606020108) (lf 6767929488075820) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 65399509) (lf 8314800894396430) (lf 65399509) (lf 65399509))) (node (node (lf 8141329) (lf 13426111840296) (lf 8141329) (lf 8141329)) (node (lf 25683650199) (lf 7261744967225368) (lf 25683650199) (lf 25683650199)) (node (lf 108231) (lf 7471892886746164) (lf 108231) (lf 108231)) (node (lf 6886012573489609790) (lf 8174891796815914) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 71301) (lf 131777) (lf 8387373225773104) (lf 71301)) (node (lf 5262036981152760836) (lf 13770113454126) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16255315481) (lf 17475986537500) (lf 16255315481) (lf 16255315481)) (node (lf 56988313) (lf 8949636793922614) (lf 56988313) (lf 56988313))) (node (node (lf 22722978441) (lf 213303) (lf 22722978441) (lf 22722978441)) (node (lf 15966585309320) (lf 6414020422152208) (lf 15966585309320) (lf 15966585309320)) (node (lf 17062190623) (lf 7259546749259806) (lf 17062190623) (lf 17062190623)) (node (lf 61196997) (lf 28364533802) (lf 61196997) (lf 61196997))) (node (node (lf 2285640201) (lf 209257) (lf 2285640201) (lf 2285640201)) (node (lf 14914706983) (lf 7260369503938576) (lf 14914706983) (lf 14914706983)) (node (lf 20745735) (lf 7470929203451944) (lf 20745735) (lf 20745735)) (node (lf 17074804303) (lf 8172963624921100) (lf 17074804303) (lf 17074804303))) (node (node (lf 41758355) (lf 13770107686936) (lf 41758355) (lf 41758355)) (node (lf 25146254995) (lf 6133920906631192) (lf 25146254995) (lf 25146254995)) (node (lf 21274185) (lf 8951009841290284) (lf 21274185) (lf 21274185)) (node (lf 17345866345) (lf 15962810118164) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 18092549) (lf 200969) (lf 16383181627448) (lf 18092549)) (node (lf 85543) (lf 14592999467062) (lf 85543) (lf 85543)) (node (lf 8471209515) (lf 17065547159580) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 7472306008916026) (lf 104091) (lf 104091))) (node (node (lf 44898955) (lf 219457) (lf 44898955) (lf 44898955)) (node (lf 8245948021818506) (lf 13763241588752) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34275686063) (lf 7048852832017438) (lf 34275686063) (lf 34275686063)) (node (lf 61197991) (lf 16386402865235) (lf 61197991) (lf 61197991))) (node (node (lf 23794622089) (lf 215971) (lf 23794622089) (lf 23794622089)) (node (lf 25681548943) (lf 8949631693648912) (lf 25681548943) (lf 25681548943)) (node (lf 5912387943877872648) (lf 7050091124785192) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33872489) (lf 11701116228620) (lf 33872489) (lf 33872489))) (node (node (lf 14863981684872) (lf 26221245468) (lf 14863981684872) (lf 14863981684872)) (node (lf 15718443557) (lf 7471064494922776) (lf 15718443557) (lf 15718443557)) (node (lf 124627) (lf 8738254608165934) (lf 124627) (lf 124627)) (node (lf 17144231350488) (lf 6204153822991396) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 6907426824589445) (lf 210207) (lf 8601373194116200) (lf 6907426824589445)) (node (lf 8104935922943110) (lf 13770118172736) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684698795) (lf 17478939338780) (lf 25684698795) (lf 25684698795)) (node (lf 54885) (lf 7473268886903872) (lf 54885) (lf 54885))) (node (node (lf 11839114384516) (lf 210255) (lf 11839114384516) (lf 11839114384516)) (node (lf 45438629) (lf 8947707548285968) (lf 45438629) (lf 45438629)) (node (lf 17068593) (lf 7260508821941278) (lf 17068593) (lf 17068593)) (node (lf 16042568028328) (lf 5992768952880136) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 47003283) (lf 10877013867536) (lf 47003283) (lf 47003283)) (node (lf 17064495) (lf 11565283686424) (lf 17064495) (lf 17064495)) (node (lf 104011) (lf 6767379732257836) (lf 104011) (lf 104011)) (node (lf 8813030826419378) (lf 8316587332369420) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 81439) (lf 13426109218846) (lf 81439) (lf 81439)) (node (lf 16791892478100) (lf 8949357889481752) (lf 16791892478100) (lf 16791892478100)) (node (lf 61017) (lf 8739903875619886) (lf 61017) (lf 61017)) (node (lf 128757) (lf 8389845516341284) (lf 128757) (lf 128757)))) (node (node (node (lf 9808654857) (lf 203051) (lf 9808654857) (lf 9808654857)) (node (lf 14107828777) (lf 17481633430600) (lf 14107828777) (lf 14107828777)) (node (lf 17062723131) (lf 17068231524380) (lf 17062723131) (lf 17062723131)) (node (lf 124651) (lf 14522662278152) (lf 124651) (lf 124651))) (node (node (lf 23526186631) (lf 212315) (lf 23526186631) (lf 23526186631)) (node (lf 8468586027) (lf 7048713514014736) (lf 8468586027) (lf 8468586027)) (node (lf 22319685) (lf 7472852006637598) (lf 22319685) (lf 22319685)) (node (lf 61707947) (lf 7331424369671176) (lf 61707947) (lf 61707947))) (node (node (lf 28635902613) (lf 13770105589776) (lf 28635902613) (lf 28635902613)) (node (lf 6767586187497616) (lf 6555171302161432) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 6020121941324106766) (lf 8949360573836332) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64334517) (lf 8389842563551246) (lf 64334517) (lf 64334517))) (node (node (lf 17055249) (lf 14594745608232) (lf 17055249) (lf 17055249)) (node (lf 33201942183) (lf 7473263518194712) (lf 33201942183) (lf 33201942183)) (node (lf 16934037458070) (lf 7261198969503796) (lf 16934037458070) (lf 16934037458070)) (node (lf 17626477227246) (lf 15965762908202) (lf 17626477227246) (lf 17626477227246))))) (node (node (node (node (lf 71303) (lf 199939) (lf 9023165829271600) (lf 71303)) (node (lf 5263726381305709572) (lf 13218315528227) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 7664325145) (lf 13766462820380) (lf 7664325145) (lf 7664325145)) (node (lf 47691) (lf 8738942876680246) (lf 47691) (lf 47691))) (node (node (lf 5921439234722948) (lf 198969) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14376787499) (lf 7258445358575632) (lf 14376787499) (lf 14376787499)) (node (lf 25954186911) (lf 6133921711937566) (lf 25954186911) (lf 25954186911)) (node (lf 62245541) (lf 15965762922026) (lf 62245541) (lf 62245541))) (node (node (lf 12853775) (lf 215409) (lf 12853775) (lf 12853775)) (node (lf 25682075307) (lf 6556819495873552) (lf 25682075307) (lf 25682075307)) (node (lf 54365831) (lf 6767379195386920) (lf 54365831) (lf 54365831)) (node (lf 17486886587598) (lf 9017388561344524) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 78361) (lf 17480959458328) (lf 78361) (lf 78361)) (node (lf 6556824359486610) (lf 6767239608948760) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 41489) (lf 6415948594047022) (lf 41489) (lf 41489)) (node (lf 6777925770117435480) (lf 17612083851284) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 18098693) (lf 216337) (lf 17624163474488) (lf 18098693)) (node (lf 5299825684777029154) (lf 13426116558906) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 11056284949046314) (lf 13217510218780) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 24422941) (lf 8739493169369146) (lf 24422941) (lf 24422941))) (node (node (lf 53288587) (lf 200005) (lf 53288587) (lf 53288587)) (node (lf 6588487181) (lf 17474107488272) (lf 6588487181) (lf 6588487181)) (node (lf 34275683999) (lf 8948808938970142) (lf 34275683999) (lf 34275683999)) (node (lf 119401) (lf 5216926054750216) (lf 119401) (lf 119401))) (node (node (lf 28089588361) (lf 199555) (lf 28089588361) (lf 28089588361)) (node (lf 32128196263) (lf 8738937776406544) (lf 32128196263) (lf 32128196263)) (node (lf 27030030985) (lf 8950047231737896) (lf 27030030985) (lf 27030030985)) (node (lf 33870417) (lf 9018900389843980) (lf 33870417) (lf 33870417))) (node (node (lf 8141339) (lf 26862454300) (lf 8141339) (lf 8141339)) (node (lf 10844765592773652) (lf 6556683130660888) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 6128983214411523140) (lf 7471892081439790) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33355379) (lf 12116654317604) (lf 33355379) (lf 33355379)))) (node (node (node (lf 10231303) (lf 198949) (lf 9023998516062316) (lf 10231303)) (node (lf 5513169417) (lf 14182435036224) (lf 5513169417) (lf 5513169417)) (node (lf 99003) (lf 14180660309020) (lf 99003) (lf 99003)) (node (lf 58983) (lf 8951424842508352) (lf 58983) (lf 58983))) (node (node (lf 23122482308) (lf 218447) (lf 23122482308) (lf 23122482308)) (node (lf 46488229) (lf 6415119933788176) (lf 46488229) (lf 46488229)) (node (lf 50691761) (lf 6768202486936606) (lf 50691761) (lf 50691761)) (node (lf 120427) (lf 8385306272746504) (lf 120427) (lf 120427))) (node (node (lf 11416121877) (lf 11566787350544) (lf 11416121877) (lf 11416121877)) (node (lf 17064493) (lf 12527360030744) (lf 17064493) (lf 17064493)) (node (lf 19696141) (lf 8737704583912492) (lf 19696141) (lf 19696141)) (node (lf 16271067701) (lf 8317824282959884) (lf 16271067701) (lf 16271067701))) (node (node (lf 25677346447) (lf 14594742986782) (lf 25677346447) (lf 25677346447)) (node (lf 8470687271) (lf 7471889128649752) (lf 8470687271) (lf 8470687271)) (node (lf 60999) (lf 8953896327770158) (lf 60999) (lf 60999)) (node (lf 131821) (lf 8174891259944998) (lf 131821) (lf 131821)))) (node (node (node (lf 4758337233298133510) (lf 212269) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 23800925833) (lf 17482438736974) (lf 23800925833) (lf 23800925833)) (node (lf 8740691487) (lf 17069305270300) (lf 8740691487) (lf 8740691487)) (node (lf 8530729332999330) (lf 14522663326732) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529856651) (lf 220075) (lf 23529856651) (lf 23529856651)) (node (lf 6589009423) (lf 6345163505949712) (lf 6589009423) (lf 6589009423)) (node (lf 30791799493) (lf 8739901728136222) (lf 30791799493) (lf 30791799493)) (node (lf 55909) (lf 8317823746088968) (lf 55909) (lf 55909))) (node (node (lf 14592728181394) (lf 17064345530384) (lf 14592728181394) (lf 14592728181394)) (node (lf 13217941246096) (lf 7469964983286808) (lf 13217941246096) (lf 13217941246096)) (node (lf 28105873039) (lf 8738529217639468) (lf 28105873039) (lf 28105873039)) (node (lf 31780407) (lf 8596276678510612) (lf 31780407) (lf 31780407))) (node (node (lf 17052177) (lf 13217241782307) (lf 17052177) (lf 17052177)) (node (lf 16929599868054) (lf 8951419473799192) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374361) (lf 7261748725321780) (lf 23374361) (lf 23374361)) (node (lf 131713) (lf 9020278805920810) (lf 131713) (lf 131713)))))) (node (node (node (node (node (lf 9733) (lf 67501817) (lf 13080339181616) (lf 9733)) (node (lf 26147) (lf 17068647837740) (lf 26147) (lf 26147)) (node (lf 7664855577) (lf 12528165338140) (lf 7664855577) (lf 7664855577)) (node (lf 56994505) (lf 8739904680926260) (lf 56994505) (lf 56994505))) (node (node (lf 27017941639) (lf 199987) (lf 27017941639) (lf 27017941639)) (node (lf 31317117577) (lf 17488084270200) (lf 31317117577) (lf 31317117577)) (node (lf 17062196791) (lf 17070915889180) (lf 17062196791) (lf 17062196791)) (node (lf 30726757) (lf 15962004825614) (lf 30726757) (lf 30726757))) (node (node (lf 27829018247) (lf 207203) (lf 27829018247) (lf 27829018247)) (node (lf 8468059687) (lf 7471063421180944) (lf 8468059687) (lf 8468059687)) (node (lf 8036632260609156) (lf 6133923054114856) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 122479) (lf 8390116636153864) (lf 122479) (lf 122479))) (node (node (lf 8139287) (lf 13421544225816) (lf 8139287) (lf 8139287)) (node (lf 15450533427) (lf 6344752262828056) (lf 15450533427) (lf 15450533427)) (node (lf 14321487285390) (lf 8738941534502956) (lf 14321487285390) (lf 14321487285390)) (node (lf 65400503) (lf 12114506833940) (lf 65400503) (lf 65400503)))) (node (node (node (lf 83603) (lf 206083) (lf 17616110383154) (lf 83603)) (node (lf 24338844293) (lf 17066632212532) (lf 24338844293) (lf 24338844293)) (node (lf 16257413657) (lf 12392604915740) (lf 16257413657) (lf 16257413657)) (node (lf 63051) (lf 7473267544726582) (lf 63051) (lf 63051))) (node (node (lf 71179) (lf 215355) (lf 71179) (lf 71179)) (node (lf 5372024290913567754) (lf 11564209944592) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954180767) (lf 7259821627168798) (lf 25954180767) (lf 25954180767)) (node (lf 29151847) (lf 17620550615082) (lf 29151847) (lf 29151847))) (node (node (lf 21242377) (lf 200053) (lf 21242377) (lf 21242377)) (node (lf 32124526247) (lf 8738250581634064) (lf 32124526247) (lf 32124526247)) (node (lf 14112034313) (lf 7260372725164072) (lf 14112034313) (lf 14112034313)) (node (lf 29153897) (lf 6696319497816076) (lf 29153897) (lf 29153897))) (node (node (lf 14955029) (lf 26217568284) (lf 14955029) (lf 14955029)) (node (lf 92725) (lf 8948670694709272) (lf 92725) (lf 92725)) (node (lf 54891153) (lf 8738117169211438) (lf 54891153) (lf 54891153)) (node (lf 6777925769845846072) (lf 9023574388038676) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 51712645) (lf 218393) (lf 8319481066606660) (lf 51712645)) (node (lf 23532490375) (lf 14594750326842) (lf 23532490375) (lf 23532490375)) (node (lf 50165419) (lf 17478134029340) (lf 50165419) (lf 50165419)) (node (lf 67482321) (lf 8740317803096122) (lf 67482321) (lf 67482321))) (node (node (lf 6047408653) (lf 216393) (lf 6047408653) (lf 6047408653)) (node (lf 6588484109) (lf 6414432739015696) (lf 6588484109) (lf 6588484109)) (node (lf 8950050334530718) (lf 7260371382986782) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 27562537) (lf 9016838268655624) (lf 27562537) (lf 27562537))) (node (node (lf 14317311564936) (lf 213375) (lf 14317311564936) (lf 14317311564936)) (node (lf 8385998717799566) (lf 7473262444452880) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31325522569) (lf 8739903070313512) (lf 31325522569) (lf 31325522569)) (node (lf 12956659812966448) (lf 8385994004389900) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 49102491) (lf 28505319452) (lf 49102491) (lf 49102491)) (node (lf 24340417173) (lf 8738114216421400) (lf 24340417173) (lf 24340417173)) (node (lf 16796599297220) (lf 8738941802938414) (lf 16796599297220) (lf 16796599297220)) (node (lf 128755) (lf 9019453366887460) (lf 128755) (lf 128755)))) (node (node (node (lf 43851399) (lf 208165) (lf 43851399) (lf 43851399)) (node (lf 14107824679) (lf 17480549957667) (lf 14107824679) (lf 14107824679)) (node (lf 98989) (lf 14181197181980) (lf 98989) (lf 98989)) (node (lf 120549) (lf 8740319682144328) (lf 120549) (lf 120549))) (node (node (lf 10611334667) (lf 218453) (lf 10611334667) (lf 10611334667)) (node (lf 45435533) (lf 8737288508952592) (lf 45435533) (lf 45435533)) (node (lf 35395) (lf 8949633572697118) (lf 35395) (lf 35395)) (node (lf 62773995) (lf 6697143594672136) (lf 62773995) (lf 62773995))) (node (node (lf 4974933053048890372) (lf 13424494929936) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5478632320136138768) (lf 14588952197144) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 11688645606020164) (lf 7471479496140844) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 13096848483985460) (lf 9023435875342348) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 25543126158) (lf 12392071981096) (lf 25543126158) (lf 25543126158)) (node (lf 5588619149531696150) (lf 7472301445513240) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 111303) (lf 6768205439726644) (lf 111303) (lf 111303)) (node (lf 6886012574028586078) (lf 9023576803957798) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 34315) (lf 67501761) (lf 17615841947696) (lf 34315)) (node (lf 91811) (lf 13425308103726) (lf 91811) (lf 91811)) (node (lf 16257413687) (lf 14177439071260) (lf 16257413687) (lf 16257413687)) (node (lf 127705) (lf 6768205708162102) (lf 127705) (lf 127705))) (node (node (lf 22722974341) (lf 219445) (lf 22722974341) (lf 22722974341)) (node (lf 8174891678910600) (lf 6062176698642448) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8470158879) (lf 6415121812836382) (lf 8470158879) (lf 8470158879)) (node (lf 26511909) (lf 14522670142502) (lf 26511909) (lf 26511909))) (node (node (lf 7259959083474570) (lf 201065) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14914706987) (lf 6556682056919056) (lf 14914706987) (lf 14914706987)) (node (lf 27038279) (lf 6767241756432424) (lf 27038279) (lf 27038279)) (node (lf 33349199) (lf 6202638773266444) (lf 33349199) (lf 33349199))) (node (node (lf 41759383) (lf 13425302336536) (lf 41759383) (lf 41759383)) (node (lf 5516420955041973266) (lf 7259545943953432) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 107089) (lf 8739491290320940) (lf 107089) (lf 107089)) (node (lf 64868023) (lf 8597238751192084) (lf 64868023) (lf 64868023)))) (node (node (node (lf 3412485) (lf 220075) (lf 16243326221368) (lf 3412485)) (node (lf 8033879178167428) (lf 13218609922102) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5624718383880622104) (lf 13766999693340) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 108235) (lf 8953897401511990) (lf 108235) (lf 108235))) (node (node (lf 19682827) (lf 213313) (lf 19682827) (lf 19682827)) (node (lf 6556273527833738) (lf 12526286288912) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25684700831) (lf 6415534129699870) (lf 25684700831) (lf 25684700831)) (node (lf 62771943) (lf 31730751544) (lf 62771943) (lf 62771943))) (node (node (lf 19499129481) (lf 211321) (lf 19499129481) (lf 19499129481)) (node (lf 25681548967) (lf 7260781820802064) (lf 25681548967) (lf 25681548967)) (node (lf 14114132489) (lf 6768203829113896) (lf 14114132489) (lf 14114132489)) (node (lf 29151793) (lf 6203875723856908) (lf 29151793) (lf 29151793))) (node (node (lf 20574709896) (lf 24470383644) (lf 20574709896) (lf 20574709896)) (node (lf 7126927893) (lf 6767377047903256) (lf 7126927893) (lf 7126927893)) (node (lf 42515) (lf 7049404735319086) (lf 42515) (lf 42515)) (node (lf 9024343486091480) (lf 8174203796737060) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 43330181) (lf 215325) (lf 9023170124238928) (lf 43330181)) (node (lf 8104935923207842) (lf 13769684058147) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 65894067) (lf 13768073439260) (lf 65894067) (lf 65894067)) (node (lf 131280) (lf 7472856570040384) (lf 131280) (lf 131280))) (node (node (lf 4829408839209325572) (lf 215373) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 10562739784406028) (lf 7258857675439120) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 17071673) (lf 6556821374921758) (lf 17071673) (lf 17071673)) (node (lf 33481411241) (lf 9017388024473608) (lf 33481411241) (lf 33481411241))) (node (node (lf 39660179) (lf 221567) (lf 39660179) (lf 39660179)) (node (lf 12869165) (lf 8951418400057360) (lf 12869165) (lf 12869165)) (node (lf 8177095005538440) (lf 6345167264046124) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64349875) (lf 8315762698642444) (lf 64349875) (lf 64349875))) (node (node (lf 3899402765) (lf 34124367388) (lf 3899402765) (lf 3899402765)) (node (lf 64318117) (lf 7260508016634904) (lf 64318117) (lf 64318117)) (node (lf 16796195850388) (lf 8739491558756398) (lf 16796195850388) (lf 16796195850388)) (node (lf 65922747) (lf 17614231334948) (lf 65922747) (lf 65922747)))) (node (node (node (lf 6977933276680327) (lf 204071) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14107824677) (lf 14183106911304) (lf 14107824677) (lf 14107824677)) (node (lf 8740697655) (lf 13769684058140) (lf 8740697655) (lf 8740697655)) (node (lf 124647) (lf 8951426721556558) (lf 124647) (lf 124647))) (node (node (lf 21378702987) (lf 217431) (lf 21378702987) (lf 21378702987)) (node (lf 8315629705185420) (lf 6415394811697168) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 102083) (lf 8738939655454750) (lf 102083) (lf 102083)) (node (lf 65920747) (lf 14311925772296) (lf 65920747) (lf 65920747))) (node (node (lf 28635900563) (lf 13216054804496) (lf 28635900563) (lf 28635900563)) (node (lf 25950510737) (lf 6132958833949720) (lf 25950510737) (lf 25950510737)) (node (lf 11688645606017036) (lf 7260510700989484) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 65399477) (lf 8174888038719502) (lf 65399477) (lf 65399477))) (node (node (lf 17055261) (lf 13766486691880) (lf 17055261) (lf 17055261)) (node (lf 24608853655) (lf 7472851201331224) (lf 24608853655) (lf 24608853655)) (node (lf 126675) (lf 8738530291381300) (lf 126675) (lf 126675)) (node (lf 6885977045520137278) (lf 8315629286219818) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 75397) (lf 67498689) (lf 9021516561817648) (lf 75397)) (node (lf 5263726381306497570) (lf 14594747181102) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8739121705) (lf 11842310131740) (lf 8739121705) (lf 8739121705)) (node (lf 65385113) (lf 7050093003833398) (lf 65385113) (lf 65385113))) (node (node (lf 27017945737) (lf 214327) (lf 27017945737) (lf 27017945737)) (node (lf 87595) (lf 6554757911556112) (lf 87595) (lf 87595)) (node (lf 5730834862954798110) (lf 7470652983365662) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 61196965) (lf 14525355555882) (lf 61196965) (lf 61196965))) (node (node (lf 4464141) (lf 205711) (lf 4464141) (lf 4464141)) (node (lf 14910508559) (lf 7471475738044432) (lf 14910508559) (lf 14910508559)) (node (lf 54366919) (lf 8737566608087080) (lf 54366919) (lf 54366919)) (node (lf 17074789935) (lf 8313701114325004) (lf 17074789935) (lf 17074789935))) (node (node (lf 48049811) (lf 14182424550424) (lf 48049811) (lf 48049811)) (node (lf 32664021683) (lf 6345027140737048) (lf 32664021683) (lf 32664021683)) (node (lf 21274129) (lf 8740315924047916) (lf 21274129) (lf 21274129)) (node (lf 17345866297) (lf 16237689073684) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 5511685) (lf 206089) (lf 16386402865208) (lf 5511685)) (node (lf 7394316839) (lf 17066900647990) (lf 7394316839) (lf 7394316839)) (node (lf 8471205403) (lf 17477865592860) (lf 8471205403) (lf 8471205403)) (node (lf 128667) (lf 8738943413551162) (lf 128667) (lf 128667))) (node (node (lf 53287563) (lf 220481) (lf 53287563) (lf 53287563)) (node (lf 8245948290253962) (lf 14175560022032) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34275686047) (lf 7259959066123294) (lf 34275686047) (lf 34275686047)) (node (lf 62770855) (lf 17623358165075) (lf 62770855) (lf 62770855))) (node (node (lf 28089589385) (lf 217465) (lf 28089589385) (lf 28089589385)) (node (lf 32128196267) (lf 7050087903559696) (lf 32128196267) (lf 32128196267)) (node (lf 5912387943877871624) (lf 7261197358891048) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28627537) (lf 6696731814679564) (lf 28627537) (lf 28627537))) (node (node (lf 29031214216) (lf 25812566044) (lf 29031214216) (lf 29031214216)) (node (lf 15718443541) (lf 8737701899557912) (lf 15718443541) (lf 15718443541)) (node (lf 108179) (lf 6768204634420270) (lf 108179) (lf 108179)) (node (lf 17625670865112) (lf 11704337454116) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 69127) (lf 217375) (lf 9023585662327912) (lf 69127)) (node (lf 86569) (lf 14182002491427) (lf 86569) (lf 86569)) (node (lf 8809174868251802) (lf 12806265531420) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 58981) (lf 8739906291539008) (lf 58981) (lf 58981))) (node (node (lf 19364385924) (lf 213327) (lf 19364385924) (lf 19364385924)) (node (lf 45438605) (lf 6063276210278416) (lf 45438605) (lf 45438605)) (node (lf 17331155505) (lf 7471615056047134) (lf 17331155505) (lf 17331155505)) (node (lf 8741766846058664) (lf 6203875186985992) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7400970914441363) (lf 11222518873104) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12869137) (lf 11840162641944) (lf 12869137) (lf 12869137)) (node (lf 40523) (lf 7048854711065644) (lf 40523) (lf 40523)) (node (lf 125557) (lf 9020274779388940) (lf 125557) (lf 125557))) (node (node (lf 8138255) (lf 13770109259806) (lf 8138255) (lf 8138255)) (node (lf 93751) (lf 6768201681630232) (lf 93751) (lf 93751)) (node (lf 45591) (lf 8951010109725742) (lf 45591) (lf 45591)) (node (lf 128749) (lf 9023576535522340) (lf 128749) (lf 128749)))) (node (node (node (lf 4757210232804084740) (lf 204075) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14107824649) (lf 17481641819208) (lf 14107824649) (lf 14107824649)) (node (lf 8740695599) (lf 17480549957660) (lf 8740695599) (lf 8740695599)) (node (lf 120515) (lf 14311926571016) (lf 120515) (lf 120515))) (node (node (lf 23529857679) (lf 218459) (lf 23529857679) (lf 23529857679)) (node (lf 6589011471) (lf 7259819748120592) (lf 6589011471) (lf 6589011471)) (node (lf 26513989) (lf 8739489411272734) (lf 26513989) (lf 26513989)) (node (lf 8812479994762410) (lf 7331836686534664) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28635900549) (lf 14182422453264) (lf 28635900549) (lf 28635900549)) (node (lf 13217941772456) (lf 6766277536267288) (lf 13217941772456) (lf 13217941772456)) (node (lf 6020685853485732878) (lf 6768204365984812) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8742593090398388) (lf 5992633124538388) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 7614993) (lf 17065021599784) (lf 7614993) (lf 7614993)) (node (lf 13081309170838) (lf 8739900922829848) (lf 13081309170838) (lf 13081309170838)) (node (lf 111193) (lf 7472305203609652) (lf 111193) (lf 111193)) (node (lf 17626477227198) (lf 16240641863722) (lf 17626477227198) (lf 17626477227198))))) (node (node (node (node (lf 75399) (lf 201607) (lf 8390122004863024) (lf 75399)) (node (lf 24338846373) (lf 13218341486644) (lf 24338846373) (lf 24338846373)) (node (lf 16255314473) (lf 14178781253660) (lf 16255314473) (lf 16255314473)) (node (lf 63069) (lf 8950049110786102) (lf 63069) (lf 63069))) (node (node (lf 7047339141565572) (lf 201017) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14376785419) (lf 7469551592681488) (lf 14376785419) (lf 14376785419)) (node (lf 34276212411) (lf 6345027946043422) (lf 34276212411) (lf 34276212411)) (node (lf 64342725) (lf 15971283161130) (lf 64342725) (lf 64342725))) (node (node (lf 4463113) (lf 216433) (lf 4463113) (lf 4463113)) (node (lf 23802500751) (lf 6767925729979408) (lf 23802500751) (lf 23802500751)) (node (lf 8106588688450694) (lf 7048854174194728) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17486886587566) (lf 5851894561392652) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6565385) (lf 21918923804) (lf 6565385) (lf 6565385)) (node (lf 8527424343074466) (lf 7048714587756568) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21271057) (lf 6767792317556782) (lf 21271057) (lf 21271057)) (node (lf 6777925770117435448) (lf 9020688169994260) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 18106885) (lf 198933) (lf 9023167708319806) (lf 18106885)) (node (lf 5299825134215644166) (lf 13768902611002) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 11056284949046298) (lf 13767268129820) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 47645) (lf 8950599403475002) (lf 47645) (lf 47645))) (node (node (lf 44906123) (lf 204101) (lf 44906123) (lf 44906123)) (node (lf 14642600491) (lf 5921851526102032) (lf 14642600491) (lf 14642600491)) (node (lf 34275679903) (lf 6415946446563358) (lf 34275679903) (lf 34275679903)) (node (lf 31773287) (lf 5779876012365832) (lf 31773287) (lf 31773287))) (node (node (lf 28097979021) (lf 201607) (lf 28097979021) (lf 28097979021)) (node (lf 32123997839) (lf 8950044010512400) (lf 32123997839) (lf 32123997839)) (node (lf 28104298121) (lf 7472853348814888) (lf 28104298121) (lf 28104298121)) (node (lf 33870385) (lf 12113433092108) (lf 33870385) (lf 33870385))) (node (node (lf 15481371) (lf 26894700572) (lf 15481371) (lf 15481371)) (node (lf 10844765592766484) (lf 6767789364766744) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 6128138514200037396) (lf 8738529486074926) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33355371) (lf 6697147352768548) (lf 33355371) (lf 33355371)))) (node (node (node (lf 37556871) (lf 199973) (lf 9023998784497774) (lf 37556871)) (node (lf 14103629349) (lf 14594341644352) (lf 14103629349) (lf 14103629349)) (node (lf 95925) (lf 17066889341980) (lf 95925) (lf 95925)) (node (lf 52803) (lf 8953898743689280) (lf 52803) (lf 52803))) (node (node (lf 23123270276) (lf 211285) (lf 23123270276) (lf 23123270276)) (node (lf 23801973389) (lf 6555857423192080) (lf 23801973389) (lf 23801973389)) (node (lf 67470015) (lf 7049677465744414) (lf 67470015) (lf 67470015)) (node (lf 29153899) (lf 6204150064894984) (lf 29153899) (lf 29153899))) (node (node (lf 11422413333) (lf 11841665259536) (lf 11422413333) (lf 11422413333)) (node (lf 12868113) (lf 12802238986264) (lf 12868113) (lf 12868113)) (node (lf 28615237) (lf 8948810818018348) (lf 28615237) (lf 28615237)) (node (lf 16271059509) (lf 8319473550413836) (lf 16271059509) (lf 16271059509))) (node (node (lf 25677344399) (lf 17068644167710) (lf 25677344399) (lf 25677344399)) (node (lf 8470160935) (lf 8738526533284888) (lf 8470160935) (lf 8470160935)) (node (lf 36375) (lf 6767930561817652) (lf 36375) (lf 36375)) (node (lf 125677) (lf 8315628749348902) (lf 125677) (lf 125677)))) (node (node (node (lf 4758337233298133508) (lf 219437) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31319216807) (lf 17482447125582) (lf 31319216807) (lf 31319216807)) (node (lf 17062723119) (lf 17481623703580) (lf 17062723119) (lf 17062723119)) (node (lf 117349) (lf 14523468636172) (lf 117349) (lf 117349))) (node (node (lf 27824823947) (lf 197987) (lf 27824823947) (lf 27824823947)) (node (lf 14911036967) (lf 6415532250651664) (lf 14911036967) (lf 14911036967)) (node (lf 28641168005) (lf 8951007962242078) (lf 28641168005) (lf 28641168005)) (node (lf 55853) (lf 8388192490790920) (lf 55853) (lf 55853))) (node (node (lf 7471476828873860) (lf 17068640497680) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 91699) (lf 8736602387921944) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 8949635451745324) (lf 32132931215) (lf 32132931215)) (node (lf 33353271) (lf 9018489146722324) (lf 33353271) (lf 33353271))) (node (node (lf 10137501241978896) (lf 13217267744812) (lf 10137501241978896) (lf 10137501241978896)) (node (lf 16930540702870) (lf 8953893374980120) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765065) (lf 7472854959427636) (lf 31765065) (lf 31765065)) (node (lf 33881721) (lf 8389846321647658) (lf 33881721) (lf 33881721)))))) (node (node (node (node (node (lf 34309) (lf 131839) (lf 15966568214576) (lf 34309)) (node (lf 84643) (lf 17477875334188) (lf 84643) (lf 84643)) (node (lf 16255315509) (lf 12803044293660) (lf 16255315509) (lf 16255315509)) (node (lf 65385173) (lf 8951010915032116) (lf 65385173) (lf 65385173))) (node (node (lf 27022135943) (lf 202035) (lf 27022135943) (lf 27022135943)) (node (lf 31319216777) (lf 10464695169040) (lf 31319216777) (lf 31319216777)) (node (lf 8471207455) (lf 17483234322460) (lf 8471207455) (lf 8471207455)) (node (lf 28625445) (lf 14522665423892) (lf 28625445) (lf 28625445))) (node (node (lf 27829026447) (lf 209251) (lf 27829026447) (lf 27829026447)) (node (lf 6319525391) (lf 8737700825816080) (lf 6319525391) (lf 6319525391)) (node (lf 15696546595972) (lf 6345029288220712) (lf 15696546595972) (lf 15696546595972)) (node (lf 29152847) (lf 5850382732893196) (lf 29152847) (lf 29152847))) (node (node (lf 14430743) (lf 13423691717656) (lf 14430743) (lf 14430743)) (node (lf 5514450355327091730) (lf 6415121007530008) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 16383207117966) (lf 8950047768608812) (lf 16383207117966) (lf 16383207117966)) (node (lf 64874167) (lf 8174888844025876) (lf 64874167) (lf 64874167)))) (node (node (node (lf 99987) (lf 207763) (lf 8386961177345074) (lf 99987)) (node (lf 30783396517) (lf 17068649934900) (lf 30783396517) (lf 30783396517)) (node (lf 16255308313) (lf 12530044393500) (lf 16255308313) (lf 16255308313)) (node (lf 38427) (lf 8739904949361718) (lf 38427) (lf 38427))) (node (node (lf 3938827) (lf 197951) (lf 3938827) (lf 3938827)) (node (lf 5372024291182003210) (lf 11839088900112) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212399) (lf 7470927861274654) (lf 34276212399) (lf 34276212399)) (node (lf 27577895) (lf 15966568228400) (lf 27577895) (lf 27577895))) (node (node (lf 10884489737) (lf 205173) (lf 10884489737) (lf 10884489737)) (node (lf 25682075279) (lf 8949356815739920) (lf 25682075279) (lf 25682075279)) (node (lf 14114132549) (lf 8949222598010920) (lf 14114132549) (lf 14114132549)) (node (lf 33873517) (lf 8314800625960972) (lf 33873517) (lf 33873517))) (node (node (lf 7656974857) (lf 26218093596) (lf 7656974857) (lf 7656974857)) (node (lf 7664330277) (lf 6345164579691544) (lf 7664330277) (lf 7664330277)) (node (lf 28105609360) (lf 8949223403317294) (lf 28105609360) (lf 28105609360)) (node (lf 33485089513) (lf 9023986704902164) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 39131781) (lf 220441) (lf 9023168513626180) (lf 39131781)) (node (lf 24607805063) (lf 17067437518906) (lf 24607805063) (lf 24607805063)) (node (lf 50165403) (lf 12531118139420) (lf 50165403) (lf 50165403)) (node (lf 67219664) (lf 8951424037201978) (lf 67219664) (lf 67219664))) (node (node (lf 7610893) (lf 221513) (lf 7610893) (lf 7610893)) (node (lf 14642600485) (lf 6555170228419600) (lf 14642600485) (lf 14642600485)) (node (lf 8950050333482142) (lf 7471477617092638) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16267907625) (lf 7328125834763272) (lf 16267907625) (lf 16267907625))) (node (node (lf 14317311563912) (lf 215423) (lf 14317311563912) (lf 14317311563912)) (node (lf 8386960926004366) (lf 8739899849088016) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31327621769) (lf 8740315387177000) (lf 31327621769) (lf 31327621769)) (node (lf 12956659544530992) (lf 8597100238495756) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 49100435) (lf 33328787484) (lf 49100435) (lf 49100435)) (node (lf 32930883237) (lf 8949220450527256) (lf 32930883237) (lf 32930883237)) (node (lf 14872050501780) (lf 8950048037044270) (lf 14872050501780) (lf 14872050501780)) (node (lf 128747) (lf 15964957601828) (lf 128747) (lf 128747)))) (node (node (node (lf 52240007) (lf 197927) (lf 52240007) (lf 52240007)) (node (lf 7663276581) (lf 17480559688768) (lf 7663276581) (lf 7663276581)) (node (lf 92845) (lf 14593515615260) (lf 92845) (lf 92845)) (node (lf 124645) (lf 8951425916250184) (lf 124645) (lf 124645))) (node (node (lf 10611334663) (lf 221525) (lf 10611334663) (lf 10611334663)) (node (lf 62216869) (lf 8948394743058448) (lf 62216869) (lf 62216869)) (node (lf 36419) (lf 7050089782607902) (lf 36419) (lf 36419)) (node (lf 65919723) (lf 7330462296989704) (lf 65919723) (lf 65919723))) (node (node (lf 4974933053049678340) (lf 12528860032016) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 23802501777) (lf 17062862796824) (lf 23802501777) (lf 23802501777)) (node (lf 11687544482203660) (lf 8738116900775980) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 64349909) (lf 9023985631160332) (lf 64349909) (lf 64349909))) (node (node (lf 13078081645710) (lf 12529536101416) (lf 13078081645710) (lf 13078081645710)) (node (lf 5588619561984085014) (lf 8738938850148376) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126681) (lf 7049680418534452) (lf 126681) (lf 126681)) (node (lf 6886012574028577854) (lf 12117459623978) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 4650039322884967428) (lf 131833) (lf 8175854674803760) (lf 4650039322884967428)) (node (lf 84517) (lf 13217536180270) (lf 84517) (lf 84517)) (node (lf 7664849433) (lf 14589757504540) (lf 7664849433) (lf 7664849433)) (node (lf 111257) (lf 7471893155181622) (lf 111257) (lf 111257))) (node (node (lf 27017941637) (lf 220469) (lf 27017941637) (lf 27017941637)) (node (lf 15965644998792) (lf 6132545443344400) (lf 15965644998792) (lf 15965644998792)) (node (lf 17062194735) (lf 6766965536346142) (lf 17062194735) (lf 17062194735)) (node (lf 62247653) (lf 14523476500522) (lf 62247653) (lf 62247653))) (node (node (lf 7259959083474566) (lf 204137) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14910510607) (lf 6767788291024912) (lf 14910510607) (lf 14910510607)) (node (lf 19172871) (lf 7048716735240232) (lf 19172871) (lf 19172871)) (node (lf 33349167) (lf 10189287729164) (lf 33349167) (lf 33349167))) (node (node (lf 40185479) (lf 13216056901656) (lf 40185479) (lf 40185479)) (node (lf 25146780339) (lf 7470652178059288) (lf 25146780339) (lf 25146780339)) (node (lf 21274185) (lf 8950597524426796) (lf 21274185) (lf 21274185)) (node (lf 8953906156129462) (lf 9019451219403796) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 5509637) (lf 222127) (lf 17617720998968) (lf 5509637)) (node (lf 8034428933981316) (lf 13426115510326) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5624718865319612440) (lf 14179318126620) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 128723) (lf 7050093540704314) (lf 128723) (lf 128723))) (node (node (lf 37558923) (lf 215361) (lf 37558923) (lf 37558923)) (node (lf 8245948290520738) (lf 12801165244432) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275686071) (lf 6556271619103774) (lf 34275686071) (lf 34275686071)) (node (lf 64869095) (lf 31972697656) (lf 64869095) (lf 64869095))) (node (node (lf 23794622093) (lf 213369) (lf 23794622093) (lf 23794622093)) (node (lf 23533014671) (lf 7471888054907920) (lf 23533014671) (lf 23533014671)) (node (lf 5912387943877872708) (lf 7471891276133416) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33873457) (lf 8314938064915468) (lf 33873457) (lf 33873457))) (node (node (lf 14863981684872) (lf 26220194844) (lf 14863981684872) (lf 14863981684872)) (node (lf 15717393957) (lf 7048852026711064) (lf 15717393957) (lf 15717393957)) (node (lf 109267) (lf 7260510969424942) (lf 109267) (lf 109267)) (node (lf 17625670871272) (lf 8314941286140964) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 51718789) (lf 217373) (lf 8601235755161704) (lf 51718789)) (node (lf 8104385361822854) (lf 13769707917376) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 49108635) (lf 14180391872540) (lf 49108635) (lf 49108635)) (node (lf 67219664) (lf 8739493974675520) (lf 67219664) (lf 67219664))) (node (node (lf 23257750155) (lf 216397) (lf 23257750155) (lf 23257750155)) (node (lf 10562739784402956) (lf 7469963909544976) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 17331158585) (lf 6767927609027614) (lf 17331158585) (lf 17331158585)) (node (lf 17073763371208) (lf 7329637663262728) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 40708755) (lf 13420736819216) (lf 40708755) (lf 40708755)) (node (lf 8737021481) (lf 8953892301238288) (lf 8737021481) (lf 8737021481)) (node (lf 8177644761352328) (lf 6415536008748076) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64874163) (lf 16236615331852) (lf 64874163) (lf 64874163))) (node (node (lf 7612941) (lf 34142485532) (lf 7612941) (lf 7612941)) (node (lf 64318101) (lf 7471614250740760) (lf 64318101) (lf 64318101)) (node (lf 48729) (lf 8950597792862254) (lf 48729) (lf 48729)) (node (lf 65918651) (lf 8316590553594916) (lf 65918651) (lf 65918651)))) (node (node (node (lf 70153) (lf 197931) (lf 70153) (lf 70153)) (node (lf 14103628297) (lf 14595423774792) (lf 14103628297) (lf 14103628297)) (node (lf 8740697647) (lf 14182002491420) (lf 8740697647) (lf 8740697647)) (node (lf 118467) (lf 8953900622737486) (lf 118467) (lf 118467))) (node (node (lf 23526186635) (lf 218455) (lf 23526186635) (lf 23526186635)) (node (lf 89647) (lf 6556132301101072) (lf 89647) (lf 89647)) (node (lf 104131) (lf 8950045889560606) (lf 104131) (lf 104131)) (node (lf 62772939) (lf 15961199505416) (lf 62772939) (lf 62772939))) (node (node (lf 24333593221) (lf 13426105548816) (lf 24333593221) (lf 24333593221)) (node (lf 23801975441) (lf 6344065068055576) (lf 23801975441) (lf 23801975441)) (node (lf 106063) (lf 7471616935095340) (lf 106063) (lf 106063)) (node (lf 33484557013) (lf 8315625528123406) (lf 33484557013) (lf 33484557013))) (node (node (lf 8139281) (lf 14178803555368) (lf 8139281) (lf 8139281)) (node (lf 33199842983) (lf 8739488605966360) (lf 33199842983) (lf 33199842983)) (node (lf 108183) (lf 8949636525487156) (lf 108183) (lf 108183)) (node (lf 34560925375) (lf 9019316733239338) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 83589) (lf 197891) (lf 8319478382252080) (lf 83589)) (node (lf 5263725831013024772) (lf 17068648362030) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8739121689) (lf 12392068042780) (lf 8739121689) (lf 8739121689)) (node (lf 48733) (lf 7261199237939254) (lf 48733) (lf 48733))) (node (node (lf 27022140041) (lf 219447) (lf 27022140041) (lf 27022140041)) (node (lf 7931189803) (lf 6765864145661968) (lf 7931189803) (lf 7931189803)) (node (lf 5733016363414871070) (lf 8737290388000798) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 64346853) (lf 14526160865322) (lf 64346853) (lf 64346853))) (node (node (lf 6581132813) (lf 211313) (lf 6581132813) (lf 6581132813)) (node (lf 14914706959) (lf 8738113142679568) (lf 14914706959) (lf 14914706959)) (node (lf 60658375) (lf 8948672842192936) (lf 60658375) (lf 60658375)) (node (lf 32139746991) (lf 8384069859026956) (lf 32139746991) (lf 32139746991))) (node (node (lf 41758343) (lf 14594741413912) (lf 41758343) (lf 41758343)) (node (lf 25146779283) (lf 6415395885439000) (lf 25146779283) (lf 25146779283)) (node (lf 41545) (lf 8951422158153772) (lf 41545) (lf 41545)) (node (lf 16271069753) (lf 16375128551444) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9705989) (lf 203021) (lf 17623358165048) (lf 9705989)) (node (lf 13838863879) (lf 17068650459190) (lf 13838863879) (lf 13838863879)) (node (lf 16525325867) (lf 12392873352220) (lf 16525325867) (lf 16525325867)) (node (lf 33609585818) (lf 8950049647657018) (lf 33609585818) (lf 33609585818))) (node (node (lf 40705675) (lf 222127) (lf 40705675) (lf 40705675)) (node (lf 88621) (lf 14587878455312) (lf 88621) (lf 88621)) (node (lf 25683648159) (lf 7471065300229150) (lf 25683648159) (lf 25683648159)) (node (lf 64868007) (lf 17623358165087) (lf 64868007) (lf 64868007))) (node (node (lf 28097979023) (lf 219513) (lf 28097979023) (lf 28097979023)) (node (lf 32123999887) (lf 7261194137665552) (lf 32123999887) (lf 32123999887)) (node (lf 28104298181) (lf 7472303592996904) (lf 28104298181) (lf 28104298181)) (node (lf 28627505) (lf 8315212942824460) (lf 28627505) (lf 28627505))) (node (node (lf 29031213192) (lf 26222821404) (lf 29031213192) (lf 29031213192)) (node (lf 15717386773) (lf 8948808133663768) (lf 15717386773) (lf 15717386773)) (node (lf 109141) (lf 7049679613228078) (lf 109141) (lf 109141)) (node (lf 17625670340824) (lf 6696735035905060) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 3936775) (lf 218399) (lf 9023997979191400) (lf 3936775)) (node (lf 6587436581) (lf 14182024780864) (lf 6587436581) (lf 6587436581)) (node (lf 50689717) (lf 13218583964700) (lf 50689717) (lf 50689717)) (node (lf 51779) (lf 8951012525644864) (lf 51779) (lf 51779))) (node (node (lf 11839114384516) (lf 215375) (lf 11839114384516) (lf 11839114384516)) (node (lf 62216875) (lf 6133644954980368) (lf 62216875) (lf 62216875)) (node (lf 33849913) (lf 8738252460682270) (lf 33849913) (lf 33849913)) (node (lf 17073763356840) (lf 6696456399899656) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 76309) (lf 10877022256144) (lf 76309) (lf 76309)) (node (lf 12868137) (lf 11977602119704) (lf 12868137) (lf 12868137)) (node (lf 54367883) (lf 7259960945171500) (lf 54367883) (lf 54367883)) (node (lf 16271074901) (lf 8316999649232908) (lf 16271074901) (lf 16271074901))) (node (node (lf 16530959) (lf 14178131155998) (lf 16530959) (lf 16530959)) (node (lf 8470687283) (lf 7049676660438040) (lf 8470687283) (lf 8470687283)) (node (lf 42567) (lf 8740316192483374) (lf 42567) (lf 42567)) (node (lf 67496685) (lf 12116922753062) (lf 67496685) (lf 67496685)))) (node (node (node (lf 4758337232222555140) (lf 208171) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 23800925861) (lf 14596229081166) (lf 23800925861) (lf 23800925861)) (node (lf 8740695583) (lf 14183076237340) (lf 8740695583) (lf 8740695583)) (node (lf 120483) (lf 14527762571272) (lf 120483) (lf 120483))) (node (node (lf 27824824975) (lf 221531) (lf 27824824975) (lf 27824824975)) (node (lf 14911036971) (lf 8737563386861584) (lf 14911036971) (lf 14911036971)) (node (lf 19171845) (lf 8950595645378590) (lf 19171845) (lf 19171845)) (node (lf 121453) (lf 8176261622958088) (lf 121453) (lf 121453))) (node (node (lf 12389946041476) (lf 14590444349456) (lf 12389946041476) (lf 12389946041476)) (node (lf 13217941772432) (lf 7047752515075096) (lf 13217941772432) (lf 13217941772432)) (node (lf 6020685853485730830) (lf 7049679344792620) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 126583) (lf 6203739358644244) (lf 126583) (lf 126583))) (node (node (lf 17054233) (lf 17068646789160) (lf 17054233) (lf 17054233)) (node (lf 16930540709030) (lf 8951007156935704) (lf 16930540709030) (lf 16930540709030)) (node (lf 23374409) (lf 8738942608244788) (lf 23374409) (lf 23374409)) (node (lf 17626477223102) (lf 8175853869497386) (lf 17626477223102) (lf 17626477223102))))) (node (node (node (node (lf 99975) (lf 201987) (lf 9023578146135088) (lf 99975)) (node (lf 23264053893) (lf 13218316320820) (lf 23264053893) (lf 23264053893)) (node (lf 16255314457) (lf 17065010286620) (lf 16255314457) (lf 16255314457)) (node (lf 42571) (lf 7261748993757238) (lf 42571) (lf 42571))) (node (node (lf 7048439726935172) (lf 205113) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5370334616419582986) (lf 8736188997316624) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954184879) (lf 6415396690745374) (lf 25954184879) (lf 25954184879)) (node (lf 64342693) (lf 16246161070122) (lf 64342693) (lf 64342693))) (node (node (lf 6581131785) (lf 218023) (lf 6581131785) (lf 6581131785)) (node (lf 32124526251) (lf 7049400708787216) (lf 32124526251) (lf 32124526251)) (node (lf 102985) (lf 8737704047041576) (lf 102985) (lf 102985)) (node (lf 16455422287022) (lf 5992632050796556) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 14955031) (lf 26213891100) (lf 14955031) (lf 14955031)) (node (lf 8527149196461202) (lf 7259820821862424) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 54894281) (lf 7049267296364590) (lf 54894281) (lf 54894281)) (node (lf 6777925770117427256) (lf 8319474624155668) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 37032581) (lf 205077) (lf 9023442586228798) (lf 37032581)) (node (lf 5299825683971458054) (lf 13770116599866) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11056284949042202) (lf 14179586563100) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 48719) (lf 7473268081597498) (lf 48719) (lf 48719))) (node (node (lf 53302923) (lf 211273) (lf 53302923) (lf 53302923)) (node (lf 6051088909) (lf 6062589015505936) (lf 6051088909) (lf 6051088909)) (node (lf 6768549873409182) (lf 6556683935967262) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 31773285) (lf 5990982246471688) (lf 31773285) (lf 31773285))) (node (node (lf 28097979017) (lf 213919) (lf 28097979017) (lf 28097979017)) (node (lf 32128196239) (lf 7472850127589392) (lf 32128196239) (lf 32128196239)) (node (lf 31327621829) (lf 8739490753450024) (lf 31327621829) (lf 31327621829)) (node (lf 27566641) (lf 6908250365648908) (lf 27566641) (lf 27566641))) (node (node (lf 15482395) (lf 27669333532) (lf 15482395) (lf 15482395)) (node (lf 47539877) (lf 7049264343574552) (lf 47539877) (lf 47539877)) (node (lf 6128983214411523092) (lf 7050091930091566) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33355323) (lf 8174890991509540) (lf 33355323) (lf 33355323)))) (node (node (node (lf 39654023) (lf 202021) (lf 39654023) (lf 39654023)) (node (lf 7663276583) (lf 14594751899712) (lf 7663276583) (lf 7663276583)) (node (lf 95917) (lf 17479207775260) (lf 95917) (lf 95917)) (node (lf 58987) (lf 7473269960645704) (lf 58987) (lf 58987))) (node (node (lf 73231) (lf 212309) (lf 73231) (lf 73231)) (node (lf 31856089765) (lf 6766963657297936) (lf 31856089765) (lf 31856089765)) (node (lf 34544647857) (lf 7260783699850270) (lf 34544647857) (lf 34544647857)) (node (lf 28628523) (lf 6696731277808648) (lf 28628523) (lf 28628523))) (node (node (lf 11422415381) (lf 13423421184016) (lf 11422415381) (lf 11422415381)) (node (lf 17064489) (lf 13214557419544) (lf 17064489) (lf 17064489)) (node (lf 21269005) (lf 6415948325611564) (lf 21269005) (lf 21269005)) (node (lf 13096848487663668) (lf 9023160997433356) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 21381065870) (lf 17480961031198) (lf 21381065870) (lf 21381065870)) (node (lf 5586648824694721558) (lf 8949632767390744) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 60951) (lf 7260511774731316) (lf 60951) (lf 60951)) (node (lf 34425399532) (lf 9019316196368422) (lf 34425399532) (lf 34425399532)))) (node (node (node (lf 20573393543) (lf 198961) (lf 20573393543) (lf 20573393543)) (node (lf 31317118601) (lf 17070935568468) (lf 31317118601) (lf 31317118601)) (node (lf 17062723103) (lf 14596199980060) (lf 17062723103) (lf 17062723103)) (node (lf 30724709) (lf 16246153205772) (lf 30724709) (lf 30724709))) (node (node (lf 27829018251) (lf 200035) (lf 27829018251) (lf 27829018251)) (node (lf 8468585999) (lf 6556269740055568) (lf 8468585999) (lf 8468585999)) (node (lf 15696547384002) (lf 8740314044999710) (lf 15696547384002) (lf 15696547384002)) (node (lf 62248621) (lf 8599298724896776) (lf 62248621) (lf 62248621))) (node (node (lf 14592727393412) (lf 17476662393872) (lf 14592727393412) (lf 14592727393412)) (node (lf 7933291059) (lf 8947708622027800) (lf 7933291059) (lf 7933291059)) (node (lf 27836386959) (lf 7050091661656108) (lf 27836386959) (lf 27836386959)) (node (lf 65400563) (lf 6204151675507732) (lf 65400563) (lf 65400563))) (node (node (lf 18979) (lf 13217242578988) (lf 18979) (lf 18979)) (node (lf 8668436843023510) (lf 11840967949340) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23368217) (lf 8739492364062772) (lf 23368217) (lf 23368217)) (node (lf 17347441217) (lf 9023577340828714) (lf 17347441217) (lf 17347441217)))))) (node (node (node (node (node (lf 5639) (lf 67501761) (lf 16241447170096) (lf 5639)) (node (lf 85667) (lf 17480964701228) (lf 85667) (lf 85667)) (node (lf 8739122729) (lf 13215362726940) (lf 8739122729) (lf 8739122729)) (node (lf 56994457) (lf 8951423231895604) (lf 56994457) (lf 56994457))) (node (node (lf 20573393541) (lf 205107) (lf 20573393541) (lf 20573393541)) (node (lf 12117354301576) (lf 5569595485728784) (lf 12117354301576) (lf 12117354301576)) (node (lf 17062196783) (lf 17488066179100) (lf 17062196783) (lf 17062196783)) (node (lf 30722629) (lf 19889156116) (lf 30722629) (lf 30722629))) (node (node (lf 6132957785691270) (lf 214375) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14910510631) (lf 8948807059921936) (lf 14910510631) (lf 14910510631)) (node (lf 101959) (lf 6415398032922664) (lf 101959) (lf 101959)) (node (lf 33349223) (lf 6202226456402956) (lf 33349223) (lf 33349223))) (node (node (lf 14433815) (lf 13424497027096) (lf 14433815) (lf 14433815)) (node (lf 5516420955310679586) (lf 6766964731039768) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16383207115918) (lf 7261747651579948) (lf 16383207115918) (lf 16383207115918)) (node (lf 66973415) (lf 8315626333429780) (lf 66973415) (lf 66973415)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 8319478650687538) (lf 6836920372497540)) (node (lf 6345029317903492) (lf 17478949076020) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5622748059043647512) (lf 12804923349020) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 63003) (lf 8740317266225206) (lf 63003) (lf 63003))) (node (node (lf 11278859) (lf 209815) (lf 11278859) (lf 11278859)) (node (lf 25144679083) (lf 11976528377872) (lf 25144679083) (lf 25144679083)) (node (lf 34276212383) (lf 8737565265909790) (lf 34276212383) (lf 34276212383)) (node (lf 29150759) (lf 25523158072) (lf 29150759) (lf 29150759))) (node (node (lf 21258769) (lf 207221) (lf 21258769) (lf 21258769)) (node (lf 32128197295) (lf 6768200607888400) (lf 32128197295) (lf 32128197295)) (node (lf 10890807817) (lf 6767928951204904) (lf 10890807817) (lf 10890807817)) (node (lf 29153841) (lf 8385169370662924) (lf 29153841) (lf 29153841))) (node (node (lf 14955017) (lf 24201947164) (lf 14955017) (lf 14955017)) (node (lf 7664330261) (lf 6415533324393496) (lf 7664330261) (lf 7664330261)) (node (lf 43603) (lf 6556823522405422) (lf 43603) (lf 43603)) (node (lf 34559355625) (lf 6203878945082404) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 43326085) (lf 211229) (lf 8319482677219408) (lf 43326085)) (node (lf 31052357287) (lf 17068651507770) (lf 31052357287) (lf 31052357287)) (node (lf 49112747) (lf 12805997094940) (lf 49112747) (lf 49112747)) (node (lf 110800) (lf 8953897938382906) (lf 110800) (lf 110800))) (node (node (lf 11805197) (lf 211277) (lf 11805197) (lf 11805197)) (node (lf 14642600461) (lf 6766276462525456) (lf 14642600461) (lf 14642600461)) (node (lf 98881) (lf 8738115021727774) (lf 98881) (lf 98881)) (node (lf 6489412817325690920) (lf 7328538151626760) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 75283) (lf 217471) (lf 75283) (lf 75283)) (node (lf 8386960926002318) (lf 8951006083193872) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8177645701663940) (lf 8951421621282856) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 124531) (lf 9019312706707468) (lf 124531) (lf 124531))) (node (node (lf 49100427) (lf 33337176092) (lf 49100427) (lf 49100427)) (node (lf 32930883221) (lf 6767926803721240) (lf 32930883221) (lf 32930883221)) (node (lf 16796599297172) (lf 7261747920015406) (lf 16796599297172) (lf 16796599297172)) (node (lf 128699) (lf 16239836557348) (lf 128699) (lf 128699)))) (node (node (node (lf 43855495) (lf 200999) (lf 43855495) (lf 43855495)) (node (lf 14105727525) (lf 17480549959232) (lf 14105727525) (lf 14105727525)) (node (lf 25818654892) (lf 17067426214940) (lf 25818654892) (lf 25818654892)) (node (lf 117443) (lf 8953899817431112) (lf 117443) (lf 117443))) (node (node (lf 10615537167) (lf 210263) (lf 10615537167) (lf 10615537167)) (node (lf 31855037069) (lf 6133919832889360) (lf 31855037069) (lf 31855037069)) (node (lf 38467) (lf 7261196016713758) (lf 38467) (lf 38467)) (node (lf 62248651) (lf 7330599735944200) (lf 62248651) (lf 62248651))) (node (node (lf 24333593235) (lf 12803737941008) (lf 24333593235) (lf 24333593235)) (node (lf 25950510761) (lf 17475181230104) (lf 25950510761) (lf 25950510761)) (node (lf 11688643993831436) (lf 8949223134881836) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 65399525) (lf 6203738553337870) (lf 65399525) (lf 65399525))) (node (node (lf 8141337) (lf 12804414010408) (lf 8141337) (lf 8141337)) (node (lf 25683650215) (lf 8950045084254232) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 7260786652640308) (lf 111255) (lf 111255)) (node (lf 6886012574026480702) (lf 6697148158074922) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 69253) (lf 67498689) (lf 9020279611227184) (lf 69253)) (node (lf 7125357093) (lf 13426113413166) (lf 7125357093) (lf 7125357093)) (node (lf 16255315497) (lf 17063668104220) (lf 16255315497) (lf 16255315497)) (node (lf 65385161) (lf 8738530559816758) (lf 65385161) (lf 65385161))) (node (node (lf 27022135941) (lf 210231) (lf 27022135941) (lf 27022135941)) (node (lf 15966585310344) (lf 6343651677450256) (lf 15966585310344) (lf 15966585310344)) (node (lf 17062194719) (lf 7048440515153950) (lf 17062194719) (lf 17062194719)) (node (lf 64344805) (lf 14523744937002) (lf 64344805) (lf 64344805))) (node (node (lf 74257) (lf 207209) (lf 74257) (lf 74257)) (node (lf 8468057615) (lf 7049263269832720) (lf 8468057615) (lf 8468057615)) (node (lf 27041351) (lf 7259822969346088) (lf 27041351) (lf 27041351)) (node (lf 29138479) (lf 6906326220285964) (lf 29138479) (lf 29138479))) (node (node (lf 48050839) (lf 13426107645976) (lf 48050839) (lf 48050839)) (node (lf 24609384083) (lf 8737289582694424) (lf 24609384083) (lf 24609384083)) (node (lf 41551) (lf 8739903607184428) (lf 41551) (lf 41551)) (node (lf 127609) (lf 13488899518484) (lf 127609) (lf 127609)))) (node (node (node (lf 9703941) (lf 198921) (lf 15970863194168) (lf 9703941)) (node (lf 8034429470852228) (lf 14182432414774) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 95803) (lf 14591636559900) (lf 95803) (lf 95803)) (node (lf 108187) (lf 7261199774810170) (lf 108187) (lf 108187))) (node (node (lf 40704651) (lf 217409) (lf 40704651) (lf 40704651)) (node (lf 8245123388097674) (lf 13213483677712) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25684696735) (lf 6767377853209630) (lf 25684696735) (lf 25684696735)) (node (lf 61198023) (lf 15968447276606) (lf 61198023) (lf 61198023))) (node (node (lf 28089589389) (lf 214393) (lf 28089589389) (lf 28089589389)) (node (lf 32123999911) (lf 8738525459543056) (lf 32123999911) (lf 32123999911)) (node (lf 5911824443228325896) (lf 8738528680768552) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29139505) (lf 6204150601765900) (lf 29139505) (lf 29139505))) (node (node (lf 29031214228) (lf 25007256604) (lf 29031214228) (lf 29031214228)) (node (lf 7664323093) (lf 7259958260816920) (lf 7664323093) (lf 7664323093)) (node (lf 108227) (lf 7471617203530798) (lf 108227) (lf 108227)) (node (lf 17625670871256) (lf 9018628733160484) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 51726981) (lf 220445) (lf 9023448223373416) (lf 51726981)) (node (lf 8104935117636742) (lf 13769684059712) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 65894059) (lf 17066620905500) (lf 65894059) (lf 65894059)) (node (lf 52837) (lf 8950600208781376) (lf 52837) (lf 52837))) (node (node (lf 23257750149) (lf 218445) (lf 23257750149) (lf 23257750149)) (node (lf 46488235) (lf 8736601314180112) (lf 46488235) (lf 46488235)) (node (lf 17071665) (lf 7049402587835422) (lf 17071665) (lf 17071665)) (node (lf 17073763371176) (lf 8385168833792008) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 47000211) (lf 26210220048) (lf 47000211) (lf 47000211)) (node (lf 12869161) (lf 10878086297624) (lf 12869161) (lf 12869161)) (node (lf 8177645701662856) (lf 6556273498151980) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65922739) (lf 17611010109452) (lf 65922739) (lf 65922739))) (node (node (lf 9998687764228108) (lf 13425303909406) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 32930876053) (lf 8738251655375896) (lf 32930876053) (lf 32930876053)) (node (lf 45639) (lf 7473266470984750) (lf 45639) (lf 45639)) (node (lf 131835) (lf 9020278000614436) (lf 131835) (lf 131835)))) (node (node (node (lf 9804456457) (lf 199979) (lf 9804456457) (lf 9804456457)) (node (lf 7663276553) (lf 17069324955720) (lf 7663276553) (lf 7663276553)) (node (lf 8740697631) (lf 14594320924700) (lf 8740697631) (lf 8740697631)) (node (lf 118435) (lf 8953901428043860) (lf 118435) (lf 118435))) (node (node (lf 21378702983) (lf 210267) (lf 21378702983) (lf 21378702983)) (node (lf 6589011495) (lf 6767238535206928) (lf 6589011495) (lf 6589011495)) (node (lf 100933) (lf 7261745772531742) (lf 100933) (lf 100933)) (node (lf 62772907) (lf 16236078460936) (lf 62772907) (lf 62772907))) (node (node (lf 28628560517) (lf 13765810622480) (lf 28628560517) (lf 28628560517)) (node (lf 25950507665) (lf 6414433812757528) (lf 25950507665) (lf 25950507665)) (node (lf 6020685853485732934) (lf 8738254339730476) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64342741) (lf 15962004811790) (lf 64342741) (lf 64342741))) (node (node (lf 17055257) (lf 14591120418856) (lf 17055257) (lf 17055257)) (node (lf 25683644055) (lf 8950594840072216) (lf 25683644055) (lf 25683644055)) (node (lf 126615) (lf 7050092735397940) (lf 126615) (lf 126615)) (node (lf 34290392767) (lf 13079533875242) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 99973) (lf 199555) (lf 8389847126954032) (lf 99973)) (node (lf 5263726380768838660) (lf 17478143769646) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16257413685) (lf 13216704909340) (lf 16257413685) (lf 16257413685)) (node (lf 47699) (lf 7472305472045110) (lf 47699) (lf 47699))) (node (node (lf 27022144137) (lf 220471) (lf 27022144137) (lf 27022144137)) (node (lf 7931188747) (lf 7047339124469776) (lf 7931188747) (lf 7931188747)) (node (lf 25954186935) (lf 8948396622106654) (lf 25954186935) (lf 25954186935)) (node (lf 62245573) (lf 14527771484202) (lf 62245573) (lf 62245573))) (node (node (lf 4464137) (lf 213361) (lf 4464137) (lf 4464137)) (node (lf 23802500775) (lf 8949219376785424) (lf 23802500775) (lf 23802500775)) (node (lf 52792967) (lf 6345166727175208) (lf 52792967) (lf 52792967)) (node (lf 34288279215) (lf 8595176093132812) (lf 34288279215) (lf 34288279215))) (node (node (lf 48053911) (lf 17068642594840) (lf 48053911) (lf 48053911)) (node (lf 32664022707) (lf 6556133374842904) (lf 32664022707) (lf 32664022707)) (node (lf 21271057) (lf 8953896059334700) (lf 21271057) (lf 21271057)) (node (lf 17345860153) (lf 16787446984724) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 9710085) (lf 203023) (lf 17623895038008) (lf 9710085)) (node (lf 5298136284355380230) (lf 13219146793018) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11052161375425562) (lf 12805191785500) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 47701) (lf 7472855764734010) (lf 47701) (lf 47701))) (node (node (lf 44899979) (lf 198981) (lf 44899979) (lf 44899979)) (node (lf 6588487205) (lf 17061789054992) (lf 6588487205) (lf 6588487205)) (node (lf 34275684015) (lf 8737702704864286) (lf 34275684015) (lf 34275684015)) (node (lf 60657319) (lf 17624163474515) (lf 60657319) (lf 60657319))) (node (node (lf 23794621065) (lf 221561) (lf 23794621065) (lf 23794621065)) (node (lf 25681546895) (lf 7472300371771408) (lf 25681546895) (lf 25681546895)) (node (lf 31325523653) (lf 8738940997632040) (lf 31325523653) (lf 31325523653)) (node (lf 33872433) (lf 8385581687526412) (lf 33872433) (lf 33872433))) (node (node (lf 79387) (lf 26862437916) (lf 79387) (lf 79387)) (node (lf 10840642020722708) (lf 6415945641256984) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 15725791765) (lf 7260785847333934) (lf 15725791765) (lf 15725791765)) (node (lf 128635) (lf 8315216164049956) (lf 128635) (lf 128635)))) (node (node (node (lf 10228231) (lf 200993) (lf 8601373730987116) (lf 10228231)) (node (lf 7661178405) (lf 14182002492992) (lf 7661178405) (lf 7661178405)) (node (lf 50689709) (lf 13768341875740) (lf 50689709) (lf 50689709)) (node (lf 54887) (lf 8740318608402496) (lf 54887) (lf 54887))) (node (node (lf 23123270282) (lf 216399) (lf 23123270282) (lf 23123270282)) (node (lf 31855040141) (lf 6344751189086224) (lf 31855040141) (lf 31855040141)) (node (lf 11267803901882416) (lf 8949358694788126) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 17073762832552) (lf 7329775102217224) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 7121154581) (lf 13421542128656) (lf 7121154581) (lf 7121154581)) (node (lf 8737020433) (lf 12389920552984) (lf 8737020433) (lf 8737020433)) (node (lf 16108059722890) (lf 7471067179277356) (lf 16108059722890) (lf 16108059722890)) (node (lf 16271067733) (lf 9020687096252428) (lf 16271067733) (lf 16271067733))) (node (node (lf 5155429569463331854) (lf 14182426123294) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664854567) (lf 7260782894543896) (lf 7664854567) (lf 7664854567)) (node (lf 61011) (lf 8951422426589230) (lf 61011) (lf 61011)) (node (lf 131829) (lf 6697147621204006) (lf 131829) (lf 131829)))) (node (node (node (lf 4758337233296296964) (lf 211245) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31317118629) (lf 17070130262094) (lf 31317118629) (lf 31317118629)) (node (lf 17062723127) (lf 14595394670620) (lf 17062723127) (lf 17062723127)) (node (lf 124611) (lf 14311929716744) (lf 124611) (lf 124611))) (node (node (lf 27829019279) (lf 207763) (lf 27829019279) (lf 27829019279)) (node (lf 8468586023) (lf 8948669620967440) (lf 8468586023) (lf 8468586023)) (node (lf 5840189336398889988) (lf 7473264323501086) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 55915) (lf 8177086256685064) (lf 55915) (lf 55915))) (node (node (lf 14588969297028) (lf 14594739316752) (lf 14588969297028) (lf 14588969297028)) (node (lf 13217941770384) (lf 7258858749180952) (lf 13217941770384) (lf 13217941770384)) (node (lf 32132931275) (lf 7260785578898476) (lf 32132931275) (lf 32132931275)) (node (lf 33354359) (lf 8314801699702804) (lf 33354359) (lf 33354359))) (node (node (lf 17054225) (lf 12392608852012) (lf 17054225) (lf 17054225)) (node (lf 16930540709014) (lf 8740313239693336) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765077) (lf 8950048842350644) (lf 31765077) (lf 31765077)) (node (lf 17557085609150) (lf 8316591358901290) (lf 17557085609150) (lf 17557085609150))))) (node (node (node (node (lf 75403) (lf 203659) (lf 15966836650034) (lf 75403)) (node (lf 24337795717) (lf 14182431890484) (lf 24337795717) (lf 24337795717)) (node (lf 8739115545) (lf 17477328719900) (lf 8739115545) (lf 8739115545)) (node (lf 63059) (lf 8739492632498230) (lf 63059) (lf 63059))) (node (node (lf 7048439728771718) (lf 210235) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372024291182269986) (lf 8947295231422480) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954184863) (lf 6767240414255134) (lf 25954184863) (lf 25954184863)) (node (lf 60132005) (lf 16383600024618) (lf 60132005) (lf 60132005))) (node (node (lf 12853773) (lf 219505) (lf 12853773) (lf 12853773)) (node (lf 25682075303) (lf 7260506942893072) (lf 25682075303) (lf 25682075303)) (node (lf 14112034373) (lf 8948810281147432) (lf 14112034373) (lf 14112034373)) (node (lf 17486886575278) (lf 6203738284902412) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 7656975881) (lf 26216517660) (lf 7656975881) (lf 7656975881)) (node (lf 8527424074368146) (lf 7470927055968280) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 28105872017) (lf 7260373530470446) (lf 28105872017) (lf 28105872017)) (node (lf 6777679273082794040) (lf 9023162071175188) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 39129733) (lf 206101) (lf 9023580025183294) (lf 39129733)) (node (lf 5299825684776764422) (lf 14181219474490) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5660817893911712794) (lf 14591904996380) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65119) (lf 8739905486232634) (lf 65119) (lf 65119))) (node (node (lf 7118946179815563) (lf 213321) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14641550885) (lf 6132957760207888) (lf 14641550885) (lf 14641550885)) (node (lf 8950050334534830) (lf 6767790170073118) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 31773257) (lf 7327988395808776) (lf 31773257) (lf 31773257))) (node (node (lf 12114126772360) (lf 210303) (lf 12114126772360) (lf 12114126772360)) (node (lf 6697148857535630) (lf 8739487532224528) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28104297097) (lf 8950596987555880) (lf 28104297097) (lf 28104297097)) (node (lf 12956659814027344) (lf 8174887770284044) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 41760403) (lf 27700010012) (lf 41760403) (lf 41760403)) (node (lf 47539861) (lf 7260370577680408) (lf 47539861) (lf 47539861)) (node (lf 6128982939130169364) (lf 7261198164197422) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32298555) (lf 8315628480913444) (lf 32298555) (lf 32298555)))) (node (node (node (lf 43848327) (lf 204069) (lf 43848327) (lf 43848327)) (node (lf 14105727527) (lf 17068242825280) (lf 14105727527) (lf 14105727527)) (node (lf 50686637) (lf 13219120837660) (lf 50686637) (lf 50686637)) (node (lf 6381115388755739682) (lf 8739907365280840) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10611335695) (lf 214357) (lf 10611335695) (lf 10611335695)) (node (lf 46488205) (lf 7048438636105744) (lf 46488205) (lf 46488205)) (node (lf 67470001) (lf 7471889933956126) (lf 67470001) (lf 67470001)) (node (lf 29152811) (lf 7330049980126216) (lf 29152811) (lf 29152811))) (node (node (lf 4973805503337735172) (lf 13423689620496) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 12866065) (lf 13764315330584) (lf 12866065) (lf 12866065)) (node (lf 28621381) (lf 6556685815015468) (lf 28621381) (lf 28621381)) (node (lf 6705586425683814452) (lf 8390117173024780) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 25543128214) (lf 11842341328936) (lf 25543128214) (lf 25543128214)) (node (lf 5588619561984091174) (lf 7050088977301528) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6165082517612825622) (lf 7471618008837172) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 130687) (lf 15965226037286) (lf 130687) (lf 130687)))) (node (node (node (lf 22720877191) (lf 201009) (lf 22720877191) (lf 22720877191)) (node (lf 23800924809) (lf 17483252431956) (lf 23800924809) (lf 23800924809)) (node (lf 8471211567) (lf 17070110579740) (lf 8471211567) (lf 8471211567)) (node (lf 27576901) (lf 16374054823436) (lf 27576901) (lf 27576901))) (node (node (lf 23529856647) (lf 202083) (lf 23529856647) (lf 23529856647)) (node (lf 14914708015) (lf 6767375974161424) (lf 14914708015) (lf 14914708015)) (node (lf 14595424355460) (lf 8951420279105566) (lf 14595424355460) (lf 14595424355460)) (node (lf 62245549) (lf 9021511193108488) (lf 62245549) (lf 62245549))) (node (node (lf 14592728181380) (lf 17480957361168) (lf 14592728181380) (lf 14592728181380)) (node (lf 15449483827) (lf 6063277284020248) (lf 15449483827) (lf 15449483827)) (node (lf 32132402831) (lf 7261197895761964) (lf 32132402831) (lf 32132402831)) (node (lf 66974455) (lf 6696732888421396) (lf 66974455) (lf 66974455))) (node (node (lf 20003) (lf 13426112888876) (lf 20003) (lf 20003)) (node (lf 8739122741) (lf 11978407427100) (lf 8739122741) (lf 8739122741)) (node (lf 31765017) (lf 8950598598168628) (lf 31765017) (lf 31765017)) (node (lf 33881665) (lf 12255703884848) (lf 33881665) (lf 33881665)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a1627739dbe77e84a613a85023a5840234e9dae77b845e3528026023a16a1ce9d7e21788821e99de286b847286d90ce2a5d276437470b0749d8e16c9dd61028a9e13aa156779a1628738a96778863e1c28456007849a1248d621e987ce77b9dce33f82921e59dfa2db8f2a3a4a1ca1c44a972a7a1ce13aa162874a1911c2c1d27638d3a77e85b22a784ea8558d262a5a19a7759dee3ca8cf6330a17a76fa1ce8589de601c89c6102849612680a60319d8a054870a8709de21f39dce0a48e920068ebe87190291c2c7a60749d8e34e9dfa16c8a9e13aa1563498a968669dd677b8f2a33da1ce858a19277887ce1c2617b13a840a18ba1d61158cc2331a179873c4ea85885b210284021019dbe773862e87584563308cc6125871a87361d700780221268cd215761d313aa16216c840a217a1c276f862e8738556331802211561c3218a1c1873c62e156616316ca156779840a114a162113470b7738e921c2a1cb3af9102871d2724906193775a1921eaa1c31de9dcd864c1d216c8a9e13aa156779a1c21de9d8e77e8b6e01c9dce0a4870a440902e41da191870ca9e13a85b286fc40a34ea1bb1e584511c2c2921c261b7053854a36ea1b33ed9df186bc60686b9dbd410d04244361af1768622187a1292a7ca9e77ea1ae77c8d3a16c840a1e5845e023809e85c9d7d86bca9e86acfb677e61a7214910285dd27244c4a9f76b85b2775a1767738a9e1e987b2778a127102877a84961a3274809e34f8a01867e0ca0b2619b2da8b6e779a197274809e34f8a05863c9d20278d3e282618b3748561486c5da08786e92a7ddae0749d8e775a18a129850277b8cfa3ca8d4a8638b6a2db9de6274809e34f8a0628e8d8e486904244e8a9d863ddae074a18a1409dee7758f2a33e84a62a7913640d92463b14a9f2a79dd52e4cc0a2e4618b0749d8e16c9dd68559de63438b6e8629dee3caa18e3b1619383282c1412d04a41f618f1318d4a0ff9242491902e40d90ca44d847221485da26386e5856dd7e8569de5862c5b2349a176773840a1de8451861d27243661770ff81d276385b277582923a487ae1c4910240b916e490a1768559de62718d0e01c8b6e3af89ee3c78f2a28e8daa77b617777587ae0ff8e920749d8e0a48712440902e44c84a61409dee3ca8a9f8328855074c5b210280960749df234c845611785021d187861e79dee7739dfa33e8a9d41bd0ce49d9105074c7920744a9f3a484062a79dd5074e17675f809616c9dd6102845e1138cca33d8d2634e84ea77b9dfa76ba18676f81d21d49dce0a7a0be1b7c2fa0ba831e3038365074cd4a77e8f2a129a18a86384a6068821e1b7825a762815218280b282b986a6cd90d20f5903e41b81d1863cd4a00f815a762a0ae432902e49082fa2da8ec5862c6d206d618716c840a025845e3499dee830a17675f8162157863a860ce4677d617785d85b277587461e1879e7739dfa1018e92341a1728558a9f12984ea1409dae77b87ae3ca8eba490902e43291022a7a17f004871185ec49a00c855d85dc09616c840a1178d3e85ccac2779616f77ea16b3a5873d859c6321556163023a15f75f8d32856cac277c6157102809e34f8455854c7ae775614f342806e10c614b378817a15861470a78e96850c88e1cf613784d9d8e84fddd61d387667739dfa223a13b34e8e961cf80261176137025845e3328d3a7759dfa1d49dce223829e1cf61331178d3284bce6a77c51ff40f91fe32f612b7629df605b8dde1576127220a0b71cc87360098cca11760b33008c8d82bc40202c860a11d60ab355a0d277e8f2677550a34a090a1828cd22366421b34b8fb9085c21600c8219826ce961e28ee55c2c84220588465c25dbb207884a5e34e5376e8e528268e4a82a608f8238f2a3c8a071823e0a63c9a06576ece528285db72ca8d7e8235dab3989df1769da263619b15394ce523988e4682d4e5382b8e5282c5da37699da276d85ee76e5da78499daa1789da5849c6061779dc5461c51e1438d26366508705b8dd2159505749792624564daf36b991e36099e5414d26649a905241591864218a622ed8351848d23a461611f76b9dca1779dbd846cc122d18c8d845d6ea35f96f536bcd8635f992936acdae3308da92a0cb5a3008be129bca8229b8be13e6cf9a3e58cf1836e0da0f2a1130e0804d2a7cd4a11e4a972a78bc62a5610f2748b8234d8a09375cdda3758c69842cc220d9610749e91b9840d1be498909583fcaa62b260fb2aa8b1183dce164a48ade83cd05646c60ef2898b0d83aca262ce8b05839cf923fa4e43377856538fce423348e3d838c37621d436b3788c690d5c36a2f38355837c89a05d8561836c3220df83c9835c67612860d33478d9937fcdfa37f8cf1833c3860ef4c2b1be87c12e6cb4e2e68c2a2de5bc38339bc270c88066fa60cf5f2979e1ff97856f0c82a2049bc1832dd8e0d19dd5831ddf677c8e4e7724167057816631a60c333a8cc6025845d82fc29e1ce60bb0fe8429) (ReplayFast.packedGroup 6 0x864847211b8d4e02ca129869e1ea058816e86961eb0b084ee77b85a20749dca1028e6a3959df277d8dd2197855d869dd7e0b084ee77b85a234381d27729d8a0a085fa08aa21e573472743ea1ea0b0a15e11085a234381d2772840a86993fe1129df28318e6a3779dee1588d5633c872613b88d27759dae1eca2166b4444b85785a2102844987acd0e0b084a60749dca058816e75f9d8a17e822a1b161a7074a1a687a90fa0b0a15e10f85a234384a60749dca102855e17686c6831821e19a81a2762822a75f61a7168840a37488b2158615f1689dd63438a9e0749dca102a15e8888d26117808e889866a1989de22649ac28318dd222ca1a5889dd7e3438a9e0749dca762828208a95d1888e15e0b081d27729dee147a21f197924d857c5a2074840a857855e886cdd287a615f168a15d858e162482cd5648262173c287e987cc3fe1eb870d879c5da86480b2778a1f211d615f008816285761a700885613e9c3fe176847211d87b602c9de21989d89343ddd60749dca3438d3277c857676f8cc615a840a1639d7e05885622219de28799dce217855e34e9dfa3499dee0b084a62a78f2a3e989921eaa1a587ccd4e1999df5864c5da0ff87b211c846e35380b277d866a762524f3959df53e9c4063a4a1921c34d0f15a81d277290767638d0e014806675f8fa677c85764939dbd864c7aa1eb9de21959dad343c56a0749dca343a19187acdde8314d0f15a8d0e75f8fa70239cea06c8fa605961b708c9d89343c56a41d9d8e343a1a941dc40a02587921174d0f3a9856a0749dca15c9dbe1028dd22a79cea0aa9076117877a7738d0e77989d2282a1a23018b8d3b0d02e4408711343c2923a48d0e2db81923b050770749dca15c9dbe15a8a9e1028022027a1b61589de6773885e2db84063a482921c5910240b907606482c50b0c1d2772840a0b0856a87a845611480220239d7e15c858e76f9df2112cdd211261eb0b0856a0749dca34ca19377c858e15d9d7e76f808e493c16206c508b49c9101416d05a422504b3f6897d3b0cec20b1904a493615b2829de5034c0d22f8520b3f68e3545dd176341d2264924b932da8b6e77984472748a090b0d20a77e81d2772840a73aa1ea1e49d8e77582c202385c6115a1563499de677b8b6e1388f2a6888b9268942c387a840a75f84468559de60b08ac277c8d323748456008844b22d85610b0dd7e111a156779920a77e8d0e87a879276380662db8a9e1de9dce77582923a481d2772840a76fa1928568d32115801e112902e41d90fa49082c20b18ebe062884a21186c5112c14e87a8792763877a77382924829dfa3a484067758a9e0749dca10290da440a13615087128708dbe1eb9de277d9dae3598672126444787a879276380661de9dce0a4920a77e8e921019dd62a785a217284461129dbe8649df236e814e341854243690e240b903e41d924244287122b09de62748a0a2da8ebe20882c187ac1d2772a1ea8819de6102845217185ca87c62130318499883d27643f620b17681d2772840a17d85f2880ddf6762a1d305b8e4186ecd6277b520b34e840a482a1b9864ddbe0749dca84785e686480c6762619376f81d2772840a176a11e17a849a850cd6677d520b172a2012a7d20a2a7885e1d1840a8509dd68749dce84e9dfa1d9a19184ec40a84e61ff32f90ce49d91f9864dd8e025829e1178cca1cf60b7102a0b5850ddd6850a17b1729df1850e142773920a2a7885e1d1a17a77e87661b79d8d850ddd61d4a1fd84fd272432520b1009dbe1688406773840276f8746102a13e76380960a7845e332a1412a7c7462a7840a4828d321728451482c7462a7a206779840a77ca1924828459864ddf20749dca349a191881c40a0278d3e116520b0239209880c1d234e9df27728e6a39ba0c677b9dfe3558f4e3674a9f2a79dce7758752874a1ff77e85ca77ca17b074a17987ecfae77f61f740f90d1857c40a1178d3e8579de587cddf2482cac275f50eb8778dba413d0ea32f904e48261ef023845d874c746102874e1d49d8e8749df984bc5ca84b61d30258d3a1174a9f1d181d2772840a2a79d8e025a1d2117a1eb3498d3284b9ded879c576878c88e76f61df36e853d876ce7638d8fda77f4dcb3728dce31a61d322ea1d1875c9ee77961c715a81d28719dc9874ca9e76387461b7c29e102873202586dd873d0ca49c90f92a7ca9e76f85a284fc40a1d1a13d86dc08e75f80220749dca102858e77ca18b223a1892a7c7462a787a686da1ca77e876677561cb1028d3a3a5845e00987392a7ca9e86de1b677561c784d853e75f8dba1739df186dc1d21d99dfa172a17a77c619339a9ded85eddca3eba16339b9dfd2a7ddd61d98a9e77e6137053857214e4a9f12987460749dca1028d3a3a5845e009802e023809e85a873a75f9de6220814e15c9de2178853a43790364338a9e76b8482775899222c9aa12a7c4723508d4e33c9df62b0870b3719df1074c40a16c9dd60749d8e1c287461d3a136)) (q (ReplayFast.packedGroup 6 0x76b9dbe1008d0e0b084a610d9de21ec84724339036437843a17185ca75f9df20538dba150443b1de82c21299dd676b843677887b22a781d277289920a09dbe100a11e0198472432902e44c88523c78d0e4339036437916e1478d2610293ee6a5845e1a08052023809e0258d5675f9de67639186053a13628e85422178ca284e89ee2db9df910dc2c2074851e34982828478d0e2a7840a10d843a1de9a96117867a023a22510ec4360749dd60a0a11e3438a9e10e843d14dc40243290da11d846b003854110fc77a8499a9624e9ac110ec1d277289a677f8fb283144370199dd60a081d28479dae76f840234382c21299dca10d9df636f843a11d800e15090da40b90fa26882820b081d28478d0e1299dca1b1a0c6173823e75f443b0a09dbe77d8dbe1008d0e07490ce40d90de150814e75f85ce83144370b08066074851e77582828479dae76f840234384a6355843a1e9847243290ce40b903643e90de871885e10d9d8a054a12910dc7a60b084360a081d28478a9e772840a19e86022689b3600d89421c9873d10ec1d20a0a11e76f840210ea1c610f8536168443f0a081d28479dbe100a15e10ec2c2074851e019828276b9dbe12990de40d90ce82b9d8a19e82c210d81d2772840a172888277c8736338a161019c1d277582828479dae76f840232b8cb610f843a1e987ae11a9dce16890e240f903a17186de75f828e0a7814e006806676345a30a09dbe1008d0e110854110ec43e0a09dbe10e844305385c675f443b0b0843e10d843a76b8d4e77d8d4232d8cae3279dd61108282074a11e76f840234384a62a79dca102a17e1509dce43690de40b903643e913245b90ce11b800202980b27628602778899216888522139d8e3c783320a782f6461804e2da8a3a274a1d5180c4420a081d28478d0e0b084a62a79dca19e9b3226886c66cd821e24f820d168c2aa0a081d28479dbe10082c21298d0e32b8542436902e44c9dd62a79dca26488a110fddae3539df63508cb632b8c9e0b081d21478d2677582828479dbe1008d0e1298a9e77285a2014808e027809610f9d7e8899de67639a96053867a85f85427789dce43689921ec902e44c916e2148f1e4618a3a27b8b6a2dba09a77e45a332c82c2074851e34982828479dae76f84021298a9e102845e180877a41d9dce763a17e0a4800e16861530f6884d180c40a0b081d21478d26117860276b44438549dce110802207482c2102851e349877a11761eb77d867a762615311081460a081d28479dae76f84023438a9e85490ce40d90de441854232e8dba77c8d3241d9d8e77582921eb8711854c14685f8282074a11e854617f0a081d28479dae76f840234382c21298a9e32b8cb215090de438903640f9dd6433910a85f44430518282074a11e76b9dbe10082c21298a9e1109dce85e90de438903640f90ce442a1ea32c9dd685fc7ae85f846d87ac282074a11e0518442773a17a4379036433a15376b9dbe10082c2129a15211c61cf4a0925585ec28276f8402857cd0e84ac54236ea17924bd0e287da0ad110c2c2110814600f8282074a11e76b9dbe1008d0e1299dca17185ca75f9df236e854243690de40b903643e90ce1b787a611c846e7758d4e02c9df6762867a778899208f86c51b7c2c210d81d276b8a9e772840a1cc88ae2209de277589921ec9bb5110ddd60b084420518282074a11e76b9dbe1008d0e1298a9e1b79dce1eb85ca77c8dba15090de438903640f90ce442847211b8cb285f46df11086de24b502b36f9df524bc2c210d814600f8282074a11e76b9dbe1008d0e129840a1729df236e8542437903643384721e987b21cc888277846df0b0844210d814600f8282074a11e76f84023438a9e7728cae15090da40b91321b788ae2209b362649de11b7c1d2772840a1cc86de1e989a20b084a62a788a3832884d1c9cce238d46031dea152773444307482828478441168c71241b846d110c4427628d0e0749dca08c8286573444b40a8019110c15a75f82c23438a9e6a5844241d9d8e0e698410a0c2c21298a9e0749dca1029dd6168a15e11082822649de241d88861e5877a7639dfa77382923a484061129dae88287ae1c4910640d90ce11c846e35380b277d9d8a199a1d1112ddd60749dca0a089927788886168840a195a21a15642831688d0e0749dca1028726778844a76b86562288032058816e75f8282762822a57395de1809df63778d66156892e12848a3112a1ea76b444b1c99de21689dd6074840a11287ae77388a284a85561588666869cdd2831612b1c99de2775844a1eb9dce228a20a1e983fe1688d0e0b084a60749dca102803e058816e1d09d7e7628ce208a855a1b1a1ce879444b1c99de21688d0e0749dca112816205b9d7e0a09d8a08a85f257395de24e95d5112c72677881d284a8666112a0c584ac72677885a234381d2772840a155855e3779df617d9aa224b9a991c9c5a277582c212981d2772840a1c9902e432a1a676b83fe17b87b2) (ReplayFast.packedGroup 6 0x76684ae11882821679dbe15a84160fe89b21e3860e77d903677f85c216f888277c9d7e342806a10a90b649d91360ed89aa832907e0a7877e1d8a16d40dc64a3f691862208985183ddd60059d9a12b856a0fe8dbe1838d4e11c90ce49d90de150814e40d5187192924d1e3c64a26c84620a080161e99186490878e77d924f4828fda1468e3e07a88ad1e3ddd60059d9a12b859e76f856a0fe8dbe183853649c90b21e397561ff84261708dff3429df11e3ddd60059d9a0fe8806204a0ca1099b361e38dfd490c9b22208979461ddfe26c87a60a0859e76f83b68328fdf2208aff0a784161df87310edddd626a864a0059d9a12b846273a97565c3860e1b6851a77d952a3558e3638e8fde2bf916e5b983b62f88c16304a0aa5f2516f0f496b943ed83a0f995c541fddd610588522138f268329dfa40fc29e1e3a16940ec3fa3408f2e109885242d927644d42830a0903716f9d7d26ec152182854114dc60e353853522bc9ba1bb428f105863e1f384950a0c2821709df10a0c59e76f814e0059d9a01a8db2334856a10583fa342828e21788821519de243890da494927242e828210a85da184860612982c7762a21276b428f0a388ae33884161cf877e0b14d473ca885122bc29e0b1c39a763428f005859e7668d0a76f806a36c8ce215a9dd610583fa40d8b6a40e88ae1cf828e0a79d8e1d78d460b148af053806a15a83fa21788ae15190e249490ba10c842a20988325ae503b2da8016766806a15a83fa1d1877e10c9d8e42f922641ea19d40dc0161679d9a3429dbe053806a36c8ce63388cc615a9dd610583fa2b0903677980260269d8e1d7843242c9272436854621788ca1cf50372b0a159188c3fa12b862211c502f0059d9a18b863276b9de212ba1913daccae11f4f5b05981b13d4e18642c4f4b0059d9a15ea1e13b0c21e0654dff3449df9351d07e10c91ee4304d4336e814e0a0a18615046df2db86dd343c9c62db89ed33dc4163348ce21288cb700d8741168c41617685a217ac03200f84a23358741168c5da10585ea128803603187427628ce217985a117ac5da3348d661599df617a9dbd329c29e105801676683fa82f873e1e9885e223846e76f90ce2a585392a7c4160059d9a15a858615b858a75f9dbe77c81628624a0b0059d9a014807601b9de67638b820a782f91c9cd2a0059d9a014807601b9de676389d22e08a091b7dde60248b911a0d0da432853e14e8cae0038475180c016766856a15b856276f45a31599dbd0a0c14e0059d9a01a83fa42c82821508ca236ea0ba77c85c22284283438903e442828276b90de40d90ce42c8016766806a778801676683fa168a0ba32784721ec9dd5168c016766851f12b9dd50a0d0b20059d9a01a9de2103828277b8d621479dce168860282e86827798ac277c86de1298e961c948a377284ca77547273468d9e3688f522a489d637f46831d18016766868277e9dd61d79d8e0a7870b0268b820be4683005868276646df77e86831d89dd5180c0167668d0a3448d1677c9dfa7798e962748dfd168cd62103801676683fa73a84321088cf63448d161299dfa7798d9e3688f4a29b87d6033849d147d0b20059d9a01a83fa218843610c8ca6110c70e10ec7aa77544370059d9a0b0c74a775428342c8016766806a340a0ba1359dd5074c09a84340673a5a0bd005c2c2005806613b9dee074a12e7724017019828276f8d0e2a781d2772840a0058db236e8dbe77c9df634c8d6610d845e007808e88986768359a9614c85e26af9de22568e3510dc0660a09dbe0058dbe77d8d6636c8cae0b084ee77b9dd60749dca1de9dce11087aa778867287640170b0806613b9dee0058d4677d8d0e2a781d2772840a10d843a6a58676889808e84c443b0a09dbe074843a77244370a09dbe0749dca10e82c20199dd613b9dee1e59dfa3ca877a77380163519df634381d2772843677886726ac843e26d89a26a8443f3d68bca3da44370b09dd60a09dbe1008d0e1298a9e0749dca264a1c21ea853e214a17643640170a09dbe0749dca10d9de2178843e1de8016773443f0b0806677581d2772843677889920a09dbe17884ee77b840234384a62a79a961209aba1ea9dce82da1ca2179dfa14f98463ca90da40b90fa44c86c60f9885910dc43610f44430a09dbe1008a9e1e487967639dfa0a48e923b0844110fc06610f9dce0b084ee77b8d0e2a781d277280166a5867249340170b0806613b9dee0a09dbe1008d0e1e487967639dfa3a48cfa110902e43691f6150801632f44430b0806677584ee77b8f2a33e84a62a792124908d8e3af8a3a866443f1f3a12510ec5e27788437019828276f81d277285ea77d8d6617682c213b9dee39a870a876438f0e3838a01340670a081d28479dae76f84020b084a6775851e349806610d9dce1eb84724339036437910610e828276f84023438a9e102907676382921c48cba3a4854277e814e1e5a1ee75f443b0a09dbe110a17910dc0667758282074a11e))) (q (q (ReplayFast.packedGroup 6 0x489924a3ae854610587361cc8cca3a38e96009829e77e9d8e2e48ebd25ec01676683fa40f842e014806e763829e0ba462b12985460a09dd6105801676684f676b87b286b862a25e9dfe266907d25ec5460a0841626f897a30790ca49c90b240f88cd307c01676683fa11c846e35380b277d9d8a19486ea0969d7e15e859276f908677c497b105801676683fa25e90b249c90ca436847211b8cae353800e02c854277d9d8a76f863a874497b151801676683fa1098fb237f42c777882c6775801676684ae76b84d677b8d6232d897a77c8d463468da23078e221e090373ec8f5d32dc4163a687da32d849d388c4163ec8fb63d78e9a1f687350b1c59e1519de277580167668e2276f82c640d857e77c89964619a425c186d6490d5ae0f99829461ddd6265903e1df90b649d913683289865c390df26f9dfd40dc5460a096fe3ae9a090b1c282105903686b86160b1a14276b50375c09a2e3aec77e83242c786b86120b14e23778828277584160059d9a40d8e2240b855615681623749d7e1649df1388c4160a0a14a16785460059d9a43290ce49c927642c91fa40f9706832829e3ae873e77e8ce23a38e9e3a68d1215693c60059d9a0fe862e18d863a76b9df62c28d4e6918fee32f8e22692503f0059d9a0fe87821df9dfa7638d1201b842d40dc5460a09dd6105801676683fa682903e40b90ca49c90b240d842140fda06155855a86b8032334849a76b47d303184a1167dde27758016766859e77c87d276b903e12984d677b8d1a3588da21058356842829e1df831e1cc503f7758fb277f833215184160059d9a261913649d92460d5829e1df8eba1cf9dfa3a38d12200503701b877e7634d473468d6213d8d9d261ddd6266885a3c9a1a91f4c332151828277584160059d9a12b87b286b87d218ac3fa44c913a49c922643290be11c846e327800210b459f1519de20a09dd6105801676683fa342859e77b897a18a913244e927248990ca42f842610b88ae0009dae1eca1ae11b497b0059d9a37a85460a09dd610583fa12984ae76b8d623299d8a22b897a76f8dba054861215090e249490ba8539d8e0a7877e3ae873e2338e9e26f8fb925ec62e155803212648af0059d9a15f859276f9d7e18b8162155462b778859e77b833222b80167668d0a0cc85467789dd610583fa10990b249c90ca436862a76f8dba1f487a61ec9dae35884f6329849676285da0a3462b0cc85467788282775841640b85561568032008803e010816e3388dde1d09d8a77d87a60c7862a213a0da6a788de64c48af0059d9a1518282775841615f859276f9d7e058855618b9dae1ec87d3265884d167c332151828277584160059d9a135859e15f859276f9d7e058855640b862e4329dae49c87b244c860e215459f775801676684d6342833215183fa10990b649d91361678355183ddd63cb8f2a77f8fae77e459f775801676684d615184160a7877e3ae873277e87a63ca8855151ddd600588ae7664283775801676683fa15a82820cc859e17085be76f9df275f8d0a36e806a053860e77b84d610a90b242d927249d90da44d8542151885e1f49de223f88da21388af1d787627638eba77e47d31679dbe16f9d7e053856a0059d9a0fe85c277c8dba01a8d0a775860e77b84d610a90b249c90da151885e15085da26c8e4677d8e6277f8fda25f898638f87ce76b851a26e88ae07a9d89183c97a1679dbe16f9d7e0538016766806a1709df236e8d0a0a0856a77583fa73a860e22089b21e39dae12b842a42c9272436854217687d240da1711e3c4161f38d6213d863e125460f1679dbe1059de21e3860e76b8612351497b1679dbe0a084162f28bde3a683620a7877e1cfa0be22087da1e39dad1f4c3161f4897940dcd222748a6e27e8a02303809a0d84ebb105903d351cca676248033c98eb914dcdbe14d43b777d9d8a0a8cdbe186828f05485410a0c2821679dbe16f88020539d7d0a0c3b676b828203186420a8828d329c64235884f688442a377584160059d9a12984d686e84990a3c59e76f85be75f814e0059d9a01a85c277c8dba34283b676b828219080c615a9dd610583fa10a90b242d927249d90da44d8546217828e77888fe18588da77d8d66128a2121f586da13d9dee0a88ca685a9dfa1d88d45329ddd61d187822148f2a77e42a300f82a20ef820d0a3c5c277c83b676b828219080c610587ce12484a213d8d668609ded0a0c3b676b82821679dbe7628ca617686121869de277d8d660a384f638d9dee3f69dfe1709da9329c59e76f8152200c3b676b859e76f856a775801676683fa17085be1839df275f863e1f389b23428dba01a8542438925242e843210a88262009b510edc59e76f856a775801676684ae1e383b6762815218280b235087461d787627639dfa3a58ca5350c0b218283fa35084763278cae1098f5226e4d430fe90ca433927249d90b2437842632889b91e3dde2181860f15a801676683fa17085be77c8d4275f43b77758016) (ReplayFast.packedGroup 6 0x77241470199dca051820f77da0c63968fb277f41470519dd60059d9a0199dca132828276f85e2264856e06b854606590b649d90fe1b1821e44d88523c790b249c914a43684160fe9cee73a9ce63818d661469df239a8dba8778e6e77b8542219886a055815276280c606d820e1f587da0e8892a3ef8eee38d8fc63319286366927a29b91e27798abe314451b3598066772828276f85e277589920059d9a15b84ca06b854606590b649d90fe44d86c621390b249c914a371851914eda0668b88be68c41470199dca0a09dbe1789dd62648016766856e13281ae151819642d927643f86c644d884e42c927245290da0fe81461508db236f9df6359851b38d8fbe0f689290a0ddd60199dca26481ae151801676684ca0a08432762851a0589d7e08ac58608a81960fd86c5146c1ae0198416390a1a6159443306b8066105816e4218e4283143f788390b50a0c1ae0199dca10585fe17ea20106bc1ae87841d31ec8d4e18841b735887d106bc882778806677285e20059d9a15b9dd6264885e13283fa06b819642c90b649c927643690fe84da1de1b19d7e77c821e17480cd06bc0667728016766856e77584ca0fe87461d787627639dfa28281ae10a90b249c90da877a1b106bc0160749d99065ddd60059d9a0199dca132903e146406701981962208545065c06622080660a089b2065877e233419701989b20059d9a06d9d7e01a83fa76381ae77f8fb277c859285390b242e927249490ca436906a0e681950b1c17631a41af01989b20a088ce06b9dd61e0903e77e90b63c9927644d843106dc1ae019828277584160059d9a06d85460b19dbe0fd857e77c89b2233878240f877e77e90b649d91363ec9dfe3c98433775a0ca26a88590fdc4160a0806606d82c676f854606b801676683f618f864a76b8d4276243f70fd843277d43f701984160a081b60b19dbe26c854606b8016766853a76b8d420fd9d8914ec06610581b615181ae0059d9a0fe87ce1e38d6677b84a2340860e00d84262bf874242f9d8e3328e8e3a5922677e924a1b78ebd10cc4160a0806606d82c676f854606b801676683fa10c9d8a0a8861a4389a9649490ba40f4433019828226c83f709686e90b1c162859428f10585e906dc88201941af0199dd60059d9a12b84d676b878e77b406706b828e0198f4a75f9de20a0888e76f8612762825a03341af06b828e0198f4a75f9de20a09dd60059d9a22480ce09683c276289960ea995e1b4991a22d841e65f41af22c828d033c1ae00881b5019c28e22c828203382c6019877e0059d9a0a09de203382c60fd9dfa34480661d1828e2179dd60fe9d8e01b888e10c9dbe42c9272436853a6859a0e20588ea2049a2664496fe0c58c260d8453b77584160059d9a0fe84ae1359dae77b8d62329849676285da05485390fdc782019ddd6105801676680666b09aba2039a090b1c0ce0a39de20a09dd61058016766871a0b19ac2682883e21084ae13597266b29dae77b8896224831e3c18ca61b983ca19199363fb88fa6b342c70a3871a0339de20a09dd61058016766875e1d89d8e77ea1462259dbe2659a1612b84d620d9dae77b9b061f68ca63d38fe67629dfe6c286123f09aa21919df5033c28e2179de20a09dd6105801676683fa12982c676f80ce76b87b286b868249c90b20fd871a146875e1d89d8e77e8a0a10a81d334581d2779451b0059d9a0fe84261088d122829df90fdddd62659ad1033c4a60b19dbe0a3885e77584160059d9a0fe84f677b8d0203385da120864677d8dbe14f90e249490ba1098746019c75e1d89d8e0199df9033c0167669dee34082c676f828e778828277580ce1c687d61f689966b09aa21d89dfa2258fae3f99b0a248a0ce64f40cf2179de277584160059d9a0fe80ce1288d6677d8dbe185853e6a89a9a43887fe49490ba10940cf77880c60339d8a1849aa26a688ea64c88920f242c7223828f0059d9a77882c618a9dee340851a129859e1518282775897a42c927243688ae2619df20a383f66a59abe23f88da40e90de6b043f715180167669dee340897a42d927644d9dd61e0877e77e8f2a0fd898e83288590fdddd677b878277e877e76385460059d9a340897a42c9272436828e42f922649290ba494906a42d927642b9136432828226680167669d8e01b82821ba81960fd9d7d0a3c01676683fa176862e1909dbe7628dba0a343f7775821e0969d8a83289960ea83f5266cf2a0059d9a3408e463b19df60ac864621688562399721065c2820059d9a0fe899a76f8dba05385424868195266c282775841640b85561ba81463b0498722b854616782c612980167669de218a9dee340897a42d927644d8282775899a1df8fb277fa0ca261499b12980167668fb26af9dfe266903a6b088fe1b39a9522bc2c60059de218a851a0a0841622b9df23ec801610582820b19de218a851a22b9df27789dd677f899a15182c618a9dee3cb84a616780167668d0225e90b649d913621487a626190be)) (q (ReplayFast.packedGroup 6 0x168c29e1cc41432848ae904fc13e0078141167c8061f0454b24f85470cb83bd14fc38207583b914ed16a44b45374a0927d147cc7e3bd88ee3f2451b31f8ef62478fc9123c48e1fe4497299847f46e846b49e917d110d26246f443b255832e833443749e928510ccc160a3442b0c5835d0fdcd563f843b70c7835d0b0d1f242a42a349e90910a3d01a32442834a09151096c316833422b3028f5d06bc3820ef401735b8d6a2f8400f3e4800b3c48fe5001c066773801676683fa0019dca003800a15a856e162858676f9df275f816206d9d8e01b87560a481ae08a842e42c927244087163a4a1a908ac0067728016766800a1629df2344a1a906bc0067728016766800a1629df215b9dbe15a8dd213381ad06dc08a06c400b08a81b60038006772800a77885da0199dce0059d9a77587aa132899205190b242d927249d914a44da152249422b0198436773420f022816606841b70019dca0029de22679dd60019dca17680667738016766874a13286c60fd8145003c006772800a7788066773886276f800e1979df68318e5637485aa06bddee054cd1a380400f0029de20199dce2189dbe104885e0019dca176801676683fa76b87b612a800e762866a77d8d4e11c90ca49c90b20549d7e14f9df2342858a06b41530059d9a161820d003c00677280167669dae12a8066773800a77887b62189dbe21785da0fe81ba02c868e11b8dde43290ce49c927642c903200381461c0815275f806a052842a32a8019054c41205885a6158400f10480167668586180816275f40070029de21768066773801676683fa06d9dfa1d68d123a4800e2189dbe18d862e18e9d8a76b9df602c87b6353847e43290ce49c927642c91061c48006147842d003c06677381b677e8e920059d9a1d6800a77885da0fe822a76f800e76b86420969d8a054854a43892524428441003c22a76f806677381b677e8e920059d9a1d6800a77885da0fe87b61c3910e48990d64398282762865277d8dbe353800d0a0c15202c8f6a152422b0199dce06d9dfa3a48016766875a0029de217683fa18d862e18e9d8a76b9df61ed80b2353870e41b847d06dc22a32b828277d81b686c428336da1b1096c62e191902a76f422b0029de20199dce08a843a0029de21768066773801676683fa0969df618e86461949dbe76b9d8a21880b2054854a4389252434851e11b425b32c800a77885da0199dce0059d9a0fe8d4e76b862e1909dbe7628862054854a438925244282c21c3422b3ed9df206d822a77d41b70029de21768066773801676683fa18e86461949dbe76b9d8a06d87b602c90e287d847d08acfb677c8e4a87e420f77580667738016766874a12b814506dc3fa218857e877419709681a1003c47e0038549002c00a0059d9a228800a0059d9a18f851e76b400b0199dce0059d9a0fe800a76b863e195867219b9dca76f9df6762856e0a890e249490ba06541af0199dce0059d9a051875a77e83fa10a8726831400b0199dce0059d9a06b9dbe0029df215f81b5002c0667738016766800a06dc2c206b9dbe0059d9a0518d4242c9d8a49c867a14d9df5002c1ae76f8066773801676683fa15b9dca192864e7629df636f8d4e82b90ca433927249d90b247e81b63ed9dfa3448e9210b800a32f41b70199dce0059d9a1d6a1a906bc0667738016766841218c86667729df63538fa6432927242c81ae161858a75f9df2221853d06bc066773801676681970b081470059d9a0fe8422109805201d806e3449de6763a10e77e40670059d9a0fe9dd60199dca13281ae151851a06590b249c90ca0519dae06d820e778822a76f86628799d8908ac20e77881b60519dae06b8546146819642c92727758016766806677284ca14d8d4287a420f06d85da0519dae06b8546146819642c927243690ca7758016766806677284ca0fe87b2864847211b9dbe32b846906dc14614681ae1519dd60059d9a0199dca13281b6143a11e268853906dc1b610c9d8906dc14676b81ae151851a06590b249c90ca7758016766806677284ca10583fa17c8d4202c9dbe11d82823538d4a7789df677b8dde390920a0589dfe75f89a608a414706b8546146819642f922649290b249c90da0199dca77584160059d9a0fe814677887ce168820e33d828e06d85667629dbe05482a21509df63288cba35984a2125803614887424828e9677f880277e420f0519de206b8546146819642c9272436801676683fa195867219b83b676f41b703181b61488491051ddd60059d9a0199dca13281ae05187a61688992146854606590b649d90fe1b18416083853a14881b686d451b0198a9e772420f0199dca06b81461e985a27758992151801676684ca08341477758066772899206b841605185da1469dbe196865e762822a75f853e831422b06b85467758016766806677284ca08a453f374816216b8561146c1461769dd60199dca26481ae151801676684ca15b820f06590b649d90fe1b1820e19da1b5083c20e) (ReplayFast.packedGroup 6 0x3b0cec23d2d27e4a091523b1c6ba26b4ec331f8fca3f38eee57a8e162d09b1d3a3c22611981426bc9af631f8ffa21083ee32395da2c58b462d09aea6bb8aa62fd8a123858ade3a3a1ce4684ebb3e28f8633c4e8f6bd8d823bb8f41396d26246045ff17f8a59392d16a4274e230fb83ea5454dff0fa972d36fc3ea5d04cbb3d092564a08c7e49f8fc9089c4320894c1f3de8c7e2418ef63f2443710d91410a1cf7a241865503ec2860ee80fa043837e84442271199ae60509b0608997322ff884a3608dbe6c28f824028cba64f8c1e0509b062128c92325a11a2f29afa36a8fe60389dda25d827a6a8869e8024dbf6c18c7e3de8eee3fd8f42495928249f8fca24189126b4993e0cb895936dc3e657742276c184666b9822664f8c822af8ff24029b0a3de89123bb8fca4a3923a46b8ca2306a11a3239afa2c58b426bf8e162848aa62b742270899b0a36cd00a2af4d6f2078d6b3bc8f41355cc0e1924b8f25c800917fc98645e42270c59b061199ae60508eee2af8ff23608c1a3238b1617f95de1bc86be256927e4a0922a3a18e1a3859aa26bf8b3a0828daa7b580ce0899e7d256cf7a31f8fca3f188d22438e160f1895a6a845ff3068c8e2c58f7a31fa11a2e38b426be8fca17f9afd350cb4e2dd4b8f0c588d224383c60799aa1119c4660f58b8d20fc84220f97411b9c64e1b94cf7278a0892e3c4662e38cbb0f3973132dca122984b8f10c84666c18b8e2fd9afa32be11a328c3d25774b8f0509b063068b8e1194c1f05095de1af86f2033818a79d4b933a2925e49892312e3cd8232083d23248c8e14795de3fc8b162d08b466c29afe6be8eee3858a122a98ade4689282495917a48a8f4229884de3a1499f302899d006c01a47b9045192cee2192446710c846664f8b86119994e0508b8e360993e1ae900a6548ff22108b920fb95792e4cc1a3bba11a32399422c58b422fd9946282cf423858a0a4994b8f119993e2af8b870fa96d12bfd1f24714abf3068c91119c4321194a9f7809d9e12d9db1261d28246844671198142261884220988b66b2498711981422a783860fb83ea10e9742545972a8468ef25cd8d8a2fd8abe83383c22f3830206e81e607a851e32397225ce97462c588f62bf8e262614abf10e972a3bc8386234896625797465c88c7e3fe8f424959282447927e2bf8fd20c08e260ee81ea5ce4a9f11983860508c1a0c5825a323851e32483ba234895e2c58ff21ae860e0fb8a9d183c3161834a9f57a95ce36095ee255cc7e3bb8a9d119c46610c9b05119cf8e0508abe5cc84662554aff2468979255d3f60e181420f9895610ea0ce0f095de2f3832a84681e632384926be9aa209a82660389da1255d3f60e183e683383c25778bda07981d631a8de215744672af97322128bfe2348966255895e6c29ad26a88eee0c284661f2911e4a090820f995de8469afa03883520ab88b66b04abf306843a096851e3238c926b488d22579b0a2c58ff23bc9aa231f869e3608a9f3868e863f4853648a499f2d6899d29bcb4e2fb82ba3ad8c722de4a0b3a189f348e923526ac9f22e149a72598259267ced22e3499b7719fae12c9f75192cb5a19249930c583ba0d9835e07582ce186498731f912a44991f249891b24a28ae63118fd525ec4661f2495b0829afd24ac65e3ce49270b982d601347eb0e183c91f9c7e62f787e922bcf1222548a30c78c0e0d7489740386dd21acb5a3b88b8d19bcd7e3a1400f256800d085caf608545ab06e85a9199c126842465f8419259186c10e03e804d184ceb63ce4143609866e609861a19a96fe0f995a6050a11a686832e24f83c60799a061849a1210c9a2619690222f285d268a8daa199890e35fa075186d826050832e18493be4f09a16233865e0fb83ea56996fe32383660d780fa04382660b38619219cc220d748531f088761fed1221f6d27a45047d701e81a91f4d28244747cf873911d1edc536495478f28487274a091ce2ef471b45a91651c3d28e1c0d23a46b46df3e08fe5050d826050866f19b99111a0cef22028c2919bc3d60f39a165bf866b3068659050d82668381422f98bce2f2865e68586226848c123068c0268696fe6888b4e0ac866a68a9016174466b10c9a26208830a3bc8c7e3de89061998fca49f928a4a0926249590824748f420d48a462ef466710c8ff6689465f0fa8c1a5bf4143050865b4088c91195c6fa83841436099a0e68583ee0fa95a65bf851e0509a2918ec966833451f4028c91050c31610c9a262058ef23fe88ee0509a123de851e49f92824958639192c2e22e3463b10c9a268469a1a18ccbf635f8f41050c4326898ffa31f838683383ba25781ba07a9a066878e263f4928e48e91ae323a11a2c58142686462f059804d18acd26114462324ca0cd186c04e185c3820ee4613255a0cd183c2660d94603498912517fca122a9a0f50a0c28249f45eb45489ad174c94e3f98c660ef41b300f81b116bcb5a2e345ab060827d169cb5a2e141533718151)))) (q (q (q (ReplayFast.packedGroup 6 0xd9526b10a993d498d03249a525f40e9289494cd3627e524f2028f39492c0da0d952470c7836548ecc462b452372a99045489c09227f5223284912d07cc1f207f804d27bc0c627b521b3628d6d483c1220d550074018f82482cefe3f8520704883653a8cdea3ee472f1cb8ea1365cd9633c52032f7836547ed93e47dc3160d951f33718e0147bc0be14451eb2778ea61694db74028dfd25cc9720ef400761497320018db5479c7024a38fd1125c9e231b849635051e324a8b79477cc7e0c28ef640c92923f1519f467928d476cade1c38fc506ac15a06a51d73968a65474c08604d51cf02d813546cceee46c51c72598f9146fc13600d82e93e4cf923f950a71c090a546ece1a3f351b33858fc546bcc463f151a33008c89467c7022b9519b00f82e935ac82235a51932848ae1461c08627f40070018b2a8469af90cecc164068c89001d7320018b462d09afa6bf8bfa2848aa610c9b0635f833a0b89b02300851e3249b0a3fc8eee3858ade46a91834328e5a3d0834e298516f2788d422b1910b43491c141fc3427774e7f2ba870e3f342e331b89e20b88d41354d06a4a4495b300851d1c7cade39f85ab83c923d119cae216a8ad10cec2aa61482b20ab9b0221a9ac10cdca5a1198ac5051c32201340670ee838625f400744284a65cc93f64ff833682c9b022d38bf245b834e0ce84326c1882220e9ad26b098520f3993e0cb843a14f9ae61c7800603f811204a804e6be829a0ee83be07a81e623489726bf9aa26c28c7a2848e263bb8f7a40e928a3f5400710e9ae60cb853e6b0a0b26c093fa4fc806600181466a8855642c9dbe14c886277889721e69b0a77e8eee8468eaa3ab8f2a3c99afa386895a255907e4a285de2858d511c7c32e76380fe044804e0df871e0a9517334d8a0145bc3360d197310cdd73282c9b022fc84326c1833645ba11a3259afa3fc900a6c28d7e3bb90523d0516f5cca0b26c082b2614506f1978b710cdd73282c9b022fc84326c18b4e41b83368468c966be8ff24029b0a35f8c7e3bb8f42495925a1c9a1062908c6e350506f0d097313facf823fa401b006906d21acc0221a516b3de8fc9459c1ee2c3513f402913d453d00a003514b3488a01391ce462b7513b44e8f31450cd7e2994d3f0278d3e117513f3c486dd44ecbb229651373e08fe144bcaa62b751272618add447c09a280511b386891a3f4511312087e5443ce162b7510b0899851441c07e0218b89440cac62b7898646350eb10090e9255cff625550532fe905143cc3da45b49bb0ff89b9439c84276e446f0ff846d27bc40e835471310187111c5c4061c544770ff847511cc3fe11c45431008541271c9c627b4b7f2d38b7d109c3fa1094ae331e8ae12decb4e2de4b732d38b713f2cc7e3f243af32083ad3f3cc7e3f34fc731f8fc53f5cc7e3f54aeb31e8ae92b7cc7a2b74ae731e8ae510bc3fa10b44230fe8421437d16a446506b47c906940cd1f240c50db49d917142dd27642d50d348e919941cd23a41c4d534988d5140ed26240e50cb498925d40fd27a40f50bb49e919142bd27a44450ab49e90f1411d282411509f4a0913d424d14e488506747b9065421d22644e507b489907941fd27241f444b49c8449354d20e3544cbf4808cbd41fd1f632f506f4818cbd314d1ea314506b4798c51411d1de314503f4788c512efd1d62ef503b4748bbd40cd1da2ef502f352847b0ff84793f4cc7e3f445a310585a140ac41685a500f1e2a1c9390c412390445f102845d116c40a11649fb27489f9281c9d22814ea32d88ea13f0c41283742a72d982a5114c40a11444571028455113c40a113449f103849d128c40e12845571048555126c40e126449310384912e5cb5a2e54b8b2d68b892abc9da2ab49ff27489fd280c9d22804a372758a35159c412159455b1048559158c412158455f104855d019c066773473f105873d1d0c4161d0473b10587391ccc4161cc4737105873522bc94222b4ca71038ca53e9c4128524f8b0c483593e1cc123244f6b3058c9128aca2a2f84f4f0798f0f0e1895e0f04ec301e813126acb5a3b789a90fdcf0e0fd4dff3e08b8d20fcbde0d746bf1af8e851b9c1260c5a10911fd1f2467446b284a0fe297846711a91910b8c47e29641d707581de013428f0b888a1089c2263058465089c226050883e0a384661ae8bca3e083ea5d0900a30490023608fe63f88daa1b9a03120fcc1a119464b41589ad18ac40a18a4467147828f0898466050864a20f8c16089864a05084660a3883f20f8dfe0fa97425d18ffa3bb8c7e3de88e23d34e8f0fa9745192cc1a0a38226050864a210880e2099ade6b2831e50094060f583ee0d7836665395ea0b3861a0e08991192c2263a381420fb864a3b0a11a57b4ec33de88e23248c8e3fc8ec13d3c6ba3f28b770a089ad192c2260fb8e8e11981423248c8e3fc8b163d39b2e6c695ee3608bf62d09b222848c76233864a6ca8b4e2788a5a45f927a46491ba83f839a2dd4f4f3de88e2) (ReplayFast.packedGroup 6 0xf3932e4c38eb64ca4caf3368f8232b8fe1823d38e4e68e16823611f4cb8d7e4c85fa37809fc212c9fa1844e1124c083da4a761130f383d24a6610f4df83ce4c960f727489d63088a99837ce4a0e74e4727894b9365d4e627894fd313ca1231d8bfa27882b235082e246d89863914b832e08a0521cc9623e4486f21c8c4e21b4d933648d95609cbfe6098d691f1cbfe3bc830a35a882249587d21f160d70248d2e11160cb35884ea34984560078499831c4860354ec309b8ec182fc4121588ce60134163058855582ecd26023845582dc4ce1618141141cd261418082115449f13e849d82bd0c241980e582ac50a1bc45530f3931d122c552122609b67489e2672607b0f496757aedeba67660776669c36807c912705449f35880be1274dbb36e85417ebce5a32d44930318491088c22202a80e57e7c8fa23b88e26655f77247890666c5ed702b9dfd7aec90271a5ea702b847979fc34e0395dff353847577ed52a56383ce5574bbb0d196a12a5c5e62a586c51efc06a10847bb1ef8bba1ee446b3718d662bd846977dc06a82e4a972a585411fec8061fe5df33898fcd766ceee3fd8fc532bcce67668cae38c5def3028ed21695de73818b112a1ca86348808628153bf2fa93bd34acd1a34a8f5505ac29a05a804d46ecf7a46e5de3385910e3bd91e5043cc0e04382de0d65ddf3a4a1f1776c0863488a862805dd735f93756c2ceee6c25dcf28e8d99772cd8260c5da70508d8276950df576818a6134edf0648edd1ddceb61dd4edf0639559086cede08685a51ddca6e0ae91ca4378775377cfa63778fc231a5dc77fca01e15b857615c9f9e81e85ce7a95dbf377855976ec2a27685dab040804d688c37a688890276a48972258bca1965db305983c20685b336cc882220297496ccd74e20e9b3176bcd321145dab44887da21b5da331d81920e749ef35989ed767cc02324516b3bb9169027c0960278b89766ccda3398e390ffc3fe10187c5763cc3a2b75d8b3118add75fd0ca18c5cef4a387024435ceb2a98e162b492823f15c531699c5216b4e9b1cd8e9e3a68fe5739c5ae169829e714c09a0ba5b0b3ce87b63f14bbf31883c90f0c08a0248b89075c322075432b1c08bbd075c1d6078c3220f183c20caa111044c1da078804d03fc11203f804d173c08e1735b0705682116c0c2e2296917e6bfd0ba0e6a0fd6becce23b95ae7307853a6145ad330799fd0c8c37e0c883bd44ac9020c39a220de912a0b083ad2bfca6e0ae86fa2bf4437419921d0a1c28610d8c1d45bcaa62b941470ca8145443cb2a2a98a124434e472ca8aa6391916d6b3cb42325478f0c3878d6b0cbee2fd97d5174d0161745abf3bc8eee62e5abb7358e1e6eb5aa325181e60f145d33248bca2f385d1498d2623d05a4b2538fe5691cc7e31e968d68bcc122d18c99688c30e6885a2b2ab8c69689c1ce4fed3fa0eb53bf31b89e24ef5a232408681687cb7a2bfcafe1dc53ef2f38c91335ccd63b95083025905b34e845d3cfcff6386a07d2dfcd7e2554a472919c1e715890e6d84a472919b76240996d291c91623f891a67143532d38b7e46d91ca8418726416925a0d48a463cf4d5f06e83ad2e6cc6e2a982e2398916d2dfcb4e2e68b7e3578352420905a1c9926e4fb4d5f2908a521c992563cf4d5b3578d5a2f85a1b38c8685684da122c15a172ca8495684c67a2c0510b31b8ad24428b79683dbd63fd9bd9173cd32173845d682ceee3bc9649681ceb631b91e164fc9e235059133bb8ef271451173bb8ef25e8453b14e92952bfcafe44558532418681609c7b630747fb0c286fa2418ef60a187fa1f04a972a590fd0bfc12e0c7a1090bcc2fe00982f15ccc82264e570335884a15bfc02204d55df3ca9eb9569cbea45b53ff3868fd14fed0a62ba53f73de890e3f24ec302f8ec14fcc9da31a53ef28f8f3d122c48a01351bb24391b949cceee3ce4caf2528fe511ac67638e400711a8ff22af8005328cd2e280446b0018c1a4fd93fe11aa0b22c592720b482de614843214782266c19b0a32b9afa47e9afe328993e0c5836604093c701381f70e081f60ee4ca3001846a614a0b23068b1610c9b061479b0a32b9afa32891fb35f8bf63bb8c7e2a98a123858ade46a8702492928e30f8fc532bc006614822604b8c1a32b91f949dc1ba23483c549cc006306846a2e285ae34d92720018c1a11a8b8a82c8a7e0d55273280926b44183552cbca362f8446b6c0800630684321479b066c28bee3bb9852089926a11a9ac23ad8a6e841925a3cc8f3a35f880a2cb446b0aa9b022fb80063068c8e2c5846a64f8cae6be8d7e0b88a12328dafe2d08ca149ac006306927649a4b2f6be9ad204b924511ac22600183166c08c6e30692720d9853e0e080da04b95de0ee9afa0628b2e07d8bea278846a6bf53c3306835d4efcb724428ad54a0c47e4a4527f2dc927b1978f3149dc00661482260d58122328524b396903a298830249252730018c1a4fd93fe0b382da614804e0898102)) (q (ReplayFast.packedGroup 6 0x85bcd7e85b629f3628ba18a6cbf635f8a122d392618a5c64a2e8629346a8ae98a3cb4682c628b3bc830e89962873a185aa2ba62838a08b262cd97d18a0d52e2c8953183cca2645655675598b3a5584a2735f8bf64328a262ec8631458e0f2458513b2ca913989fc81620b88465db625b20da25989ed1fa72862772a986ba37c5a7735f9a75807c91e80762736fb880a70d626f6fb883669c621b6f788366984b738868b7103dc29203d626b586880a58d6267284926144ecc6e2788d7e44e523f35f923d2dccbee31b8b7187ed1b64708536434a1fa3f24a2b3c58a29820e08234bcd2e27e513b2fd9139898e1360a0a171897ceee0de89123de887e84b92864a287da4328f321d48875322cc122ce8c8944ecb72470a106848925a44e625b3608ba1895cde22ab62532848335893c81618c4d6b35f8d69892ccc238e624730085ad890c83a2089bb588fcc6e35f993e0b8a1062ec925a18c51eb03784953d1cd7e6f74a274328e5a3d191ea29641fb28981f988ec48214362372ea903d3c4cf123f862332d0a0b188bcd7e716622b3bc88163ce4d9b3468d9983bcaa64d54b3f2cfa0ed889cd7e2ca8e85888cf7a354a135887cb1e073a1ad429cb1e07383ae429a1ad886c70247062172a98986411a2132ea912d883cd7e2848df61c7620b3368cee3c6a191337c40e33762033338cda3664d5b3568d992aacaaa31a51e32fb91e187ecc462b261f7234916987bc7f61f98f0a1cf523f1ad923d87ad25614d8fd1879c3460d38495878c9fe27ea1a20218d2214861df27897b121fceee3de891232e445b0258459101cdf63a24403100840621f61db2ca8b91872cd7e87261d7420a1a27e461d3300917316b917284e61cf37d8c331ad818e7a049232c789228624ad73e98c692b3cace30c8ad541fdd9241f61cb1a9895569dcd8269d47b71ed8631452ca7a45261c72bc8c69870cbca2f387ed859cb422ab49435fc89e25f7400b40589420025d930d1834e7644d371aaa029111cd36024844541fd07e7c94dd3374855941bc54e1a24b0b07b8b092c3c83a85942073628c6e278906d07ec1fa2c3820601360e724da0e547bc52247b81351a3c91245a448b1a3848a1a2524f3bc924d6beccc66be494b252889586ec52a21e61b703682aa12561b34418359457c6a22368e1e26b8e8627c915d83eceb683e5f9f35f8d8256f5c2323a88de70850df7e790de67161af387916d2e4cb923d0523b1ae86b2050522f48a922e14d90ba3f2913f30d923925bc96e44f523f2cc818e37d8ad63a2847e48f61ab35f927f2fd8c6e2788eb649f61a740286dd867caa6284a179866cc8e2f18b0d686cef23bb9c35337ccde1048cea68661932758b5e2f8419f37d8e81066c19a067804d3e2cc0e0b48f8941bcbee41b4fef191863e3fb47231c882a5831de8a2db9e150a9c3120a95daf2f08bda0d7483f2f2883d035c31a0354a2f28ba0c5114ddae1148d3a3ee60f7105840e1fc5fa32f58b621cf87f1772c1267e8a0f5437c8de43746132fb86114e0e1363de86fa4d6d2861f688754d5cb4e31b903d449d3824e1804d410d35a4d5804d3cdcd7e7724df338587163a18b9e449922932fd16e282c5aa3a147173bb8a090e9ceee26183a685340f73ab8eaa1c5904232f40f303c800203d49e72ca8df22798ac52e8cf362e88f45125cb2a35f8495862ceee861ce163f4870e45b60fb31b8bee35f89e241bd06e3d1601b1b2a019481c31e48141fb07ea0f924acbf631b89e23ad892985fcc922f2a17d860c95e83353ef4fb83c585fcf8225d8fe585dcb2a85d617b3bb8f7a38591d945ecc822a98a12296917a26187260e9c3a62b8617731b89e22ff863235f925a499a1068488d420d08a6585cc6b226b616f2a98a121c7616b3048b3a32361672ff82b6681616323888d662e615f0cb896a0f1615b0ad82e1850e14259888ee58c61533858b1e3a04def2a98e163f4928a4a390ca180870227c8ade3a18e822ed8b9e2878a223608d7a37b87c21f28f3a3a4847787f8475853cc7e14d872630fa12d852cb423238bc62f38b0631883b9851cc6e64f614323588e259250df23588e266b4edf3b790dd688c6fa6885a172fa9a15125cbea12542e32fa82e182ac27a82a5f7723b9f75777c752777511b3bd911935acbfe35a50f30f890f184dcffa84d4b8334d8b813b0c4f23b05ac32ff9ac125cc32e25c613b3008b89420c79e42049ab30189a984dcf7a238a12d84cce167628fcd84bceee3f2492b24a8b7129cc0c229c8a35440caa6440612b0e183b9849c3160d9853e18661134089d9d7e8ccda3338d9d73acb1e73a5f9330085a54c3c9da33989d63368b424c38b052a7c9d22758cda3338c122d18a8e2a4812a36744db2a79fa213984da7e4610f0f4938d823c12e83d530f07b8e362c04e5313f845532bc9da2d7804a01083a222c839231a8fa24088abe8448ce633388c63808cda1968bca3258b4232b8e323048432366a10e3008e52230a08e) (ReplayFast.packedGroup 6 0x2848aa63a98eea42591aa4659f922a09da288789de28080066e2a0fe33086ca0608a720a2537b29081da639936f47e98d949fc8ba7688005480cdb229051e72908c0e48181da3558db2846a0b27279a628868b162d08d827248aa637c86aa00192022e7a17a4795203698a21a3608df21aa800621f91e722e9c59459cc0e3558db2846a0b26fb9bde2c58b4247e9be143acd8a20d8f41382ce16479912d37bc2ba68140f7247881e03d4d9b3de8cb9297d1aa3968a5d35bcd8235b43130c482ce0d64d5f38598d9123c9521234b0700a80460ba4a432908372076a11a36697be2ca8d7e37b97ce3bb8e0a5f08b4282c8c8e5f18bc649f97762c188b65e94b072788bf632089123dea12e4a1928a4a4935639682c22a88a5a2c18bb63574e0b35f8b2a2a98a12385a19e1c797a637d88ba0014def84697be35f8b2a3e0900a1479d9e3258bca5f18b423f8913a5f08e063a98aa62848fba37a871d366c3ce2904c4369c9a663bb8c2d290c1da5ae8bfe0c18c8229098e63bba11a6358c2e6368b4282c98de30fe1e685d4c2f2ca910e3858aa628491aa4768c3e40e4b9716b8b96301a1a1290c1da5ae8bfe3e0a11a40298d67678c9635f8b2a6378b4231b89e244e98da3a98aa62848fba37a8335286c6d288e49cb1f68879262c6aa10147c31f0970e20d97751f0c83a2129a411bfc05e342842d076c3d607643ff2d091650e9c3f607bcd9a8348fb9076c3a61298dee07b8db2076882e3069206323a2c62c58b42290830e3bc863249587d21f086fe0c38ef218c92561f487ca0ff9266848925a42e853635f8bf62628cba8538fd24468c363118f7627289e72868a162799dfd262c98635f8bf632093968a299023108c3e30b8c3a8858cb688789e63828d4e87f9ed5076cdee0e981ee36c8c1a4818c8e8b18b162d0898a0768816290d8ba47e98b1262d8a26229de262641db07b8c1a3238b422c58dee0e98db2481a2c635f81222fd8a3a0e88d564838aaa0b383660aa89fe0c08bda0c68a42260898a3e386d207682064494a432fd8c827539dd2814a2762908eee4984ea3306920507bcdee0f790ea26589a23a896ce3bb81ee3f4928e27ca22543ac3de3a896ce3bb88fa07b90e93a8cf82402851e7678c962f296c63f8913a3818ea63a8a16d2e0c09a2e050eb87a863141bc82e21196ad23cc8ea23c4e8b2f292010e9c3d60e9936e37b8c1a36c8c8e2c58b4260f91fa60d43a70f583a5383c95241b43a763a884237b8d8a4db8bf628e8f1e36aa0f22178c1a3238b162d08e8a8b196a23bb8cba3d08c363118f72495925a14d83a642e8fd24de89e63868e0e1ae8b9261e8df661690ea15386ca7f456a38b188423628bf60e898ba8a28ef21ae8b927579d4a37da2862624e8b21788423628bf63a28eee23e8cba3d08c363118f72495925a14d90ba3f483a64de86ba2e4895638389e637d987a43a985a254854e7fa43a72fd8a120e94e8b2108d8a64086ba2848aa65a898a283e990a28991aa48c8ae28878e8a0ea988637d895280698658a2cbf632098ba8a299018a1c6ca61960f337b8a3a3c78daa63aa0f24db62772fd98ba640990a3bc917b278917983cc84237b8d8a2fd8c1a8668c8e2c58b4283c887e63186ba1c560f32108d8a1ae96a2628a0fa26ba0f264256a3355990a5a8a009866c8de23e98d132eceee32e58eb36c936d5a8cbf62ca820681782aa09e83554e0ca122c8a2854dbc3d60f796a20f783d637b936e2fd8d8a21096ce3bb88fa3d0925614d8fd207bce063868e165aa96c22d081ee866536f37b83d64028a3a3c78daa4e0936e81a538328e8f354dcc82e21088465c1536f21088465a84def0f5a296306a2764818c8e2d08b168468db24e0936e4dc98f663aa2c662b8eee86288160738dee1ac88ba61553834818c824e098c263d98ea63b837a888caa631b8b4e88853838b08d5663098f662598ae0de938189de2963068c8e2d08b168468db20f598f660c8f3663a884289d41db076816609f47230b387218b1c8ea23e98b9308c81620b9889028cc220b780a10a2c27e0a281ba2c58ae1708c8fa70862c323788fa71d62970f7a11a0f596bd869c9623b2c51e2f2a1a52d5ceca1cb4b531ae8d828a541cb36086ba3a141c762882b6642401b4888ae22d48b562798a5a3848e0a07181ca00662bf3929da1297ca122c68a5d49ad26a874625335f8aa689462bb0aa83558adcf8a013497b0c3891625e53fb387a28527acb2228481ce4fe401b27a80198accbfe2088ef2498629f381922188fc6da09f593f20da29d4fec90a38793f9081cb2a88f40f731b8bee2d3830e3bc8c823628206486887e49892564968a161f4853684187c284b993e3dd80f58abc0b6013521b2fd921985bcb162d18b425afa16e5b062ab35f96bd77fe1fe77f62a7017842d1c8c38a1c84aab04582da0d548f323c9b4d0e3c38e2aa804d2dcc9e22dc922127dc3c206940a327d91060f0809e02852232c692218a8c6c21a89519))) (q (q (ReplayFast.packedGroup 6 0x1a88b7d4dec63226b967a1ae93794fac792175416b306816a17f53e754d83ea55a53970fa95354dec2fe57041070c68106842527b396834e32d42830a08c1d45dd59a366c3ce55a49bb2438d9924bc92e26e4ebf3f6867a38f4a073488a05326cc1a3264d0f2db8d0e45d8ebd068c1a205783b945ecb4e45e524f3a487111dacd121da806e10b5217340842d313c7ae313516712b842d43ed1665c790fa459971e4859a6e0fa9839492c70e77c521740891665c7983a0f3992a3ac9a867679a2e6a289ca69e491b2469de1459c66a69b916664a83d660e516730693ea4f9916632392030c5836684991e7099837e0ee5167571866a4599a6d46bc20a85751670fb9839450c31a07783b9437cb1e86150db171a0b91d5d0da1d7875681150db7cc874a7c642bf0a482bd428c03600f8211382cb1e3824f5f2c7a1893a5e0de4724ae73858ae5313e13e4229ea632c871105ac3be0d9835e02d807e05a416f05b8555309cb662d682f9303cc0e0b7a1b11cdce961cd40fb0c580f90ebc37a0c389020eb445b1e78459249c9268914ba700882112d1cba62ed8a6128bc5d26ad8b466ab8bee3fd8eee28b90223e19aa635f984231c80f63ad88c26a54a2f28b9aad2d1e0b276790220018c266a98b4638395cd309dd9e408800682c8b163008b5a3fd8eee30997223559a9620b8a264a2a1366a78f8e313993207683e25734c4f0c58386313a12a31a8fd22bc8e166aa4c2782c8b163008ff63bb88460f78a2664c928a84d9a9e10e9a9a23b8fd23859aaa2d083f25734ae726185362b94b2f3098f5d12fdf727e284be7d440170058b2d3f8c98e89f9bc13ddcef61f24f733e08fb93dbc29a0ba4eeb23d93fd019c31601985fd2bac98e3fe80192b9caea2b98bb246b4eb307aa14917fc3160f1430317f9ab63fd8eee8469aa63ac97220c09aaa2d0a0b230f9aad0c0cbf62ca8ff63bb8c7e8678a1230b9a9e38283020c188d283399313ace11a6a98ff63068a1e3238b426aa45ff4028db21478f827679a2e6b08bca3259aae6a98fe22c58b4235f89e23819aaa4888a1217f4e0f0fb9841264c99237bc37e8494d9330590123244c4f23488e28339a9d157cde21574a2f0ac9841042c10a28b4c43402a17d2e6cb1e86b438b70890dd0a9c38a0a9472f3c2872d290cbea8514a232fd92490d4cbfa0d44a1f2c791f9280cb5a76c49e72c88b99272cb1e313498b364852125ec8821fd49572d98b621ce491f3f48bb284c487f3859ba11a2c5261a2481f8909776202978d1e3c9e2450472b2429c151c8cb5e4fc44873338cee3b942a71ca82a5035c486035465f4369215101c6b6101419f1ad819d18bcd82262454f3ad8a6e1978ba109fc11209f428b272928503dd27a2de401b0a2801a29081da18b8c1a36c8c8e6868b162d080f686aa27a72c40f72908c1a0a28db23238b162d0937a31d8372076862e6868bf60068d7e03d8956048854e47e9ca270a920e278830e24782aa85191b687e90a206081920eb800606ea23d153dcb272a854e48340f735f872247e9ca25299c2a52b80f51c8da1a2fd8c8272c9c3672a8b4e0c3881e899462f0a2801a29081da3068db232392062c58b4218b8d7e47e9ca249183b603682aa685462f72c9a7272a83b6362854f28482aa0b844773ad91390a2c01a29081da3208c1a36ca11a3239c9e528949a7258b162d08eee2fb9c926358e162a983720a29c260c3891e429a18a3f49b7a06e92864a2a1064d590ca29b8f6e3de8d6e6f79c5a69887220488aaa1b4836609f8bda0c6862d0a2cc6e2fb8eee4819a62360828a6f7a21a37b428b4819a623858b160a2922a26288ca001428b8858f7a22d9c59006c4762fd828a0768a424598c0e36ca0b26868b162d0937a0dc8c7615384a621f925649692661f4853642ea12200691fa5299c2a52b830e202891e446851a85387ca3f48c463dd8f72279401b2619a1a2fd94ce5319caa1e38d7e2848aa6006487f82c8b1636c9a1a3038d5621f863247e880a70a487f686a27218c454f0769a1a2fd8a3a2908f1e36a895620d8d8a43a9d52495926642887d214d89f226280061e3887e47e9c5e70a830e25e891e6df83ae1f28fd21b2854e06e846238186851e3cc8270d878e72a49572fd8c82693830e31044770a281da29091663208db2846a0b26869c9e525949e7098b162d0891e635830e2029c92382a18a0dc8c763858aa62e78baa2878a220738fd24a1928a40f90ca1808f763dc924e35b87ca3ac84750a2ca42303831e04391e628e91720aa8bf648181da459920282c8b162d0937a0dc8a02495925a49989860a8a1220a28d7e47ea25e49f9c5d1a7c69e2554a731b28e0d0a2c372768800631d8bf669c9caa3628a122a9a21e32d9b8a03686ca0a281820e74a030768a424598c0e48191e682c8b422c58bf62808eee43a91fa6994a032908c0e479831e28e92020769166481810e45c82aa82c8b162d0937a31d83722fd8d5689b9a7272a993e43a8a26) (ReplayFast.packedGroup 6 0x69942096919e3ac88d206e90de6c3512b2349569416cdb21774f2319a85df3c8973617780060fa98553c8c5de0018f225a9a11a3884f2f38896a53c8c5de001a11a0fa9a0506cc08a06c82ed177cd521774efb0f696a5354cc1219645df5cd98563be98566a999421749b1a31f8eb26c380d210c865a6c58bce3008eee1889aa26c49aea0c08b4e31c8aa60dd8f7a35493f5034cf2217780d23fc8f866ab4f233cb8ff232585de3fd8ff27678f2217780d26199b2a6c882b22d091ea57b4f233cb8f2228485de2fd80d23fc905a6198d7e2c88a5a45f9d9e8419b2a0ac8a41416cff61774f2f17780d264f8f2d3c8cff27678f213cbcff65d14f2317780d22789aa9177cff22af85de10c97423fc9d9e6c98f866c59a963ac9b1e27298613bec3e65784ebb6899959177c4321774e6f3ae954927bc3d25a945df65380d26cb8ffe001866a69843f76b588225ce41ef0c390a5034c4323fc8f82034800624d866a22b894a225830207b83f66b39d9e3248bca44d88c276f82f226c85e63ee873617789ee39d8e6e8138efa7ce49ef27b8e627c2a0023bec3461d3972527bdf0e80a83463cb9741177c5de39d8e6280345e7371a24a47c45df7f885de80243f707b80d2001894a0c0889622b89363fc97320fd8c922f2913676f9fe217789b280245df17785e67ef89ee7b743f7034800619a85d210c83f66189b525d043f75cc80d2001866a252830222585d23fc8f223e189b20fd8e7680443f722588c222b89361cd912a35f8ef9027c09e41641ef10c8ff23e083f63e181ed6a7d54a0f395155ccc4320348006174866a22b973277d9a9e5a95df76908822774c3ce612573365397325b459575528f030fc96a5034c4320344efb65083ce5cd40d33fc90026188abe36f401703480153aec3d655e499f0fb80050dac36a229443f24e89c108acb5a77b8ed2267843e08a89d2348809a2c18f023be8f6e33c8eba65551bf01f91bd2bfceb62028afd44ac9b25fe984a61398461be880a44a9a221799ffd3dccee23dc44cf7ef84ce7ea5db302689fd752d7467529865753c3d66545d4b0f995ed708c3ee57b595b65698450e4c04201283921c85b530f3994d6b1c3e61fe5ab70f487f96acd5ea0f997416abcff66c65aab3fd9b29689c2ae6895aa70f398556a7c3d25455a9b08998616a5d5ea0f998616a1d5ea0fb9861698d742690c3ce6185a270ac9ac5685d72a0fa9849681c3f255259970fb95e9656c2b60ab985d655cdca3ee593f3fc8abd64dd94e0f5986164ac3de653524f1d4924d63ac27603358b30248f59313c29231341970568195394c0823945723064972110dcd8e10d80ed610c18e064956d60dc7964165723063950937bcdee0ee56a307ca0d94f1c3162aa94a60d9835e2d281020b393c55a5d0020065693329843d39fca1239f565b5968a415a1c1e68574e7f3898e7d10acc1a10a567b257825959bc2b2350565b46d89864884f934048efe3e456430e18c69442cc4a44250274088c953dad0263da56271b589c1581c1160d855cf24392861f69395571c31614f91e61864ddb3768aad570c8d226b4fd72438e263de8fd5566caf638f556b0c58169116cd3a1165537105840e1f954cf08d9e7d531cffa3bb8fd152bceb647854a704ba109527ceee5fe96d2844994a31c82b252688c264d549b3ad883a47846bf36086bd525cb261c5415f05781a54fecbf62e453e70c583b929dc1c24fe46ab48e80061aa86b656e48f305c8211237c8de23c9996236995523cc8d62399959237c8de23c4a371609f61030ca760308a35375cd128a9468710384121a149036d9995e2409b512bbcdd62bb8aad28bceee18449c70eca1c50c0c9c65c884326ac830257383f20f6800628b9931271c9c610c9ab1271c302573866a2714e0f06e8065271ce0e001493724d8895197c05a33e8a522db89c61978d8d4decd0a1649df5467c31684a4fc738981c24678fc54bbc98614d8bb344b8bb23f14bab3c187ed1fec7fa2ea88b259b52eb2ff8cb945dc82218c4d9b2849a251fecbaa59b88c210c96921fe959a4de8d9a54d47fb1fe8baa59b92ee4ba832e24f917605a956a5898baa59b95360bc883a0ab90227cc51772ea966e1748ff65a547fb4de953645d964254d9626596956a2ea966e1fe85d25a5535b1be935a30753970dda1b94decbaa19a966d41ad06a4de89b2805537b816906b26d89be8014bab2ea906a5664e0334a8e0141ac3d655a4bab4f996964de964223b8c7e10c969240088163bc939618c967a55a94960db8386596a1363de929285a968631d8aa63828baa41a54974de964223b84325a490022058ef24e5863259e956a0fa953685a83165a183ba06e8f5d4e5c4325a4900255a937a5908ef249585364f996963baa136581965a257825a4e553e755a900a2af93954dec32e10c96924bb92ea4f98c1a10e965a1478c925a58ff23238eee84d88e22c5928a4a590ca1c6937a210816a570896a0bf960659e93f3)) (q (ReplayFast.packedGroup 6 0x182261ff88162839aca501940236c8c1a0c5816a0d9835e2aa897e185c1020b3804e07c8615388c66a6ac880a20888c25c94a3f177843238885d2408866a19683fe7678be66ac8a3e0f980d25cb97462418e7d28fc0d257695ee54587fa2418c7e3de8c1e0c28b4e31c8cba4a1929240ca10628f966d388c5de10c80d2001899e2fd8e220fb8db257695ee8508e7f3de8e6f35f8cb9267d996001460707683521818432402899e5529866177902200180d223b98622058bf635f8e6e32e919e3de984d39bc5de2fd80d21b08d7e178949632e83023de967a0829aed267d0226558005181c1da0d48432267800676785de17483fe2af986203486065a9499f2679549283c8122059741267cabe3c043ff3bd8ef26cb435307681ce0d480060ff95d60fb98490ffceb26b59a1610c9ade17780d236c8c1a2879ae10d4c1da073902219a84321749ae26b78eee7679ada177972a0348c3d076c35210c81ce03481da64e9ade006866a7749729076c35210c85de07380d20ff899e283974219a8db230680066cb8c8e0768b422e1dde26c74a0f10c9a41267c5de034801a408866a6b39d9e3258b163bc8bf635f899e5ce917a5cf499f3bc83ce034860730f985d0ffc43217780d26538ef20ff8006408866a76786065b443ff10c994e3bc85de034881618c925626796d20ff99524029d9e181cc3e65243ff0c280d23bc881618c925614d89862fd88ee18193423baa14e381994664c8a0e0ff499f14d898610c994e1778db2306995232393422d099450d4c35219a800639b83e20fb97f90d4c3525fe96d20f995790d4da9e0f48ef9076c8ea23e9ae1073c1ce0d4899e39f88ae4028f822e38b860018f1e0c080d21a885de28e8d7e0e9a03207686e90e9cf820e94b8700197fa36c8b854d1cd7e4574ebb6c886a235f8e1e4e04e7f6198e7e00182263ae8ea27084ebb6198e7e3a3800539fd866408866a5d18e7e6b385de7679b222729b2939fc66a752499f39f899e22b800610c993539fcdb6267c4326cb435325b9866502940e0d4899e25a968655a8e21267c96e6199d4e0d4c96e001866a5d183ce0f999525a195ed073c1ce0d4899e3ae843261883ea0f383e60018e7e5a195e94aec2f27cc4ebb4ae8eba2678352034934600183ce52753473ae83ea26753432848b223859d8a76652bb3ae899e0d496864ae89223bb80d219688c230095d227b87f94aec99e0f98ebb26783524ae968655280d20fc800640888c276798463ae82f220e9f314aec99e5fe83da0f7954a00186d6408843d27bc2ae31c9499267c3525a989ee001899e54596860f596d1267c3525a989ee26752b728991a927bc3525a980d2408893a4ad951627b96d20cb843a230865a0c8843276797260bc8bca5d0973e0ae8eb67d2902a1fb52b724e962527bc35227b4f2f12ba0090d4c66a00183520f88f2e4d1934261597f93cbc35219a899d0d4c3523cb92ba4ad957a615c96a55a4f2f19a96863a882265fe435319a80d20d4801a650435319a80060f59549073c3520739929248ce2200141cf3c783023cb81ce19a8c1a3a8a11a0018c8e0509da623d8b161a741cf3cb83025a981ce00183d61edd85617741cf3cb830203490226b387b65ce96d207389213cbd95a5a995163cb80061ed83d25b447b740883023868fbe034893e10e87b6325972e566890e81f595b0c0866a0018c1a1778c8e2c593f164ac352656992a19a800610c9a85656c35264a994319a8ea210c9a9964ac4325d058575b493f23ac8b225ce45e32cd93f10d4c35210c85e264a85de0c088f60348e1a18143531788006230800640885de10c9d9e0cc8c7e3ae8e7e0c183ce61898466178eee3ad883a0d44e7f034949e65345e30c080d238685e21ed800623d85de0fa843218198611edd02224f93ed178c3021788b160ce8e1a03485de3258b362c8902200188f618195ea3ac9b1d181ceee21187b653145e306e83023868fbe03485de10e843205b8e7e001902224f8c96566a07e7fe890e17886066bca03a7f18d7e329a0a539fc5de03483f223d93f26bc95ea3de8eb239f9b1d4fcc8f64fc5737008845d14ec53a167c30a1be859d579ceb60d455e325d905b07985fd3c8ca122c686a2387a22616a912d247c5362618e162c9891d177cf22177905a19a800657883ee0f897fa269825a467843a61988d206e984a3bd80d2437a16a61655e319a800657883d68469549578d5e2269825a467843a23481ba1b980d257b95d63bd90de85a95e5578e11a55e505b177866a41651eb062839d416cf221778db2416a11a001954a0f8984e001843285a954a3068c8e2c580d24d19342619986261697fa3bba1362388f7a2a98e1638290de3f1928a4a38bb606e830218089f285786be612814261493c6611505b84680060f583ee55e831652982253c8c5de03484326c598563c880064169b1a31f8c760f583ee65095e23ac91ea6c39aea2c78aa684d8f7a0dda17a5cce2364a151eb3bb80d2) (ReplayFast.packedGroup 5 0x3bd87b645d928684186222fa894610c89e231b966e62047b714e8c1e4a290ca4a1a1063bd862224f894621f86321ed88c26cc487f19a84325d947b70c58a420aa93c1188e1120ca89461fe862219a9761188c3e661f46075da83e662145df0f9988114ec932251832a57e865a30697520f9986d119c2fa0078ba50ffde76790856e79843f7064818e553432b0fd8946253832a3ac865a6e98c123009b9a6eb89ca621432b0ff8ff268b9d9e3ac83f624f894610c865a2f98c7e3fd9b626e59ba26ea830a3bd8a124438b4e0ca43ff0fd893224f89460ff9b4e3bd84321969b763048c026da8c3e6dc43ff10c8eb23de83f624f89462538e3e0ff894e2518e3e24f9b626e8887e196902275b8be630491de2849b950ffc8d284b928a4a390ca1c0902268b83fe6d68d6a6e343ff385910e6d5882281c43f719a8932251894e5d4976a3ac975e10c865a40897663048c965d68ff62c5a19d0d4c4326ec4303143970214841db24181cf3bd853a307416b07381da0d4816a10c846618183fe1778eb20fd902200183021ed88ee6cb4303034881618c925614d86220c08a0e3ba8b226c846233d3985a2c880d218843f7119860610c85de3ac80d22af8c923258bce2f98b1661883f60c08f4e188d85a613a19e61943f72c58a0e001862224683f66194a0f0348a3d181c4321778eb20348c42174830200198623c89859119c4321778eb284680d218184663068dbe2aa900a17483a60018a0e2e1cd7e81a4aab3ac860636f84663068c022f98bce10c85de2aa80064089aa232583022c5891a0fd9b226ca89ca5d143f735f80d226ea19e0fd491b0349aee2469af52aacef22838aaa2e19af52aacef22358aaa3a34dbf1198c1a30084321779b1e6c989ca5d0446710c85de147865a00184666bc88d61ed44673238b161968226001843214783fe17788161198b8723b8aab2fd80d218c8d7e4958cba26185363de93426bb44671778bf600188160349af66c888d618c8d7e2848c763c88aa6495925a499926e0c0898642ea1221c686d24888cb626b8e4e0368465181c4321778eb20348f4e2598302267800623986063238b161ed8a3f4fc8f226c849234a3870248847b70348b866cb460726780063d3830225984321778eb20e88bce306a12a06e8dbe0348eba0fa87b505ac35207681ce181816a248899f1968bce188492305a89661778432001899e2488c1a59e8c8e0c08b160fb93f257b49672598ec905ac43228f8e22))))) (ReplayFast.packedGroup 2 0x177c9460ca8f6a3549b950cac94625385de0ca960e19a8605177c62210c866a17747b7284925d177c9463fd832a58285de5d94623188853a0ca893e25188d21ed95f62cd8bea10c866a6d8974e45a80de4a28e5a1e347b714e8c1e4a290ca))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,25814925356),(2,34291155639),(3,34426681015),(5,4439156316495236758),(6,13213634720287),(25,4582425151189889678),(39,8635043204389029),(40,28641145477),(48,15833585258121),(51,45162637),(52,45154860),(53,3573019804157153415),(60,9293627408785417),(61,605581067611344493128212),(62,1921962380580056539790),(63,3500750621911618697),(65,52769415),(66,7084107420474503),(67,14657823253125),(68,3500961728144154244),(79,13766483845257),(80,23129511976),(81,6836922120737924),(84,32140284588),(87,20841568900),(88,12805221734029),(89,33609554571),(90,88108),(91,12805221734031),(101,12186470390404),(102,3500891359399975558),(103,12956659806657041),(104,3104081186079185540),(106,11839114910340),(107,25543126155),(108,14591654439565),(109,23124581002),(113,4583128694715855381),(114,6633810580958380585),(115,2310315693009824281),(116,10351841726713381),(117,6838846670840452),(118,4512334934207001),(120,6838846670838916),(123,2783833396887066),(124,3500961729889246852),(125,27824827531),(126,1125845420372546715985028),(129,2310106376978067476),(131,8810547236905101),(133,8423450695245967),(134,17625800618197),(136,4757210232670917124),(137,13217269045277),(138,17625662187672),(150,25550470809),(159,917765569384857591681156),(160,22076165223991),(161,4512334934207005),(162,13484006623171610),(163,28636441241),(168,213789),(169,12875144177811),(175,4973807084423358980),(176,219935),(177,17208107947659),(184,3665026609351700),(188,28501422229),(191,27025822361),(192,3284824958128164998),(196,14867740567176),(200,49888915),(202,13288536314414),(205,510976471268149705346116),(206,127696),(212,17478134067246),(213,40183944),(218,4511882411451966618),(226,8949636802314815),(227,1182532264664282778111108),(228,33605645470),(233,17626476696264),(235,19661703626254),(237,29039080084),(240,29046938245),(253,11976528386573),(255,3176526769723300364),(256,11056284949038618),(257,12956659001350673),(264,10277415978813956),(265,10280715588489253),(266,41759380),(267,10280715587439108),(268,249),(269,290638987776135951605304324),(270,49114783),(271,17618138128559),(272,215893),(273,32939018893),(274,7009925527627107332),(275,12392635386500),(276,9024403328290981),(277,15691170269828),(278,32927468181),(279,15692245060228),(281,1959072183070367490191),(282,16455819415183),(283,10347922430381574),(284,10351222040580135),(285,8812355686965),(286,10351222039006726),(287,219981),(289,17075369248436),(290,295099691508616512835827604612),(291,4439682498435833494),(292,12530342776463),(293,8326484338696),(294,15828877659782),(295,31320526473),(296,15829952974470),(303,4185544333147001380),(307,4185544318647553061),(310,4295601049061874729),(321,31317904009),(326,13449243308617247),(327,130776),(333,211839),(334,13288536306734),(335,21380014731),(336,10492233332577802),(337,25549422234),(338,25952075418),(339,2310107476485237277),(340,6874167114743325),(341,12805221734026),(342,16105367754923),(343,13973452838538),(344,16105367230090),(345,16105367754378),(359,5588619562386745881),(360,12806297577109),(361,32805857988),(362,189263),(363,32805857940),(371,31856872077),(372,66945695),(375,13288536338478),(376,4476740126924305),(377,16455818632364),(378,14504766134054960),(383,25543127694),(384,215863),(387,7614208122626703),(388,6777925770109284405),(389,240598826743872582915993178756),(390,3500503712831706249),(394,16035842445477),(395,12956661283052073),(396,13238136269738552),(398,34274623126),(402,13273313110945840),(405,5660817893913029149),(406,110785),(407,1108916030425909963273),(409,27017948305),(410,98969),(411,6633810580958384688),(416,5588725115503012374),(417,16378903742094),(418,8386960925989931),(419,13449243308357151),(423,2292093077306236457),(426,13217269096497),(431,6633810580958368273),(439,34426711230),(441,27019522705),(447,10281334062729737),(448,217935),(450,16862759955090),(451,196431),(452,10774259140945426),(453,605636461463447560548400),(454,222017),(455,1182577011623223661638),(456,65635994),(457,7444104811786046486),(458,1774244517161117179423),(459,17212682106551),(460,12806297577106),(461,16861284100275),(462,16654588274322),(463,16655125145234),(464,16655125669522),(469,9019451219405349),(474,20081801185813),(477,4263157708376093),(483,5912986078876307976),(493,3534680502528814912022),(494,10911423485731878),(495,10277415978813965),(496,3465109266101469241),(497,2310107472457124889),(499,193335),(500,211767),(501,11839114384521),(502,213819),(505,25549431974),(506,13081841052814),(510,28491950096),(512,6705903085032600116),(519,3465180459479367737),(527,64828052),(532,577218187782886806533142),(537,27017948308),(538,55929492),(539,21586252686378),(540,17626476148399),(549,66945726),(552,28636426900),(555,66945719),(567,6556823548625471),(572,7261954095783558),(576,1774244524733012934190),(583,14539958832102417),(584,51434266185),(585,4403020863482958982),(586,2310108438562369589),(587,1913118077396995599),(589,66945723),(592,4583130072620763672),(594,66945711),(597,28367743155),(598,130773),(601,66942623),(603,66940591),(604,34273574554),(606,8668230684855446),(609,211791),(610,1178105532474597271749768),(612,3897948306243662481),(614,1755617073034107052073),(615,50689695),(617,34274623129),(618,60140233),(622,1182883713795790499887),(625,4511002735713009295),(626,5851777874457),(633,2326959484244888596),(634,1425710002177061910),(635,2310108438557112857),(636,217969),(637,14872033172106),(638,30657319109),(639,28506688132),(640,8810965062721677),(641,16040144767620),(642,11795575534034992),(646,6450788726547080),(647,3896502100148133449),(648,521695736133447875720623723078),(649,3886938240677518021176),(650,8142461598002838),(651,6777926182828798005),(653,1626381703966952278029),(656,45656347156),(657,2347210625015013240895),(663,11792822586083336),(667,23380884744733),(668,4294018922035094158),(669,1182467938350411046417),(672,33073499286),(673,31328406153),(677,501162027251140745240074),(679,33338787473),(683,31461054090),(687,131225),(691,22829382797324),(693,8810549121996442),(695,11759150178276422),(696,11757088458443790),(697,14539958832373262),(698,9981401530911),(699,8423524124144778),(703,4263158111562269),(705,24201998485),(706,8388202044415633),(707,4511930544056857),(715,17625670871193),(719,16383071298190),(721,11547631627283976),(724,2310108298436177961),(725,8813030684325559),(732,4265295268322889),(733,13484419343478832),(734,11970670340647444),(735,2292091427099271215),(736,32935873173),(737,9023159384969784),(738,29046966420),(739,17626477194911),(740,605581067329868977434672),(741,32805046932),(742,44849454606),(744,13238136269230136),(746,17136699139222),(748,3529349439524095696975),(750,5921427532298261),(751,13975596903566),(771,28628561029),(775,26268053304887),(776,6415941483393564),(777,28367202948),(778,2861373215942148647446),(779,1182883607555484717590),(780,8315625259686417),(783,4511930544067097),(784,66936479),(787,3588920376148969138697),(788,7786519121491432474),(802,67215049),(806,67215513),(808,31862131332),(809,31319215759),(811,51216927),(813,5912387943879447048),(814,1182883750150548782136),(815,2309720447727198222),(821,8742591614003380),(823,8951010391049870),(829,4619862278976612937),(833,204661),(835,567765169637493801232900),(842,9024343484254936),(843,31865278661),(845,4259572931713063465),(847,26488166565),(848,11969020535539732),(849,17074301002407),(852,103105),(853,55929497),(854,4475784486135107734),(855,7261191864614940),(858,13238136257932825),(859,13238136261865001),(868,130809),(869,8951425934359621),(870,520199608588817691063318),(874,33347178664),(875,8739490763428382),(876,130713),(877,66940575),(878,10492439491008010),(882,31871313050),(884,16311526185131),(885,10281883818543625),(886,32132142730),(887,8812545211717803),(891,1995748864086720979598),(892,605636461462897669206064),(895,34426678943),(896,4620463863939838124),(898,4512342859353150),(899,4582425151189889551),(911,34154060974),(912,16448965138058),(913,7472512969771584),(914,221981),(916,15691842407049),(918,215881),(923,1182883750148397366328),(930,64828040),(933,12004196973291532),(934,4620671115022919859),(936,24606225041),(940,54345361),(943,17693037657743),(944,12185801661065),(945,11267803901882409),(946,130750),(951,12804945900557),(954,13449243307573807),(963,25144671886),(964,17626477223095),(968,4511925306425903),(971,4185540056966254117),(973,13766475698716),(975,4620072972762512431),(977,3609647487111168052),(978,13484419343478825),(979,25144671889),(980,153381),(982,17208100067972),(983,4512343262002190),(986,127681),(987,12390349482628),(988,17626473540277),(989,5588936221332884502),(993,131273),(994,28628559496),(996,34290891963),(998,8847113526539938),(1001,27295045803),(1008,31452124827),(1009,605636479969877387927057),(1010,13449243308649534),(1011,13449243308645438),(1012,13449243307596862),(1013,13449173369910831),(1015,25683388053),(1016,8738255421866553),(1018,34426707134),(1019,8989227815886503),(1025,66974446),(1027,16860746438821),(1033,106689),(1034,16861283575442),(1035,10351428197436934),(1037,17144231353048),(1038,7588219999861902358),(1039,7516303143849202714),(1040,3283766948358286364),(1041,7444245549811274778),(1042,4638122701690072238),(1043,5390323470734230562),(1044,3479087575113048270856),(1045,193345),(1046,13080230441617),(1049,207625),(1050,13280055160880),(1051,6343648593867292),(1052,217873),(1053,30646815381),(1054,204565),(1055,16237696440345),(1056,32928516757),(1057,204601),(1058,199475),(1060,208745),(1063,211771),(1064,14179604701327),(1065,2783832318948374),(1066,213805),(1067,213813),(1069,201509),(1070,213837),(1074,215929),(1076,217933),(1078,31316855437),(1079,4512342859349006),(1081,6767926818665001),(1082,3470297994296360725033),(1084,25809665553),(1086,33330098216),(1088,1985390081178635332),(1089,29046936197),(1090,1071859813390821894156),(1091,44862053961),(1092,13081309175465),(1093,8949357888204312),(1094,26268053302831),(1095,30654171797),(1097,3824198903642761244),(1098,13353363518015),(1099,22967090191942),(1101,34426711278),(1102,8812363819593),(1103,22831403409420),(1104,10947106513543),(1106,31327619716),(1107,66942647),(1111,1182467938349742845999),(1112,171841),(1113,5263726725977360900),(1114,13449243308358715),(1115,22967090191886),(1116,14872047855748),(1117,6777925770106138137),(1120,1018521121182705796004482073),(1121,28506688137),(1124,11757088458445326),(1126,12389946037892),(1127,25140474510),(1128,67218128),(1131,27831131807),(1132,13449243308651087),(1134,26268053304879),(1135,7049264363806857),(1137,17626476148383),(1139,7047339143139972),(1140,7050432593597062),(1141,7587727005259696136),(1142,605636479971939107771462),(1143,605636479688952568639001),(1144,1182775522676794748948),(1145,7364480334635657),(1146,9998687764228113),(1147,2143431396337335214212),(1148,32140282028),(1149,29032788616),(1150,1995009075275844591177),(1151,7155734524663464994),(1152,3898476965178192529),(1153,14868013200017),(1154,17626477228782),(1155,22722979985),(1157,10281059184822788),(1158,13238136257932841),(1160,44857597513),(1161,28506688141),(1163,3405734601147296021516),(1165,7444245549811277338),(1166,23129522737),(1167,2310106650244045329),(1168,6344751189086233),(1169,29039080072),(1170,6039335844072684591),(1171,10774465702553106),(1172,32939020485),(1176,310057506400483478959845398),(1178,14872047858324),(1180,6777926182836940856),(1181,21379972623),(1182,3884916226693771063833),(1183,5122857435273638932),(1184,196429),(1197,3093728245508007301688),(1198,4619157495250710548),(1210,1182883750150541963289),(1211,7444458927820415055),(1219,34145666705),(1232,13463399520575049),(1233,605580381760245430251567),(1237,14680279575991322),(1238,1182883746090051201562),(1243,267894034031174318959133753372),(1244,6344752280928825),(1246,20080727443981),(1253,5660817893910927901),(1263,4088820295307788),(1265,1021962346228863578485392),(1273,21381067406),(1274,4257778537478040204),(1275,34409627278),(1276,4476741068554799),(1277,13449243307570735),(1278,605581067329867901857840),(1279,13449243307572271),(1318,1182775521026579378708),(1321,27022144150),(1323,1182775521026580179476),(1329,13449173780693566),(1331,4757809466238569476),(1357,49901219),(1369,7363439859087376),(1370,13357122403993),(1382,17486880005263),(1385,1948797853168603668),(1392,11272141685420080),(1393,3771846210603000457),(1395,6903991436094233117),(1399,2365367516513478930956),(1400,17546996429457),(1401,293118156122486530642291732),(1409,7611458537465989),(1424,17208107955871),(1430,7570571694612),(1435,6128138514196347417),(1438,25144671897),(1441,24607800977),(1444,9024343200059023),(1445,13213632856607),(1448,917894696594267584400516),(1471,7047339142091398),(1474,6415121025106489),(1480,10464699625485),(1484,6903813594524716570),(1485,15692245060235),(1545,2310319753499799065),(1549,32928516740),(1552,17061789063693),(1556,5588940276184672790),(1557,6838367380127385),(1580,17208106637453),(1594,28097992845),(1604,8951423499038292),(1615,78465),(1666,8949356814462480),(1667,4584395751702164532),(1668,7332601490144943),(1670,8950049109503552),(1671,1071571583011455788052),(1672,4261370867766303),(1674,8812201619567754),(1675,67211921),(1681,17482433740304),(1682,9024756340327071),(1693,7472853358531156),(1704,13286388870289),(1709,14587878456861),(1710,4583130487890435668),(1711,17479206497820),(1712,14595412521561),(1713,14587878455833),(1715,67214993),(1716,1806290557573987767709214),(1721,2310319747458951702),(1726,17075375286452),(1727,7515246648865339925),(1728,251891841387050180646832157),(1729,7259957204163206),(1730,1182883750152165175352),(1776,4474338760936452153),(1812,8599858832289938),(1849,8599858832303768),(1850,1182883749944928280076),(1851,51438722633),(1887,14821433013735992),(1891,11759150581194310),(1892,8313700577473049),(1894,26267917808238),(1895,131285),(1896,19522378806292),(1898,1792384318899919327876),(1899,55390868),(1900,28506688149),(1901,8319482680629321),(1902,28662069212180),(1903,16448965138603),(1905,2364612322456078679085),(1906,8739563109429905),(1907,17073763371081),(1909,13770099577372),(1910,61180553),(1911,10774465837557287),(1912,4512337623284791),(1913,14252095642735),(1915,65383108),(1916,6886012574018337839),(1918,6766277557256208),(1961,10351222039006729),(1966,2346201817042747686455),(2013,6768202503454263),(2020,64072388),(2023,7048438648984080),(2024,3807594978576247954),(2027,7587727005261271560),(2055,3465321331036290591),(2077,2346201818696310095414),(2078,4582422533382356509),(2080,2190125986596186529860),(2083,15969947570841),(2086,3826102573792002078),(2088,17073763356869),(2090,8212346883627145),(2091,5279627789579062276),(2092,109264),(2093,6063270977096205),(2095,3356741605425482884),(2096,16173281397397),(2097,2253678528049456635916),(2098,8210145443139237),(2101,31865277069),(2104,11056284949046301),(2105,17626474054331),(2106,27836125838),(2107,14680279575993882),(2109,33065617046),(2111,11687544483514380),(2112,174877),(2113,213845),(2115,17068634160657),(2116,109249),(2117,4474618582875257880),(2118,103057),(2119,8739494385734168),(2120,217929),(2121,3897947000169374865),(2125,26267917517371),(2126,55937172),(2127,199463),(2132,12956662095715888),(2133,26486067365),(2134,1876493623988087321),(2135,24607800974),(2136,8949346196026908),(2137,16108462350986),(2138,106185),(2140,11267803901882413),(2142,1182883712145319038011),(2144,25144671894),(2147,55675557),(2148,33074284182),(2149,28506688165),(2150,8949621073919516),(2151,2310319750283825723),(2152,52529829),(2153,66942639),(2157,10257621625417),(2158,5660817893910927898),(2159,32928518309),(2160,29175148210),(2162,2292091427099270673),(2163,16241455553041),(2164,28640880772),(2165,14664137263765),(2166,605581067329868975599664),(2167,3825607232395179032),(2168,14595424346281),(2171,3429292609877126290),(2172,5516420955713332775),(2173,13453572771213883),(2176,33347178691),(2177,26488164517),(2178,8953901983034518),(2179,1182775238726169170477),(2180,22967090978895),(2184,1173551304082955990554),(2185,12956661290930736),(2186,6777925769841639991),(2187,3609647899428028474),(2188,55942801),(2193,64072340),(2195,6777925770106143287),(2196,1117976814518756217412),(2197,27702154890),(2198,13238136269204009),(2199,1182883713795790498335),(2200,1182883711112241246253),(2202,1774172394703680467472),(2207,6415945658827321),(2208,7261744984531480),(2211,55939729),(2212,14785006177913870),(2214,605581066835980888338454),(2215,44891414089),(2216,6132545448337944),(2218,7047336046114840),(2219,3500503231390880388),(2220,605580814634194384466454),(2221,1968078747561822850180),(2222,40177685),(2223,29761580839956)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32428,get4 s32428 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32428 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69ce323fd8551010d33a0e48f1e0a380e24e78a5e2a593a62a792ae062802e01081a62da8ce60128cda19a89364c182ee38c85e92a5d65a0ac866a4c14a5f3818a5e38593b9297d016839439748891a642e8c762a98c7a278965a4d583962b24a570f59361258c9623e448733858ffe3f447c70639eb117ac2b278a439310c839114ccefe21c43930e480e25238c1a14c93b60c5843a269a20914cd38e0f58cae53043930a383924e3932e2a794de27282ea53e43934bd839217a932d0e4d2f60e4a10e4ed4393038948e010803a467967a08440e30a3843214c80e20e493b61749506385866a408865a767932e30494fa0d094dd17ac3e64e345673de91b114cc0e20a3856619a8ff27678ff63fc885e14c93323e18a55159c0e200b804a010803a159866a17a82ea44945eb0a380e2159866a17a802e339804a33687c638c8a5e0bb94fe4088e167d182ae2309441297c0e224cc66a0ba47c7038885e14c45eb0ba9329159c0e210c85ea00b8b6a01285660bb80e210c885e0a38ce6336902214c8e32354855388087c60ac933284785511f1df3e7d18d7e38594e517ad02235489d288093767758cf5159c66a038453317485310e4ccae038c4320e48a9e1598392038828e17a87c60dd8a5e2a58db224c4a9731ea2224bf4a5f0fb87c74a787c60fc93011f1cb261b0900236c939a238891e385922a1af8e864cf8d7282345eb15980e20a387c64e1929e1b090022749f920ba8ee236c93524e6882e238891e17a47c703887c6253c3ee1fe49330fa92991f1c39230189d21698fae767456710c80e20e4938e2a7856519fcffe2534553385a0a50e4c432038828e1548db219f9002880885e31e802e012804200e8f8240283922e387c64dd9dd64c090422849d66218c30a8ac47c740290020faa11e4c4881681a42eb274802e012a13a7e48ee20ba467f19f938d154c0e210c828e15494de541866f3ff9cee25345530388432880828e2768b5e1f18c6a0db88623dea1363bb8e164a1928a4a390ca27c866e4dd855231e89d23eb9f9224c48634e688622af83ea4cc48635398d7e2fd828e2c8939a2748fae7e494fe31c94e62848d966c047c740087c65398d7e3e7939a274802e0128abe4cc8fa27e494fe0bb82b27cf47c784d8eee385928a4a390ca27c866e4dd8f9e154cabe154466f40086322688b2219b46db07993e519fc3ea4cb45670fb92f5154c3ea4c8452f236a1b9038c52e36c80e22aa92d914bc0e229792d9038c52e10c855240293d253089d200b8cda333803a2af9a2e767931e5288da604e8e4636280e277a455310c94c25348ff60a3843253094d21548eee3de852e1599dca0c58c1a528a20a2848b1a2a996864768e2650745670a3843253094d214b93d200b8ce63368cce00e931e2a78d9e38c8d8238594a204e80e278045534e8801a4e8936a3fc8abe154452f10c8ab24b6852e4c794c23068ea22af8ff200693a20c58db2882452f2ac92da10c94c2217852e4e8801a3fd94d214ccf820e4452f10c94c214b945a208830a3bc885e2e98bfe2ac92da0a38c7a33980421b6a2025288a1214c85660798a962189d5249845330a38ab24b684325308bfe2e9852e51688221b694a2284a2020c28c7a14c941e07986d22a5867e11887c6218cff24fb47c7208830a3bc8bfe49887c674c88627574a9723489765348f7a3fd8cb914cd4c25168ef20a38ce6336803a17684a238e85311b6c4322a745333878c7a88094a27fd9fc27588a122c8860a40ea29114bcba62ac92da1298432530885e0a38ce60108cda3508a3a2c8a2023939686507856638e8e1e7fda09214a853214b80061b6a02e2a59ee20999e020d3a065393d3a20c189ea507896e5348e233fd801936fe13a4209f9127ac37a27a4d4352884322ac8a9e4b64ba72ac92da10c94c235f8a9e5284ab32978db22aad31e0f99369297c28e10c94c25348e163de9d9a4a18ce63368e320878c7a00b80424da83760698aa60628c7673f903d19dc6760844a574e694fe27294e528fc3e24a74a0f2038ec5253c8e218843432788bf259692220d08a5d24ccaa64d594d9188cf7a3858fcd121c3ea4ce428f12194b20a386224c947233e38605188c3ea4df428f4df86224df8c1a0c5a1921c8945e3c194ee0a394ea2fb8b4e36c94f612194b210e948284d928684182a23de8c7e31c837640f83b6246c2aa21fcd422ac839d0a3cdb253d8c1a0c5a1921c8945e3c194ee12194b210e948284d928a3fe828e82c937e50f8b1620b8a260fb94d62a792e51c8cdb230683161e98432882462312194b20f593ad181c3861c844871218f8e19a93261c8937e0e183ce4eb448712188c250f4487121a11253a44870128cee1d1873e10c87462da848653b8eb600b804a333937e0be82ba7c59f2e1d288c61179ef1177de42798857e7a6453b72a8e1e6e2432b025879211342470918a5603c41cf35488d214e832a25389466e685de3fd893e6d5866a5d681ce2309b39) (ReplayFast.packedGroup 6 0x8358a8673c9ce201a80ae08d80ea0398a3a0d28b8274240130008b622d980121e987ae74788821d040130af9cf210981d274a8076430906642c908a84f800212b846210684b2144801273880ae7a9846e3539d3e02d9d0217c9d1a26c85be1ba821e09d80b102ddce274a80b6085844674642177388c5e1a4850e09382162bd8e3e25c824256c424f7389d2a2f48bc274b8a92293824a56f40b7087825e02cc0ea2939d2d004c5121429d1a00485f202d8256740401311c846e32c801202c87127409d1e1058cd902dcbd62f685f217d9d0274f80b63369b062bda0f674b824e4b24513176847211b8d4e02c9d3e19e9d01142c9b216f826e14286e2176864e11c8d4e74f44b31188bd62f69d36352902e7a9847202c9ce21769d02336825683d93ca144844726c82cb16f86e90afc4260749d2a01d90be341907a42c908a84f800212b84460b29d4212c9d1e1879d0a0d1839a0af461f01f879a30945ef0cc8f1e21542cb1188bd62f682ca74285ee1fc9d1e1eb924e3a49dde004885e11e846e35385da74f880275189b641245ef2d88b66220877e1cf42cb0d1839a2db82c912ccb622d988821e0873d111c4260749d2a01d90c241984ae1879ce1074d0c642490c241984ae2d68b661119cf201a85ee2429ce202b823612c80e60749d09242cb5a2a19d36352890a74b8c9e28e8d8e39c8e663ca9d4674e8faa7504c9f2d689fd242cb5a29f89fd1ecca7e461461f02b94cd17bc0860269ce274280ae08d84b1111d0c642490c241984ae2d680921119d2e17b9d362a18a067388a3a01780ae0d380ed111c0922d6914a74d844627f8d4a7508a3a3ca8d8d17bcb5a8358e6674e442712b8b5a2f085ee459842601d806a15a9d2a73ca0d674e858a74698ea323400300085ef3428d1274e80533ed9d41000c002435908643390b62f58bda11887f61589d261ec84ae2d68b66459805201b9d0a265884e074c3320bb40032f58bda11887f61589d261ec84ae2d681d242290b2000902e11e9d36327916601d805e74a8a86738400312b8b5a00080ae45992167388d1674d8a8674a45631d1874a2559d1d074dd260749d3e1ec84ae3178c5a3158bc224284727a985da17b861e7389d1a74082621588216323490b74987b22f58bda11887f612b8c5e3168c5632c8ce6747871287c801211b85ee24388da2429d1a33b89be3f9856266b4cef3178bda0ef9999339cbd62f684621fd8b622d9874222d8739336c07a2d78b66056a2ad333cbc231a44b312c805e1d7834a82b916532fcc4e417457332f858616385727db4cbf32b9e4a15b9e6932bc5761629e39116e1a211685a5301c84220599152becbd22be8c69274cd1e3b945c38319e790ffc3fe1709f7215c9f65170c58615e9fc900ec5c21ba402f3018042274802e00e8432147900a36c942a85a8c020e98c964c294225098b4235f89e24af81360379de930bc9e27aa4c071a192be301930a0f99349301cc0619a941d301c6864af83ee4d24bf32fc941e1a992d92fcc6a21b092bd19dc15a0978af60318675240c8de240478f2ca878d2a7d0022a74a5f3fd8a5d279ca1227942230158221159cff61594bdf3fd91b1035c1020354ba726396952e2cbf259b4b573ff8ee91f0cb661f047273e587251a1d30e010417b05ea255157c17a157448b1a184892d4cc7e30b4ab322c927d1c5cff61c54aab3fd8df1287cff6287478f2fb878d03dcbee03d4a9f2108b51081cbee0814a973fda179297cb1e8674a572c78cbd279cbea2794a3f2fd90e9067cb3206744072cc8405072d00207249333fd8f5d1f0cbda7e8472f31b95a51c9cf0a2d5448f3c5848d189d3721f044cf23ea01d043c31604381d512fc07a06a44bb3e5872d12dc34a03b44ab12d84aa12f84ba1319f7912dc4b613384ca1359fb112ddf527d384e27d544ab12a84b63cb456331a8bda0ef45533318022158439340889c10bac2ea16285927959e861899e0d0bac2ea7eda0361899ed90bac58679685f67af428f0a383920ba80d27d785f67e943937d39f821899ecd0bac58e78d85f6793428f7df9f5a17c9ed1069c32e87b404b64f8019010c04201281a60a38cae4da428f010839232b83d25348e224b641a701083920f5898e5a58a3d012c04a3398cda869851e4028e3a038cbca44d404b038804a51c8a56010404b32b80430e48f1e038828e00b8ce60128cda01085521c9936229794920ba94860bb89323e181a524cc55203887264c593624088931297d3624c585d224cc3ea51c47271c88041154c0420e48f1e0c5872624c8c1a154493301089a61c9c042306851e038949233683923c78316306a19233b8f1a19a94723238b164d8872651e93f250583ee5a192d11e7d1aa4a293411c9d36284683ee4b4463b3bc830a1c945eb169879e2e2455310ea209121d1c62f78639010c0424e8839240084864ee933a01093a20e4828e0fa83ee4c192ae306a11a28793a5121c0424e8848636c9305010c04224c93b1)) (q (ReplayFast.packedGroup 6 0x738800274480624209d0a01684a613a85027459d2274d80ae352806e74a8a5212d905e84f847a1e987ae4039d1d01bc0ae0009d124209d0a0168b5a8658d3e28e87461e284b632f9d1d018c05e0009d122d68bd62f09d42029806e12984ea1409d167489d363d88cfa3caa18e74d8d4a73880ae0009d122f48bc274a8a9a0188a523639212487a13e419847a03b88061eb9bfa1e19d1d01bc00274480967509ce22f48bd62f0a1561159d2a7488d2674d8f622a68f2a139806d029dd220179ce2742805a0009d122d68bda2f0834a0d880a612984ea1409d1674d80ae3528cfa3ca865e74aa19628e8435029c05e738834a0009d123168c562d68bd22f5a15674a8b6e5c684c21399d1674da0ca32986463fb9d3e2c497f238597e1022cd3201dc0b274a405f0009d1213f805e0ca80027448b5a16d85ba863824d017c00274485b27429d220009d1202084fe2d68bd62f08e52141a15634e9d3674a9d423d88b6e3ca9a8a1319d1676b805d000c002748406b2d68159017cb5e2d9840e02f804e3178c563b08132098817d004ce1e72a40030009d163178c5a2d68b662f58bda004805e01a85be01d877e0229d1e06582ee0298fee18f9d261fb88a60f287aa0e2a07626f8abd029c0762d68b6601a808a0bb805e16f8196004879a750877e3178c5a2f58bda02988aa26f89b20ee9d462cb9d263f987ee3c98a45029c06a01d808a01785be2d68b660bb86ea2f68bc209b836501dc06a0178bc201d827632340770009d16017806a76b9d0a0d18ec273880760b28bc226f8c9101dcc5e2f6864218f9d020ee9d2608b89960ea950e1b596e501ac05e00480b62f68bc273c806a01d9ce213480a674d921643090660319d0a0d8834a73c82227409d0a0e6823609180aa54240c774d9ce22f58bda2f0879a7508f623ca80c6740836608d834e091953a02ac26a74b40a701d9ce21349cf201a805e00480b60009d163299d0202a814a02980c70d38221029c3fa417906242d842e3758caa750844a1e0879a7478292742407701780120009d162d68bd62f68bc202f84f201d84d674d8d622a1849e126863e1fb8782093903635140770178002745801213c80be1038c5e3158b5e2d980761e6807e01380a6329817d029dd422f58bc274d8f623ca90f901ddcf27429dae0e68bb9017c0b60009d1674684ca268805e73c858608f87be42d90fe1b185da01d80ea74d8e6a39d8e5639e9d3a7519d3e74b8d6611a8dc67408e3617e8fda74940777469cf2161823e13289a202d87be42d90fe1b185da430906642f908601a80027459ce20d380c621380e635887a602984a1017dd1a26884ca0048b5a2f48bda2f0807673883660d38242017970e22f81421629d3a83580f274a9d362a68a525c4405f738805e74684ca02d841a14880f274e86fe16290c204a906602980e503cc0027458d6201780b62d6a0d63469d2a345842e42f90c2421906621680f23c79dcd04ac4ca106842242f90b642190fe21386c61e985da0c0407774689a213280120009d1610380be3369d0208c807604a84fa74d8e6a39d9d3a3ec9d4504acb5e2d9814222f819a56e40777468002745840e2d780be01e84ca00480b61068b622d6856a1629d3a8359d2a01d8d1610b90be421812a3588d1a0748cf22a28dc674b8e5e74f412b74689a274d812a04e833276b885a1e68f2a750413b01e8bd22f0813a04c82722a3412b085824a04a80cd092c07a2f091ee09c8c8d085c12203341d302f8d6213e849e346813a36987a617b415b28e8a524899d2903acd627469cf2161841a2d684fa2a1814274a85d63468da22a28aba74b40c774d9d1a73c841a2d69ce2148823a82d80f21758a3a2948d2e74a406f2949a79004c21674283460859dae0009d1601b9ce202f821674280b62d88b5a2d98bd62f6978203184f23b0970673c84d674d8d622a1849e1269d2a18f8b6e1fb9d42004873d031c0b60009d1601b9ce274684ca5c184fa74d80c63ed809339a9d3901bc21674280b60009d162d68bda2f080da134834a0d897065e0806e750876a2db90c274a906603184f6746809273c823a03c8a3a87840932d68092281914a28e9d2e09280f1031dd422f58bc274d8f623ca978501bc0b62f082162f680da0d89d0a0d284d25c1806e0009d161068fb674e86fe430906603a9cf20319d0202a822e03940c774e80da1038c5a3158b5e2d98bd22f080c6056804e0249d2a2ad9d2e19d8de60748ca674d8a9a2949779074cb622d78b5a148898a27440eb02d84d23ed9d3a1bf90c24198216742834a0009d16106818216482220749d021758ca674d8e6203a424f74a80b273c42172d682f22f68bc22d982fa01f8365074c0d203acfae75140b71d1875e1d89d0a75080ea73c8b661c280b674a40eb0228c2502dcfb602ccac274e40133eb9d4622e8fb6034859274e4003118800200487461d285621f08882747401312b8b5a10990c241980123458d0a3448d0274a9d3a7509d36) (ReplayFast.packedGroup 6 0x10c8f865ab989e45d98950b0c28e015834a05b88c260089120de8f7a408821641a81621b589c224e988a14692864a487da0b088760eb87ae06e9fba19ca03a385989a2cf98962ca8b42809428f015834a05b88c26008912408986a14a828e1a582167f6428f23089b27fc82173fd8432627416360095520f6866a5ab405740888b223188c20d8894a08882ea61a8392252889622b80560858dd276f816215583363348032128828d0e4c34a230836225282ea61a852a22b988a0888432627866a5ab88221a59fc90bac3620ba88c205b824e19a96d90bac34a0dd824e22588d225288ae05b9022230866a3e18c96038974a5db977a2c58e060c38d9a5df9ace03c428f0ba828d0d8c8c2628824e19a97890d6c2ba31c8e9629b41e307c81e10a7ceb603d41a712081a50a4c31e444848287b87f60a7883d03cc66a03c41332ca89e22b3405f844866a1968f8632581325df974a2f9977a2c58df6252805d093c16e23083ce0f990228448f86560998a6609ace0a4416f0d288b223188c2174866a10c816e073894626c852a068865a3008bce0bc81761a59efa0d19fc905bc16e0e441a35ab978a5d297860dd8eee3fd828905bc43219a834a22c88c623089be0938692174865a30093ee32582f205b826a0688c962c58f865e2974a5de97860bdc90e2df41a30d681a262883e658b41a314a890e06882f50d6d86a0f995f1093c9be1a4832217488b223188c21b586ce0d681a61968f864fb8c962f38be636a813e08286522c583be319845209384da0d8978a385977d0d8c3620f9988a628989e6268f3620687150d8d62a58b96227e7884a1c5435b26f86424fb41a30d19fdd01ec07a12f81a108cc57208c43530dd828905dc55605b81760ee428b3de852a243828a4fd434b22c88c20d2997a1749bda10c9bd63bb90223e19bca1968c026f4866a5dc9a0e30f434b23088b262383ce19a9771027cd3e02785a50cdc55a1558cc65cd423308c832b0ca859228d432b78f857e797414f0b285767bb405305380524de43033098c6903bc75603b9ef50bdc52a2439efd020c08211342ef15f9f0d0b2df027be858a7b9405f2a98a1235f82ca31b805d0b2dbd22a59c0d0afcaa61cb4293272998509dcdf673a426f0088f6e68a40e30388c91098c1c22e6424f490970508fcefe1b7423b428846506acea2306824610c8c921968db28468c8e3fc81aa2d0823a006823d092ca1e6594247048824330691f508fd9626598a1e65c423b0d49b626e59de26e842370c5835908cc5727df9fd615e9e81088c9b22254217252893615641d33f08ad506ac8de24081aa23f891666c41ab1ca9999066c19a06a9f6a1609e4506ac59215f9e65066dea27e6857a7fb419717785821649f6505fc16606d415b209869a26b414b7e4911e8914143050970e5c2971d050c142693882269b4143204970a694413b2d08b0903cc0f25b641333da978504acc02714401f06a801e6c140f30f383d254740ef7e5874e7e140eb76782f1039c2ba0ab97c5008c02246640c70f9963502dddfa0f980b30f496e502bd9d602ac3d259c40a730280723b68f55024c08a606408f0ad98dd022c83a0ad8eb67cb4077387a04901ccd2234785a501bc3e2554406b0fa96d9018c3de5b2405f2788335016c9fe15489f9015c66205b40533d48db9000cb5a0009d1201480561418a8617185ca09340570009d12014805a750806202a9d2a74d805e7468b5a2f58bc27488f621388f2a015806a1e49d0a2db87fa6a281220d197ed015c002744805673c80aa022406b0009d12014805673c80aa74a808211785ca02c405b2d88b5a2f58bc234e879601640630159cf2017823e746405b3b98fae3d940570009d12014805e746840a3369d0201b82320009d12014808217198367509d3602a9d2a33f8b5a1d187921de9d227429d1e3ca8b6e01c8e921fe8d0e09c8a4a74b40537489ce20009d122f68bc20189d0a0d8834a0159d36016805273c808e17180a601a98365de87667504053016805674d8002744805e746805234f85ca0244053738805a0159d360009d120189d0a0d28bc22f683622f49d2a2a68a522b0977a74e8766014405b0159d3673880027448062742834a2f08bda0d88b5a2f587967508f623ca80ae5fb405773880027448062742834a2f08bda0d8805e74684de2d6805a73c805613b971a01d879675080af2dba18e74a407773c8002744862a88185ca01d40632d68b662f68bc20258792018405774580ae015805e746823a137834a039905e02d80c6747874e31340c72d88b662f58bda1cf897a1ce40b70179d1a137800274487461de8c4e747405b0009d123499ce20179d1a1378bd62f68bc202385c6436845e41d84ee1d1877a742836274587f2747805a0d28c4e02b87ae41791325ca80e61ab884d02ac0027448b5a863406f0179d1a0009d12173806e74e40a72d68bd22f0a18e2a6406f39a9d35018c3660bd405f0009d1216c8002744806286f805e))) (q (q (ReplayFast.packedGroup 6 0x73849a72c8eee3fd843e6e0847e1fe83d267484b24ff849e4a39c961c0a16a0989ca112cc8d2243825a718447f306a11a3239c962d08a1e728443f0ec8c1a073849a72c8ff652e94b610f99d259e8c8e7188b160dd84b270b8c1e0a1928a6f990ca11f93c631d9a6a0be921a728a16a72544b352e94b6615443f073849a72c8ff610f449b36c83b110fc01a6ad43b30ec84b210f97ee40088163bc849a5d888e612d97f2446928a0fb90ca1fe863284697d512dd7621a8900240289ae45690ca18c8f865f5449b5fb83d65bc881631097f212697b23d3894d12cc3b210f979a5fb83d65bc8db65fc83ee1fea11a3ac96865f597e25d884af2c893f1126e1364a290ca3bb900218c83ee5f5a11a1fe44530828bbe83a443f0fa83b307397c672b849a3fc8ff672c83b2121843d0ecc1ce72b849a3fd9cb23fc845270b97c66b18f8272b88223bc830a2ff9a2e72583a635f843e3ac851e3b28c420389ca22f08bce2349b823818c7a284853e4888e4237691aa31a860240e83b21f29d061829d31128c8ca05a449b07384525f19ac672b9c2e3bc830a2ff849a72c83ce674a11a3ac9c962d49ca1126dcae3bc8bfe4029a2e72583a635f91762ca9d6a7599256825863a2d08a1272844530739cae5f184523fd9cb236d843d114c49a07384525f1449b0739cae5f18bfe71883e60f387fa6748eb25a1a11a7289b827258d7e2c88db672c879e49e89b90becf7a31f82f911fceb28469ca22979c9511bcb1e45b445f31e8ef22088d7e2c886322849256218898676344530f38451115ca1212841cf19a81cd111cd821a743bf0aa91e90bdc19237d852a1a5859643b90f6427847e44f845d073c1ce0ef85d2642899e40884326328f8664198ee29798fa3ac84fa0bd87f90efc1ce606849a40881ce5b1981a0c19a2e6b38f6a63b98fa64183be22c98c90efc9ea297987e25299090cfcdf605a41cf22c81cd07bdaba3858e1a6e741cf07b8432174833e07384b672241cf0cf81ee17484324088f8611184ae6b185d210c8eb21158aa631e865a2f39aa238f83764098b164088c7611b83be3de8e1648891a61c0903e4a38bae73f8fd609781cd0efcaa66eb8e1e48891a642e8ad237d83bd11bc1920efc8c603441ef07b90220ef84ee5bc43bf07b83be6b1445712c9cd1111dcca3fd9cc50efd0226b384d107bc446132833e0ef96f207b843212b43bf6b184ca4088f6a68b845613883bd115c65a2f2902268b8f6a2b688ae225894a03888d21358e0648891aa18083ce13099fa3bc859e23084550cfd02213785d219684324098f862f98b1611b97b27229c8671b8eee6b18eb271e8d7e1e78b524328e5a2d1833e18c446f4098b164088f8610c85d213d97d65fc97ee29797e23ac87fa13e846e5d844fb251820a4fb44f70dd8c766b1865a2f390223e184321748eb26a88e3e13d9cba7359cd26e78d7e2438f3e609893e71144f74098b164088c7a2a984f63de8e1675b903e46992862ec44f72a990262c590223e184326eb9cca7378e1e2848d7e1c78df613ac8c605a44df13284464088c7613796f213a84ef5f89ace12644eb3208aa62c781ee5fc8f7a3858392139d2864a3903e1c0a21107bc8ae225894a5e688d207b9761137dac64088f6a68b9ace13784d2138c3ce67e8a5e67844df4089ace134902268b8f6a0ef80e222b88962528e0623484d648891aa43283ce1308d6a67e44d76789b920c190a5134c3ce67b44cb0dc837666f44c737d9e99130c3ce66941cf07393ed12bc4ae5fb44b73fd9c8512ccff673544af3fd97f111edfae1e7445711e8455126c49a1fe44a757391b9128c6a629d42f7642987e1a9990663b987e2cd82f5127cb36872449b0f683d25b1447b6ef9bf67009b420c389e911cdad2669446f243a1c90f1c32207c83c511ac80a1be86561a0886e1ee8c463df8bb624b8ae1119ccea01344573e08455117c8fe4e544576929989114c43a674444f23b88f66d7444b0828041111d9be0f397b110fc3ce67444370cb893e3c187f62ea854a0df83c640788c2270902a5a4442f75f879d109cb224d1442300687f9105cf4a45a43fb04891f50f0c82626b43bf0f399fd005c7de1f880150ebe1a217a43ab01c81490e6d1da30e91dd0e4c912188436305e8c690d2cdf634d433731f8f7a31d82fb1598aa65cc8a9508dcc1a08d42eb0328bd231a8afa23c40e71ce87322558e9e590408f039808e5ae41970659fe6177857a7e342c32d683c23d6428f27589da2c08041058c8c20589845093e1de5ea42171f3859d068ceb6642416f31ea0ed053c14e7ba40472d68c6900ac02a01182f903cc2ba29b805f8409da1015c162093816e23080f223088b2408834a0158162093866a06885da6b3805d068cfbe10c81a1058c34a0158f7a05b902223098020de89120a3852621e87da4a1821646e8c1e61a988a10f86d6058428f0b086920a380560d2816e23098022448f7a4088216771893a6228ef6146928a432866a) (ReplayFast.packedGroup 6 0x46e8a324a58a821c68e8a056810243e449b1268ea213245570c7855325a83c50cecaa60ce450367c8a1267944e310c83d668044bb76787f912ac466857449356d828656b448f3a9877111fc6c21a8960d11cc4ba254848e3e6836a33c433b2c6919109fc61a09f40a777b8ed2406833a3c1832e2a080a629a8149119c2d20b781f1103c8ee7784397389892277c41eb0c5853e0e18f8e07a914231a84662ab41ab06a847e10c83ea3ff8ff22af97f50a0c3ea11c42470fa824506ac43215c839612485b210382820ae83d60fb8c7206a959e582965e126831646e83763de92864a587da841871a21d815a26b90fa1d494a62de8bea59f41ab124840e30683960f5857210c81aa65b99c2113843e67c41ab103828215c84320e584920ae847e8468eb216c8c1a06a84aa48190fa20989ae454915614da1062909c7246e9b9512ac98e01981ba140449310383960a087460fb857210c847e2da849212a92f24bd965e0a1985659144ab1a18029103c3960a083d60fb83ea15c843254e96f65ed8eb20dd8f7a23882865f9979e5a184e25d943970a083d60fb857210c84aa0e5959e582843a14296450e5c28215c84320e584aa30682ba1d183d6103919e06e843a3ac855284685031409c4a1429ba1140ce1659690de3bd9c3d12ac39659e849310c83d60fb959e30682821d18572103e11a3238b4216443970f583ee0fa857210c85b90a0c3d60fb83ea15c84320a0962a5129446663978615e8eb23069c066d18e260c5835e0aa965a1b99bf90a0c3d60fb857210c8c7226388b61728c1a3238b160a085b20e592f24bd959e582849a597831638691ba0dd8f7a4a1928e0a887da27c887a4e58e8214995ea37a835e0aa93c60e786ee06093e90e5c43215c828216c85ca3068c8e0f5847e2d0a11a0e5996e670844e67c43971a18c1a26383fa43e84ca36a8396491899209e840e10284a90e5cc1a0fe897e0198322077826609a8492155840a26642831728c1a32383d60fb857210c83964bc92f6567965e61588e259182824f190f90e5c5ca3068c8e2c583d615c84322d0a11a0e599c267c8502679439784685ca3068c8e2d08b1610c83fa416968643e88d215c84320e59c7e0a09c490e5c57210c8e161609c1e70f8f7a0e545830a08581172c3d60fb83ea15c843254e96f65ed8eb28468f7a5f997da38585c72c8839516ed53a5bd85ba3ac843a84697e65e784d216fdde25f64553234825a15445bb54e8f4e5bd45b723b88e270745b323d88e26dd45976f59b461139c0500ac316306857a00a835d164d98e67999f20ae858b3859659155c31614f8eb20108555160dde271c457310c847e0fa83ee0f597f65a69a0215c95025419c120ae857a6ec8eb27368e1e596a11a733457b30683160798ded15ccc1a5409506264456331e9235156d5c63234557186804e0b68235154c8f623e996d152c3720dd99c1151de72794857e7b1451b50b802e01345130fb951d07ac1ea467450b23d8ffe1a8911a1ff8b75141c0da47d45033de8e160e544ff0fa9525041c10601344f70fb953d13bc3ee0fa953d0a0c28228344e377c84df05b9285135c96a15144d323d88ee5d3447f36c847d130c3ee13044cb1a886ba68e41ab1a886ba06a9a39130c3d656744b70b69605126c6a21b0960911fc4320fa847e0fa900a10c8c720fb80e23e18c9654e8e065f68b162d0849a5f991a659689e26bf449b4028eb284680e25f9a29e5f6447f0f596f511cc3ee54e43b30f59581098cd2a3b38fb9091c3ee0f5950d080c1f6080804d03ec3b207380fa72b82466ea826236c9cde3ff88f62538eb2734844e721843a4679c4e06e8ef6437444f2a98b1e31d8e1a31f837646e8f7a139426372b83d667e42470ec81ce03e9cae09199fa59e9c860989cde3ff88e225396863ac9c4e7349de28469cc5098c1ce03e9cae0ec824667e95e225342470f59cad07bc7fa5a199f903ec3b2073826203e82462538c1a07b843f2d08c8d07bc3d636c8c1a4008e3e07b843e1a8844e01984728468c8e09a826609782367a19db28088ac23eca03511ccc9a09aa039113cc1a67b99fe287849910fdbae6e7996a1138e0e24c424703e83b2098894e30690023a88db28468c8e69d8daa2c58b4238f81ee09186a23a1922a14d843e6a3884281942476eb9b9e2879b9103ec3b203e967a30682620f583ee1fe8db267fa11a32399e22d08a1e67b40fb09883b211f894e0f5824603e99be6969c1a5788eb220386ba3609c8a71e8aa62c78aa903ecc76306837603e84720c595e2079905a1a199120ee88d20dfa11a12d8816518a12512dd00226b91524568536432a13618c9cc911cd002301847103ec6921ae99264f893de5788eb207980fa6a39a8212ccb160be42470f5824666f83d609199a6205900211ccdb264484724a290ca18c849b84699e111fc2620ec81ce2538c1a400801a5a18ea264988421ae8d820c7924619999e236a8b2a802827a817443f3bb8b55098c3b2)) (q (ReplayFast.packedGroup 6 0x35584e20fb845a3bb8c0205ca11a85a95865658c7623b8e0a21c8b9e4a29296432871a3ce8f4226b8ea639a85a627781ed05cc0160a080ca35584e21168c0210c84f688c817288c8eee40088ee12699de38288722ed8b9e4a2929643286021c68f3a3d08f7626b8ea636b84621a48122145449b23b8c0282c8b16400849913dc0160a080ca4008d5613883ee116a0b22c58c02561959223b849b289915a26b86b211ac8ba05a445b82c8b16300851e32483ee005828235580ca138900256899ae846a2323bc99ea67d8bf635f863228492668488a5a2778fae16943af6608a1e66141736688a1e66740cb3e382823008b5a10c87220c5838610e825a46789a63038c6a82c80c327181722ab8b5a3348cea3388f1a2f880ca030a2b50a0c3ea005845a13d83d682c8b160a082465b88b420dd8c760be96ed0a0c01611683ee82c8b1613d8282846a16a54985ce54c4283300846a3b885a621a82e682c801611683ee4528b1613d900227783ae16f8eb21758bf635f85ca4fc884220589a2126a1364a28e5a2968a6628480da5e5975e0a09715126c49a5eb45d75ea85ce5f445bf2c590025498b4a54b8f7a2388bf635f93f232e951a20591ae54845bb4348acd13dc8b611a445b11a84f611685bd13dc0164008c0211a8ee216989de25683ee82c953e2c58b4284697ea5f78a1215e8bf635f976a296968684891165e89266893446b0fa846a846851211a84f6846824513dc3ea11aa11a00585ba25684f60fba0b285a952654c8b16173cc7617545bb005900211aa11a25984f63bb83ee85a843a54c952223b850a437951a06e8f0d11ac3ea11a85ba11a801620b824617380163fe8c020f5a0b25ba8b162d08a261e796ed173cc02147846a16fc3d65be446b300801611a977a2ca85be3ac977e1478a122a9857a5e28a965d28f4e5dc45bf144846b300801620b85be3aca0b23248b163fc846a17297d231d85ce5ea85d70dd82f9173cf4e10e975a1429791172e0b22c58eb23008a264fc928a1e7a1365eb8f4e5d7446b3008c923fca0b22c5851e3ac801620b97de5fa8a2606a857a456914646a8e125da8f4e5a197ba44597a218c88d64958a0e85c87d211a45bf300851e005882e30084f63fe83ee82c952e2c58b4a28993f24a2951a84d820a3c3952516ec3d65b645b74008b85145cc02169814a8688d2214545b30bf95750a3cf7a0a3458f3158aed12fc4da89a443710e8435014c57e014432b0ca858e32b41632318161038d00a038425709584bd165cc722e2459307398dd160c3fa4f1428f241935907ec28e07e457b4008f2115cc2b6526450320588465b7416705989f5139c8f62389751138c81620b9975136c81620b9611132c07235644c3598965259582eb0ba879d120cd3e36f42eb3008b22289428312086d214541ab2c78c024ad9221005c1aa10c80fa1329d9e3fca0b20fa8c0200584320ba851e35582825e797f68a38b4213885010bac3d60fa83ee00584320ba84c1132dd9e3fc83d60fa83ee300801610c84da14784c20ba84e213984ca3ac962a0a19699132c4327678ff2300851e13680160fb83ea0f584c20ba84e2132a28e15c9c067049de26fe457310c83ea7678ff21368c0214780160fb83d613082ea15c84ca0c584e2139a20a82c82865409201139dd9e3fc965e3aca28e13945735ed97860a197f50bacc021479d9e3fca0b22d68f8e1c8838631a8572096967a0c5919e30381722718aae3348ce23c68be20ba80c23e281e915cc5ba5fd44c37678ff20f583ee13044db767a0b20f583ea0fb801610c946651a96465e799aa3aca28e57183163e28c0e14f804e077919e40284d9158c77e1e0a245140c5be5f944e771f9c727789c8d138c8d616d9c8d136dc4a70f9c5619b9c1d130cc02005843256799aa88ca11a67c851e679840e13841ef2c78aa621c92822b1401710c81aa00584c20fb83d607b44c30058432130832e25a96860fb8282857832230392f24bd81f1132c432597968a691969a31d83763de8b1e2a98e16139867d130c43213284c10a9c2d20a944cb00584320fa83d682c9d9e8a396f66798b162d08ff23a899f243e8dae1ae849a25b9a01126ce16282910d005c43206a80fa10c8c0200583ea0f58282324851e5d996f63ac843a3fc97f65f9844e5ed445b3b89f9221a82e64028f723e18ca1005c016228415b300a11a49a40173558c0210c849a00583ee0f58c8e3248db2567996e6638b163fc9a0288ca11a23d8e1a13299f214089ae458912d005cd562af8db63fc83ee3008c8e2d68432056969a5409bb25418eb28a38ea204395c638f9cda0059a921168daa38784d9056c3ee3008c8e10e82d20b78b5a10c815a523965e5229b763aca28e3a8810e5718e1a38f8016697845a36a84d9056c43210e85b20fb849a30083763de815a16584ca26b915214d8fca2eb857231d856115cd1ba6e844cb0c788260d990fa04b8ea22d2415b10e85b20c78b4207d92f64bc962a582804e) (ReplayFast.packedGroup 6 0x2598c420fa97aa5d4857a5eb40ef03b83ea5ee40ef00e8f4e3aca11a00583ea5da97de15e97e900ec18206a8db20fb80ee00e83ea310950d03bcdb6091403b07583ee005804a10c80fa0fa8bee3e0900a263951a8a89522236881640080ee3a98fba00ea015075c3ee13f41ab06080a2012801610c81aa13b8c1a03e8bee0fb966256892fa58b92fe0c5985659288d604195ca12d91f6185835d072c5fe112956906ec8d217f41ab06080a226384ee306847e06a86ea05a83ee59895a2583962e2af8316236852a05d9fce000897e3ec8f9e0ed9fd608387920ca41ab02883ee232962d060c0a20fb818236c88b658b41830fa83ee091896654f41730dd8f7a137a135042c3ea0288511041d00235b905628340ef205864a88a40d72c98d7e11540cb0fa96f9028c3d6005882e01284320fb80a240080fa2fb8c720ae8eb61dd9a1e153807610686f635f8d823bc83ea0328c1a3bc8db2035a11a69f920671040d768296820bf95c9032c7460bc80ca5be96ea4028f85032c0ca846979236d97dd032c0ca36d953d032d64a40280ed028c01620b804a10c8ffa3bb80fa01dcc720ae94ad012c3d60fb80a201d804a0a08d5600580d60dd80ca8468c7682ca16a2c582fa58840cb02880160a08d5601280760fb80d684d928a4328eee3fe898e072831682c8c0e2c5a1d20b480ca3ac92c24b1961e08093f218c85fe57c896a12f40cb0a0801635583ee0288076072a0b22c5804a035837603281065a18c760be9bf24fc9b3d041c01684d928a43283763bb8ffa31d82fa6eea24e6fc40d73009616846a2326f28a1e6f340a30f5828235580760288db266440a301d82823558c022af900a82c944e51483ee480962d01dc3d600580763bb8ffa20b82820fb80d6028a11a12681060dd828e84d88e24a5a0b285a871a2c5804226b86ba04282fe56a92b21559575042c3760cd963d041c01601d8eee3fe882e1268282035a11a02883ee0128d564b4958a4b395fa0c583c682ca16a25a8b1659596322198aa60b4846607b83ba1248382042804d035c3ee00580763bb8ffa20b8282300849a82c8b1603583760a3a136238928a4a58a261c689ae1ae810656481136678ea2647410782c8b160c58c0e874810688c81125a18ea268d41130dd833670e410758e92e24b784aa58040d70fb807601282823008016035958a66da23204340d782c801601d8eee3fe882e1268fbe01282823008316303a1d20aa82d2035a2321a181065a19b6a0ba9b6d041c0163bb8ffa20b849a3ef898e041905a234898e3ef80163bb8ffa20b849a04186da0db81e60c5853e3038b16044815b51d9201044c0163fe8fbe20b8bf635f8a2632e8c36060410725f8105035e0b22c58ffa3ef8c024b496524b384c20358a2607d8202234928a01383ba5318a323189de5043ca1e66e4107504810d035d2d24b383c657e40770f5804a0a08c0200583ee035a11a044900284680a220b8d562af8316402a0b285a96624be92fe2c5968e01d82fe5728d82457855258340774bf92fa5988316263886659282d216886fa235807611983ba0e0810501dd68e583897e38f8075035c3ee012828200580d636c900220b8c024ee95a267aa2322ca8a2667d915a45191aa48c857a06a833a65c8e0606e81720c78ea20568c0e64b82d21ae862e26b816a23486ca1224173671898e0e2898266b89ae1be86921a2886d035c016400882e0a08c022af8316402a0b23038b1687482d205c8eb207d92fa5a092fe0138a260808a3245685fe23489ae1ae847e03595c905cc28282c8b160058abe4028316303900220b804a3008b4a05c96863a881d671d9cc26e69a7e360915d075c0424008a2645681d61a8857a26b88da72041d750b9a3e07586ba57041730a0831682c8b4a14f8042303a1d20b482aa0058abe4028c762c5900220b804a30081721b681e6416836e234818228994e284941830108016400882e456909626b839e1a48182337827d05cc31614f8042303898e019897e077810e14694e215e94f1044c51e56840cb2d2a0b1012c28235580ca0fb811284683b20f58016400804a3bb882e126828205c831e3008b5a0448a2a26aa11a02883ee0a9872603292a64ab957e07e95962a98b1e16c81ef36084e1044c3ee012828200580ca35581120f581cb30081ee56041130f58016400804a3bb882e12683ee0a081720a9831e0328f8e3008b5a10c824a82c8c0e2c5811288c92a64ab9592289923207295760d981020e341cb4008459044cb160a98b4a3a88dae04499de6478aa6138411301090023008a2648c879e4ea992204481ca18b8e0629c8169138c6ba2aa449b1a88b5623d8b75092cc0255f996288c8249118ce163a1922a26185364d0404b05c914e0328282355801626383ee118962e0129991118c3ee0a0817200580ca20b83d6453900230095a28468ea267a992e2ca8a2648c845b18b846907ecb3a33c8e2a07e41730f5817107be2320eb417300582820329002)))) (q (q (q (ReplayFast.packedGroup 6 0x24392021279669035cd7e2fd879e2848e5a1418a61019c316306897e88281aa55a404b6f89c2a0a19c5d004c66a0059bee71a9cb60dd801203e810a31c82ba29b8eb6472a106392925a0e7a25a69c8ea20629675004c66a0059c6a0dd9cb66e28c1a32383162d68c0e0048066727a16a28aa28e0bf8e3e72a96761bb9a720128e1e1a98d8280b406700594d25328c1a019920259d406728e801672d94d253283161a980d672a81f68748c7606282aa0b4839e01382024268a320ee89f23189de6889401371a94d25329bee6e28316019897e70d959a0c888fe1be8732080801281240c310e919e0e18f8e181825a3068c8e0c5866a0059cb60428b5a30380c201140a323180a200597ca5dd97ce5b98eee22e810e25a81ee5f18076189832206941ef25a8c0232483223eb9c51028c8c600597565f297765f38eee22e97a63de890e4fd92864a287da84190ca8388a6e5f181d65efa16a8a397c254a81c202841d72fd863235f87523cc41cb0c58c0e15541ab005946e515828650d415b0a19c31044c01666699b2676828665f410f00597a65dd978e0a197cd042c0166869bee70d9cb203bc80a01d40a34928b9901cc36e0e7406b425839d012c072367402b2cd8a25005c3d6012801610c802a31f8ffa03b80fa2d38c7201a8c1a028815a8468c8e2d0810e0dd8f7a84d88e24a187da40f887a10089ce370815607289a2210881604481de042410f04399b5056c0a201a8c1a10c804a03e802a03b8016056884220583ee5629576561a13649182fe4a280da5648183396878d056c0a210c804a03e8c722d3802a03b8c7e00583ee4aa92a256283763dea13623892861f6903e21e8dc205581c9042d9223a899a1028c01600a80ee01a83ee02888b63068c8e560a11a2d083ad01ac43201280fa31c80162fb8b4e00a80ee3bb8ffa31f80a2042818201a83ea84696e2056a1160dd8f7a84d88e24a18cba1f6903e14089a221d8aa207786f65bb88ca2d0816a323828a2f1a1c268496d5060c8b600a80ee0288069056c3ea5ba410b00a824603bcfbe31f804a005843203b8c1a32380fa2d38c720428182846868606a815a0dd8f7a84d88e24a187da40f840221e89ce3708156072884247d920204893d5072e1364a5871a4a290ca2388bee3bb8ffa3d0849a49ca17235e8d7607b41ab3ac8bee2d38b163068eee3fe8c7e35f81aa3dea136238928a32e8a222108a1247d920204893d906acc1a3fe81aa21091f648081224f341ab3ac8eee18c90ca1e7947e57182060aa8235060c10a012843203b80fa31c80162fb8b4e3068c8e2c5831631f83ee07281d606088160d781aa0aa83763dea1364a182a2841887e40f418303b8c1a0c58c8e2c5804a10c80fa04283ee07281d61768c720058bee2d38ffa31f81820dd8f7a84d88e232e92864a2929635e8d761f6903e432871a100887a2738dc2055927285c81ef3aa904e15041833068c8e2c5965285a94a6595818256d41d731c80162fb8b4e31f81d60dd8f7a84d92860a8a10640f891a0d741d757e965223d844652995b5072c04a10c80ee03e801630683160d7a1b647d41ab4b492ce6159631060caa607b417325a9536072410b03b8c1a323919e183804a02880ee0c5919e59e83ee0058c1a05c88b6587a16a04241733238b164fc88b657c410b08e886503bc016012843203e8c7203b83ee0fa810a060a11a3ac97aa05c97d1060d52e5498c1285a837632384b254c410b0fa83ee03b80a2042a11a22d9779042c8b654740ef0058eee3fe80ee3ac83ea075810a5a1818218c881626881de5e5418349590ca14d879e84d97ad042c01603b83ea0758eb23bb8ffa02884e606081aa0dd8f7a84d86324a1881626887da042887a077975e14a84a1077cb2203241d73ac8eee3fe8f4e10e84d206a863220589a25d397962c88b7d06aceee49590ca14d879e2d5975d060d7ae12b9751042ceb25df976e2c896864fc9749041d0ca1e740ef005804a10c80fa2fb8eee3fe810a0fb83ea35f88b654983763dea136238928632e87da210881621d951254886f6232816a0a2951a25a9111032cd7e118403b494818100ac04a005843200e80fa2fb80ca306a11a2af8c8e36c8ff22c58b4200a99ea67d8d7e2788a120b88a5a0aaa12248383b6499992e35b99ad00ac01636c86863068c8e846804a10c80fa2fb80a200a9bfe53883fa22d95c669f9c764919c42235810500ac04a84680ee00580a210c80fa36c86863068c8e2d08abe35f89e200a83fa36a8fb2232833e82140ef4619db208d402b00a9c0a15e9b49032c04a10c80fa00e801603b80ca4028f8268b83a640083ea5baa11644e89e23a9a08a060cd2e3ee40cb03280ef005843200e80a28468eb203b81824028f822e380e231083a63258b160fa81aa35f97925de975a0bd84a106ad00206a88ca05a85e637da09d06ae27e81a41833aca11a012843203e8c720058bee0fa97de5fa8d7e2c88a122509b0103bc03a3aca11a00580ee) (ReplayFast.packedGroup 6 0x586423b00581d659c9c66846a2327269ca608dd10e1c38391075c3720058eee006964e1a38f7a2448c764a1928a1f690ca21d81a6075822b59aa16a599415f59ca11a2d0815d059cb5a059421300597ca00681fb0f49529014c43201441ef6fa801a0f49619072dd9e03e41c31089cad06adc320069635019ce1611b40530059cb6006a07900bc4ea00b8016014997e6fb806610c8eb28469bea6f89bde2ff8eee2848d7e2c891821e740670058065014c05200b41a72c782f9014c0160148005056ce1a3859b7d014c01601499da05699d20288432675415b76780160cc8fae3e7812a891803e0a680460f9958e029e11a82c814a331a165014c8ba014815a02981a610c83320bc883a20c832e0ab801669b94c252f83e60d38c9659c80ff765853e47980fd069c15a20e82ae005901a72d80fa0f996723aca11a057dca61629c99029c15a20e80160299cb6719801602983e659c8eb25a19ca61139b85056c2ae0cc8016057815a06982f203e80a20f996723ac96867298e3e3859f29069c3322d681a63aca11a7678fae3e79f92891814a0268cc609b41a776783322d6832e3eb8f9e00dc12a00d803e0df84d682c83220ee89c6084415b0cc82ae056815f406822a4ae415b0059cb60448eb2846968672a9c9e38f9b8a35f8b22387854e81ca0668189cb23eb8c860ea411300583e659d405301488ba0444157005810f0f9958d031c33220e9bc1014c01622e805203184323aca11a03d81da70c9c2a7099a1a20e842d03ddc167199c5e7168e1611740c722e805200580f607680c503dc0160f9964d014c2ae0cc801670d9c6a20186fa03d901a3ec8fae72d810a300812a739a0420c88bfe0059a1a1be8376201830a0ab88d225f859e21485da44887d230d82a242b87da495839e1db886e35b805103ddf32168a045028ceee27b40772c880732fe8ef63858a120e6406b0f99671019c3e6586402f10c816a00580a219a802e019997e67699d63bb846a66c811201a99d229b807646d883614d991a45a88d20a4406b19a801666c83766758c1a3238b1601a99ca85a8336673406b3068c8e2c5831e303801666c83763bb997e28e91fa6738b42874958e31d818a0aa839e423909614d90ca45a8a3e2348292646406719a816a00588ba01080fa0199c6672d9bea0a1817270c406705a88ba176866a01281723bb8c7e31c8b4e3068c8e2c5866a00580666f1943a50c9bb60dd8f7a2418c1e4a1928a1f6903e21e887637081561c18542438806a6f7a16a0be9be101ad0ca2fb8b4e35f8a223cc8a163ab91fd019ceee31c80160ae8a6e3ad80ee46d80f6705853635f8566019404b00594ca5349856042404319a801601094c271994be72d9bea0728159010c316303866a00580d60128042069810e01982866f8a16a6f7406770aa16a70940430c58c0e0198ada010896a54d8555019cada0108e163bb83163038c1a3238b1600581aa0f188d23f492860a885ce7168066846964d019c3160059c5a21982aa1198c7606280720ee404b0c58c0e3068c8e2c5801647e810e0198eb20124067005810e28e806a6ed9bc65868c1e0dd928687482a2019406b005810e01a964e0a19635043c96a857832208281fe01094aa5a8406b3bba20a06a83c6234806a0dd8f7a45a92864a287da43281d621d406b28e8c8e2c580167179c16082880a0eea1d2289836e31d818a0aa8069035c3163038c1a3238b160059bee53294d271a81ca0f19c3668688d220286fa0359c9e846886659d85a2119818a0ee815e7a440d71be880a2fd8d7e18c925649692661f490ae84886822ed8b4629680da27782367e482aa123402f19a8c1a05a801600b995e65f99da6758eee22e99b204483763de890e4fd92864a287da432887607599ca32382fe2c58446646402f19a816a00588ba004802e03e8c720359b867199bea0dd91ba11382ba4a19ca60a88eb20e7818a59c40d731c866a30680163bb80d66cd82ba3ad807603d883635f91f668c812e6de40d73bb866a00580d6070890e46e92868418a6e6f88eb285a810d070cc720059bc606982ba3ad8d7e03d40d711380d5043d61a1279bdd035ceee0059bc629b80ee1109c161e7810d00bc16a22e80120c5866a0058c0e00b9b86719837646e92860a8844e7298eb285a9672874806731d83bd00bc16a22e80120c58c0e3068c8e2c5866a0058066035802e5069b660dd81c26df8eb285a95fe8748c7606282aa0b4839e080908e17f853687d41c338585664a389f20709b7a8a382fe57f86be68c41c33068a1d035c3163038c1a3238b1619a8016035810e069837624391ba11192860a881c285aa1d231d82aa0e78eb20629665070dc920bf9a65069dc5e85a9c59043c016043a11a1139c59043ce1a005844e5939c5a1a981c20bf9a563608a55035c3163038c1a3238b1628e80d60438eb207da1d20b481a624384462df849e2fc95ba4b59daa47d41a73ac831651c946e593820206e849d043c04271794aa)) (q (ReplayFast.packedGroup 6 0x75e42bf0f997c900cc0325bf42af57f801655342a702397750a7d8d663885922dc98d90a5d5723fe955d0a4d7ce2089c350a3d8726358396636425b61c825a62f41e707989764fb428b35798e50a1c28685898d223b98a50a1d8be639890662a42830fc955905fc17e09fc27e23688f6634427f61b88e2621426b09a98721b0954d09ac6a61a8955d097d8725aa83f255341eb63881ea5ae425b14a8005092d8f62c69901091d812278981908ed69e602982260781ee2388f7a21192e9084e2aa5b241ef6078d7e60441eb0f6801a55741d738598fd070d886387990106fc9e263d41ab86698be24498e505fd87262f890e639417755781be636416f057980e55083f25a7415f43c815755783de542414f37d9e25044c7961e48b9503ac01603d837603a410b5a1832e05d40ff719801a66c40f30059c9a2729ca503ac01603d80c676e9285032c0160f39999031cf7a3079c322f79c29030c14e0b2856e0bb40a731d80a502cc21e00684ce06a9c9a7789ca5029c0165f297a60648df63bb8f7a73a97c23ac80a300696e5025c6b6032403f3de816e4a1839100bc01602c9529004d6760f499d9000c00200b856a005801201588ce00f80960cc801676782f26f982b210c9bb66fa88227cc403f15a8056233801600f809710e83ce65f403f01580164069bea3ec83326ed882200f80fa0bc82b237d9f2500fc056005901a6fa9bb620883323eb856a2338f8e300a24604a82960a683ce011809665fa18215740130008332004803e22c902202881ce0bc80020ab83ce0f99f3220c883a0d39d9602984324098f865678b4267989ca67c40a724f832e10d8322270a1ee13c90f9028e112004403f004800210c82ae0cc803e84482f24089f320f3883a20199a900fc2ae0cca1120bc902219690260f99f322f3883220e88060d390fa519946a03f9645004c00200b801210c80c615a88ce10e801600f80fa02880e900fcc0232480c215a88ce3e383323eb812a891803e0a680a601140eb0f399d5030c0aa15a80c1031c56a233801610e809f0f399d9004c02e0048001025c56a2338f8e3eb8fb2010cb5a15a809e16998b2065401310c82ae0cc80c600480ea7cc40130108c7e031801215a88ce005809670c830a3bd83ce675a11a3d38eb27269b860568e3e7298bfa4469d5a1ed409715a8fb23eb833203188ce3e380a203e8b5a30084820254043031801215a88ce3e382ae0059cb60428b5a03c9f3205f804103cc56a1208c022d688ce3e383323eb8fb2025c5ae169812a008829a01198b20658de2859a0b1004c4320ab833200580c6044801202580fa0bc80a27c186b659c409715a848203380967a79f96161a015025c56a12088ce3e38c0203383fe22680461578b5a22388860da83323eb85ae169812a026829602580ab0f38155025cb5a0f2820a09b4013031801601a856a02880fa0338012010c1927a7401315a8c0223380ce1ba84820cc8fae3ec85ae04a81960a5863622187ea0108155000c01200b800202a8056408866a0dc843284481ce0bc82ba0259a2e6b390262c580f237d97e60af97d902ac432408866a02a97865b68eee267865a4098f865dc8bce0d4974a6a884fa2d240ab408866a84481ce0bc8c760ae809619690263e18b422f380aa6a896f68458eee0a740ab38f9f463868e165d7409715a97220339e31000c02e00084320dc80160108c7603e809630680aa087a11a00682467268c8e0ae8df62ca872e2d08aa672940ab00581ee064837200582ba0e790961108a6e02a409700597ca03c9775012de4a1d69e95010e0b22c58c02324819215a837200588ce3eba2467e482aa2778ab237d85ba426400310c801200b80160128c1a0108c8e03e8b16000997e67582ba2fb801f3ad819203c8df6442400300b801201280020c5853e3068c8e2af856a2338f9e46783860d7826a09780ee83080968598301000c56a03381923068c8e2af856a2338f9e3ec825a59e919e22186ea00789c60009cf615d9cf9007cabe15a80162338fb2096967a46788863af86ea056801e7af9e8615d9e6d010cc1a15a80162d6a0b22c580421a1a2328a380d60c58c0e45c82d207a88cd010c56a1209d9e00580ce010997e563818637d8fae3ec9ec279287627a6404315a80ce1209d9e01086ea03bc56a2338fb2096888608c404359e8041035d9d667391fa672404b15a80165b997ca5dd8eee01297c603b978e030c43a233404b00597ca82c8b160128eb284697c25ef8e162a9a20d012c016300952a061856a32480ce5dd97ca2338fb210e978e20284c5004c02e0128011014cdf62b3404b014866a10c978a014a11207388b20354013004978a005866a6fb401300b80123da804a00480c2073866a035d7f65ee837603c40c38448011012c01219a899e5be401300597ce10c801667680c272d80120358049030c432030402f00b83ce00b816a231843201480160848c1a11a83d2091823a07082ba32381d605742476fa801a) (ReplayFast.packedGroup 6 0x3de845616482de2c58eee4d9936a557817685a98da0a285662a9928a4768fc61808bb661c985212a98a905dc3164d9936a6358b4a2fd820206e8e6d019d36e635402b306801a1a3955e4a2928e00a8702635a16a636817601944576398eee2fb8eb66c2828a85a892a635442f02c8ff20dbd00a000410764398f263f81d659640b30148ff202c8f1e23081063ec900a6398eee0db845607a980e3aca11a636842e635445709084550dbc8ca0c8d55e00180ce0bfc18e13142072cd8d7e037905218c41b368680ea70d9caa727830a11940eb0ac8f1e03a409f02797cd044c2fe59d410723080b211681123c780523fc900a22da11a71a80fe7168eee3ac86320419c5d044c85e11688c201481b22d68c028a381123eb8fb23e788ca05282c20018cc6074819506ccff211680b2230801a3c7805203e8fb240288ca84683220818eb20db80060648df641f81b27a6436f5f397be0db97c1081d6e667282b2081432300682420d58322672446731ea299118d64e0f997a5116c8c20148fb22328006033819213142c73e982c682f4457006980d111c5221438a7a358a0a10c8c2aa08141e30c881e102cd01a0148ff223098e240288b62329cb671980063de844602c83ce6758eb2729844e8469b86726968601d9c31113cf7a12940b310d97ca306840e8468c8e2d080b1111c05223098e259c83e6111444b61886b655b44470f48435110df76666443767582425f244231bc9e81105c01630842ef00582ee55b440f3069245100c01623e88ee60143fb00586b21b095490d8c0161ae86c2551430f1df9111042c89e0d840530428c1a47d805106dd8b646b988105eceee00589ae454915a14d90ca84d887218c98c685a98c1014d00a406810a30680163fc805222d88ca05a817a6079822602839a205840105ed00a406810a30680162638ff205e801a8469246323990e63c98b62d0840e63f417b22d801640288ca05a901a0428ff20c380160fe8c1a00583e2491955a55588160e64053402901a3eb810a30680163fc817a22e816a06d981e60898023bb86b220b80528468c8e60481ee37d8b164fe405320b80161ac954201489ae23b84034919805014d15645690ba4328a2e60685a62778b32063805106dc8ba05a900a406810a30680162638ff2100801a8468c8e64398f237d8b421ac81b663f44034028016100830d068d0ca35f8b3628981a22e8440322e816a406810a0058ff20fe86b223e8c1a3bb806e20b83ff26b91524568536432887218c823700583e25598c8d05ed00a406810a0058ff205e981e608980a6008eee20ba136238928a4a590ca1c6863226b98121b0a11a550417b30680162638ff205e801a8468c8e633990e63c8b4208d98fd05ec01605e830f0f8957105ecc1a3fc830e49181790fec3e255b43eb00583e25568416551406f005806d0c3c0160c383e255b955a6b9955105ec0160f89555042c0163fc817a092901a402990e0f7981e04288b662783ea0fbc43a3d398b614298810fac0160ca410b005990e63383d620a881262798b623298620fc956e3ac968604281d66208e3e14a834e77043d73de88e200583f255b8eb284681d663f98f23f38b2201c929662d871a5a189ae1a898810edcb262b9424b40696c906dd10e16aa15105ec0163fc83b60ef88463ec8f9e402824a22d88ba0e1816a10e9abe0fc83d63aca11a37d907e75582f2008a1d606d8c6a05e81950f5c01626395725558df612688ee815895e097424b3fc83b60ef8fae40288462ff80160fc829a3aca11a0f283d6232816a1ac8df60ea98f6640824a35f857a2e498865a19abd0f5e11a3ac8846005835263d98a2640824a35f857a284a15a31e98866429686300a246169a0b262e809a4529d5221843532118bfe0058eee12688e284d8f7a4a28e6e180989661d83525a198ad0f2d8d263098c60dbceee10b429b211801626395725568eee126a1360e682ae4a2816a43288ca0db9552891812a076829a13595550efc0163fc8fb240296ce3bb837222d88ba5ab816a20b8df612696aa3d380ce5c89e990dcc0165b38eee5ad88e284d928a4a3929643289f21c683be20b89a25ab88ca05a8df685496c23aca16a0dc43bf005863226b96be1b0a11a54243b73c780163fc900a0ed8bfe211835e22e816a1ac83de0ee982260481ee37d8eee876435f3c7835e0eec016263a11a05b43b70058ff25a783b3005898e006816d0ebcb3237d87c50eac6b2005839a63081de631439b238a2610e5c0165b396be5b086b2077438f61d81de61e438b00596ce5ab969e5af96c63bb882e3ac861204196c10e0c3de6084373005898e5b3950a5ad96be1ac88e23de816e2fd85e20778e6e5aa96c2205820a85796b10dbd55228b87f90d7c0160f782390d4cef20c28c290cfc3ce006802d0cec1ea6034337244964d0cac3f255b431f0fc95710c0c2be63842ff0f997cd0bec0fa16442ef0f8981d0bac01655b83f25b242e3005816d0b2dd76760857e))) (q (q (ReplayFast.packedGroup 6 0x408802a3fc8fb240288b62328d5605a80360c5807a3238052026957255695462108399014c02a0c5807a005902204b8116040842a2d287920b381f682f823206586ea205817241040374028fb23eb802a3fc80ce03680363238b16014403700587fa55c955a550868e00d928a0608235014c0160f898226028eee0e6818e37d88e27b0922e3ca8405004c03e3c78c1a408802a3fc801200680524d9936a156980d014c02a049812230690223fc8fb240288ca0898c8e1a18b1609e82722d08052571840a1048231014c0d66764013408802a004955e3ec88ca355800616480ce0638df604f8c321ec86f27aa812e27898d5004d00a00f8f1e306902200a80da3fc8fb222d88ca355800603e80120c5807a323819201492da4b58df61608141014c00631c8b16064831630686b610a82aa053805253294d202b414f001946e51c80af160809b37d86f230c40530dd839e423909a14d907245a927609440133fc801200181923c78d5603e80520268136563916a37d80364a1966a42ea16a04c80c9014c0ce001819235580ae1bc812e01440af1ad8df67a040533c780fa31c83d203da09a48f403f306802a00f80160148122049901a00a983a36a98f23ec88ca3618c8e05a827a0d24053406803e00580ae30690224e2938e3ec88ca323816a1608df61bc805102bc03e40682ed00fd02200a814e2da815a00f812204991864069a6e36a9c9a3ec88ca0898d862788df6821403f22d901a408815a02b814e31c900a3fc9cb653094be59c9c662328376001844e0619b866159c3230792860a8803e0e7415b40698e1053d01a3559cad02bd02240680ad050c6aa108413f00183ae557413b67480166064137593801655640ff563801655040f7672801660440cb599801655840bb0748231028d1062d6813e04d91ee02e84c9025ce0604e4053033844a6109e8100fc2aa10a40370de803d00bd52a5f397be5f0a282025402b402901a014902200d98e600b802a3fc98e201996ba028883a22d9891028d8e662f8f7a63896ba07a882260398aa3aca11a5a1817e0a340374068036408802e40280a1031c81e6f040a300a80523fc80023ec88b623280060288eb2001a11a0cc80c672d82927279caa5a18df635f8b2a2a98a12059871d031ceb2001a11a00080c65a1815a38f834e37d9e05031c0f60dd80c64a182a203280fa21a82aa76840cb03a80f1028c0fe0f399d6676884a208991a032844e37d995e76487922864037406902200b80523fc8036090900a00097ce22d88ca029800500dd00a408802e0148ff20008fb23e788b6232816a0288c1a10383120d5836600d87920b68bda0c68f5a260820100bd01a0149022050802a00b82425ae98e220e98920149022050802a00b82425ae955e3ec88ca00180ce0638df605341434068141053c34e76041433fc836e00b902200a80523fc824222d814254a96725938fb240288ca212882259d800656e963611382ae25a830e21a80fa0ac80ce064814d050d00a00b902200a80523fc8fae3ec8f9e050419b5e98c1e5e341432328006090820604483e64c7931a5e983761139756050832e25aa15e06b81fe08289265f080fa31c81a5050c3e609088ca00197a611397563de83761ad931a4c78186439978e02c814230792860a890aa1f6887621e86f61eb852608380fa30085a621a8a0282c87920b582e606684460b281f218f822e782420f31c839e0aa87a21068df616642070e883e610d402f408802a014802e081989240698e220e880a5ae840e62a420700b8ff20009012408802a01482060f9961a20e9671081c02e4088ff2000901200a805208183d267596e665f8c1a202924666642073fc8002404802a014952a59c8c1a49184bd00bd022014802e557980e0f68052408802e5ae80524088fb23e7900a22d88ca081402f408802e0cc805277e83e600bd0220148fb23e7900a22d88ca00b82070018c1a0c483560d992460b687922f6831a260803608382030b18199076d8022029805028c0a25f241bb2968a125f04167056853902cd7a6241978d00dc0367ae9c35026d6760cd958d00dc4ce110402b402901a10b8052408802a5ae80b23fc98e23eb8fb23e7803622e809a006a11a60398d610e8eb262a98da0a2845d026c00663998e23bb96ba624955e0128c02169a0b28918a0202682aa0088f6e0818046635a16a163828a0638df67af404b63998e23bb96ba0be804a30d857100dd6ba6388bfe639989262f81ea3de81da60398aa00da11a5a198d605f8e6d00dd6ba639989262f81da62a81ea603832e3de804a2d68035012d8e211582f900ad01a014902202c842e3fc8fae3ec8f9e40298e66388c1a6248c8e2c5806655781ba16485a68918f8a277816600a88ba00184820638df67608ace7b0822e463804a0ed9e1222498da2bc804500ad8e60198c1a32398be05d802a60341bb63898e63bb98923ad845630da2ba47840673068c8e2c5a11a2d0806505dd89263998be) (ReplayFast.packedGroup 6 0xc9847231a8df626aa16676d9811012d8025a782f2024403f005969e2118eee10089ae0ee915a75f981100cc02e005801a0048ff200c901a402824a607990e84698f200d989e20a83d60fb98cd00dc0163ac98fe2848b2207588b623298ce6188f7a19f80764a1928e62d87da1c096862b79882312852d00cc02e0058012406832a092402f0068012408802a036802e5ae980e0568bfe40298e600c8eb284698da01498d500cc02e4088fae056801200a803200d8c02169a24646f8a7e82c40375ae989220e900a4068ff20124033408802e557900a4068fb23eb815a006980e00496ba00a8ff222d88ca001803600c8c02169886a15880ce1e4803e29f813d00fd1d202880be1ba896a1f9403300b902240298e622d98be3de88ca001955e0568eee3ec801200a8ff21648032033813e0638df631b8b3a73a98d900cc592001955e00c98d61f591860638df630b403763998be3de8bfe62a82862088c1e39b928e63589f285a828a067402f3fc836e0068012408802a3fc802e00f8f1e0198fae3ec8f9e40288b6232800600da11a01a80fa2d68c0221aa0b21e4814a0b0827a33180b901ae11a3ac800601a968601b9c6a7179c5a6d98696077406f3ac81660aca11a01b9caa5969c9d01bceb2059a11a3de844e6df85c66de406b03a829206c403740888ca00188b6402803e004801a00b80662ff8f1e00a80da3fc99da66c8376113995e01a80fa21a82aa00d9dba45f406b0dd8b4e31c82b201a908e768406b3de8c7e14d90461599d9a2a880966734067408802a03696e64028eb284697ce5f097be2fd805335f8b2211e403f00b801a00490223fc900a00f8eb2014901a22d88ca8469cb67299c660019c9a3de844e2c880726e1968670c405340697c900bc012408802a3fc805200b80663eb900a22d88ca001806a30085a644183e6044a0b25938a7e11391ce59982ae35fa15e609963501ac8b6402802e0148f1e004902200a80da03e8c720ac83e6044964e0dd81a61258229019c02e0069022043402f0148f1e0068012408802a0368ff24c7931a5b98fae40288b623297ce5e98006113975600b80fa30085a621a910627782d607ca0b28578b1629f819a5ef928a2fd8d7e475402f5e997ce001844e5d5952a06186b64c6931e019832e25aa15e01e83c6082807e021802e170811e1bc406754a81861ad97a63de837602c819a4a182a242a87da21d86f60834053004901a408804f01a97c900fd01a67540378a3a0b203d8b162d08d7e32d99cd006c01a0e880123fc83b200683de00680160048249006c01240880360068f1e3fc81e900dc01a0e880124088ff20cf401b0049022406815a0f397c9004d02200a8ff2306801200d80163eb8fb2402801a013803e22e816a014982237d967a4678c8e095826655c86ea30c405300d8ff200a90220048fae402801a013803e22e816a1ac901a3ec80163068eee014806e20b849a026812204980823238b1609e827203b8065026c0fe59e82ad01bcc1a01b8c8d014c01608780ce014882e0bf406760481ee37d93f9014c21e033980259e805100fc0163068c8e2c5803e628939a4e498d2608882e5719572019812e85a811a29f983e64085a6360990a4578eb66218a9e23481e1019c6c220b80164e4939a30698f6068915a44a89ad00fcc1a3238016019806e20b809a04881262d08f360f28f7a238803e32e86ba2fd9831026ceee005955a84d803e4a28362432812e18c80c901bd352554934e5719801019c0161b0806620b817a00f88d209f82864d7936260285fe155820a04683c9019c6c20059802623803e210841660a817204b986a1789895013c01a402901a3ec80360058012306902200a8ff2627938a4e3990e6078c8e571956e01398ce22e967a05a80ce014c6ea873404f005938a4e38c1a32395c655b86c20c588e201481f685a98f201992864a5a1061c689ae209842a60e82aa01f8102290804e0b49905019cc1e46e81b5014c01655b86c263f8b4a247812e45483c260e401b4028036005801230690223fc8052006806622e83fa0f8955255c882e3bb88fa0ff40674088ff2014801a4028036005801200a81aa01b882e0f895725568eee0fa868e04b928a75f80c9014d00a40680360058012306802a3fc989e643805263388ba05a86b20f8956e048812660e8daa02098f2323841e361827a7de40530058c1a01498fe0f8843e55b405300583e20e4956e4a381261c0910e63c403f238817900dc0124088ff200d900a00098e6019815900dc012408802a3fc8fae3ec901a4028002638955e00d88ba00180ce04f818e37da1ce7b0a0aa7ad8f2a0c84037402901a6388ff263998be3de98924da93663068c8e00da16a6358bf635f847689785926039106891831607d82d205d804e20d810260b40375578b32639828a6368b4a4bb812e48a86be60b4013306802a00f8f1e004801600d81220498daa3cd8fb22328c8e48e816a09e8df680a4037004801600f8c1a)) (q (ReplayFast.packedGroup 6 0x14a8edd017d8fe0d098f100bc02e4018ed60548fb900fc97638b8fe900ccc023b8803d000c432000401f00580b5001c0065ab87fe5ac401b1ad818e8739cf63728e01001c81220a9889000c012006801e00c800668ba1120738c762d388c222c88c64099ace00080d22c5805606482ba01a89e229091c247290d2392a0fe0179da101adcce72f9c7231f8aa60dd8f7a8af8c51017c3761528eb271f4007001801212e801e0018032006801223088b2231866a3e1800259780d254e805e59f40270dd802500cc01e0068016001801259c80327679cad00cc01668b8abe5f29ace03c401f006801200c806a231865a40980d27678be62c5805607382ba007406b0068012072801201a9a2e2af803200680163fd9c9e5f389ca72a8eb2027407b2da80160ac82a501dc0165ef83ce03d406b00c801a00580063fd9675017c37601640330068016001801200088c222d88ca05a803259d802a71a8abe68b9cb20dd97ce0169c9d00cc01a00088ca05a88b6230800600480320729a2e2af80a63bb8c3e31d801671683760f381a603d8eb272440333bb88ca05a88b623080160048136033819231d83763de8032032805e1fe805a2af9529017c01201a405b278802500ccc8a09d9669009c2b20178595006c006004801a00c8025011cdf600dca12440402755b990e6278abe68b96ca00980368449ace64182b604140373ff98e1009cabe68b9d9e63c96ca62799060bc82b62789f36494a18e27e89fe34b9f4a7bd8cca0098fba1d68f8e1cf9f1900cc0320068006004866a0588f8676781ce00d80466b38ff663d96ce64081c62794047004816200d8ff655c403776781ce3ad8f8619a803644e98f500dceb63bb8b0e44e96bd00cc01a001801200d805a2af9a2e767804600c98e60ec982100cceee00c98921648b0e5ae40333bb80320ec9802604892a606405b550955e0f78abe5424037006800600480367679a2e2af80460168076628990a11d98f501dc0463ac80763ac83a200c838a0d483c9016cc922f3853e3259d9e0e18f8e333a1666be8dce3ee403755495723bb82960048abe5428b0e12e401b230801a00d80122af96ca60783de6384037006990e001956e0049a2e63c98e201c96ca3ff8035006c8c20048abe016801201e88b6011833a0068f862ba823901ec05a0018156550405b0049d9e01c88c201640730048abd016c00622d88ca05a805a011d002011405b004805a68b8eb26b08c962c5807264298f66408c6e06f8df689440730049a2e3ac807601c837101dd8be6358a5e636407321183a9016d572557813654288460e640070049d9e001866a001805a01b81ce00488b2231816a3e180560ae83e65ed97da0dd805e290406f19a88c20878012231902605880ce61881ce5b282f23e198420ad98f203789e275c87b2787405b001866a016406708780ce05a818e7b2405b001821e00488b223088c640982f2033816a0738f862c580560638c6e3ad80420148a6e0d691c23128376434824e2b240535af8df64ef4043015883a0ad9e19008cb4a32540070048abe014830201480225f38ff601480225ae8042062821e004800276782fa2328f8600180ce5ef89e27aba18e0168d2e151402301480220f98045008c0520048066232800262498e63bb8b0e0084067014821e004800603383e67678f8663582fa063806501ad1a221a8ee20b99f927b29e9e45295dd019c0de2789d864619ead014c05208782e9014c016010821e0fc96ce3fe837205b404b2d6812a8918fba0098dfa09b40430108302010801276782fa08788ba22d8f8600180ce0bc804a5dd97225ef808e3ad89e278b9252787404b0bc83e6624818e20e808e78640473fd98e5010c21e00583f25b280160108ffa5b340430049d9e005816e5b396c610e8eee5ac881622d8f865ab892a5af403f086814900cc01641b402f3bf8c160048f6500ac012767402376782f9006c3825b34013402803200b80163fc801a01488ba05a86b20048eb2846803e10e8f4e2119abe008990263d98ba070845d008c016126838d004c02e00c803e2118052012801a3e78fb23eb801200a806622e816a0e1872201f91be0bc80222c18c260518c120118042221855e1148109019c01689183f2554808a1fe4053012801a00c802e0058ff201980523aca11a00f968621183ca0d4990263d84266214067012801a40880323c7802e00580123fc8fe26af82860148eb284683ca00f835263d98a262e821618c405300c802e004801a3eb8ff200f83f20a6404b006902200c802e005801200a80da3fc88b6232816a0128eb284683962118bfe0ea83ca64098f635f8b224578cb6621918a5a1871a0a1a171012c032232816a22d802e0058ff200f831e21180160e6828100fc032006802e00483bd006d02200c8f9e3ec8fae00b8016006801200a8ff260893364ce969e0d78eee21188b622e849a05a97fe1ac82e200f89520128b5a30085a6441a2467399c5277680223db836a) (ReplayFast.packedGroup 5 0x3e083a600388ce00198e262496ba63598be20e8b2a35f801a62aa05e1be8b4280f8e9a3f787367c8804a023401b68b98d62af96ba37f896e60398720c189ea6b398d9001c00e00480020029a2e0e98abe00d802a0069a2e0e98abe00180423e08eb27678c920388bc22f38e0614f8dda31a837e0398046017900281aa04635f86fa630404762796ae625989a400845d00ada2e0e98abe37f896e011981e03d81ee5ff90022ca857a8258b42605400f00480020029a2e0e98abe00d800e01498e2624881e635802a35f82f20239f21014c01200d800a68b80020e984860038abe006c01a011cba6018404362b85b662d401b603981e07681ee400a069002c00a13a801a004804210c98e1010cabe10c82e9006c00a13a80020118042557801200080360069002554882e5568abe36d950a5558ef223586fa2c3a05a81187fa3f78736891404300d8002004804201198922af8db65ae881e62a830a3bc9d9e3e182f202385926359d0e579404300480363c78abe0fc9d9e3e196c65af96ae01f8475006c46a002c002004800a0069d9e364806e55b401b002801a10c956d006c01215a803600088ce00280ce3e0818e01080521ba83e26388c163bf823e2228019014c9620f898e1010c48615a80ce603981e1ac8c163bf920a14c8df609886ea47c9e81002c56a03380023e08012019898e174800a02080562529d9e1648eb60108ede06383f6550955614a9a21010c03619a801276782f23e1898e16490262c5804201440830008936019c56a00d800200488ce00384860199542557955213695561ac90023bc88ea26b915a432861212e4067004856a00d800223380ce063806662486b686986ea8738fb67679e8a3ad8591019c56a03383e2004800215a8036233818e121980237d90027b18fb676780663ad8139011cdb205b403700080120119d9e10c88c22328db20388f86325816a3818b160578b4237d808202180366418ba60be40876368ba663f40372788c6e00d40836358ba663c406b35f8b2a8209db5011c0020049d9e23280e23e18c9605a8e062c5806a2d080826069812091981631b8045020c01200084323e18c9601a83a62d08f8223280e2381816a36c88c27678c421798fba3a9879a0a78df60209002017d90601796c9020df42827a06e0d1821101ac0123248bc222d80023e088ca0388dde36c88c205b80ce05a8db210c8c421ba826a097806a01f955e096818e797407f40082e901ac0ce7f69e8e))))) (q (q (ReplayFast.packedGroup 4 0x2f08bce7c8853e0098dda31a837e0399f1200686fa88b9c65006cf466fa400f001801e0049d9e002801200180023e08b8e00580c600380fa0bc807a00683a67c88022009804e0058afe11840277098d7e70c4023005961a0f99775006c0123e1400f0018016000801212180b5002c0060058002004800a3e088b6232816a0069c6600383762af9a2e5f28032726805a03e401b23280023e0801200b400f0028006005967201c82bd002c0120018f1e072800236c8bee2da80060028f1e0058002004800e2328f8605a83a60648df60f397be2ca89e235f813201a91962d08e5a06e400f001800a00583ce07e400b3c7800600481ca0008db20018016002800e2da80125b988b62328f8666c816a8268025003c01268b80020798dfe1218eb200180163e088ca0388c9605a85e62c58fba3a9819237d93be7169c260bd9b79002c006000800a36c801602a96e5002c0122af8006005801222d88ca05a800a54a81360dd805a3e19665002c8ca05a800236d88b60018016004800e00f83e6002400f0048f86008400b5e397565e98b320bd400700d80020048f82002800684488c625280e210c9ace1798fba6be8e3a3308cd5001c432004800a68b8abe00d8002) (ReplayFast.packedGroup 2 0x23088c619a822213a8f8601580ce76783a607382f20ae81927859e2239d9e31002c4320008db2001800200280120039d9e68b8f8200580fa0bc807a0068076278801e031803a7c7401f68b807601e8f820058f12381965a3258b4267383ce5f0401b68b83a61218dfe3ac851e03880c6)) (q (ReplayFast.packedGroup 1 0x18002004800e84481ce3e088c222c88c619a894a08884ea0389ace17982f20159dbe3ee82ba0309afa34e8cd638e400f000800a0018012) (ReplayFast.packedGroup 0 0x2364800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  intro h16 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32428 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),(zp false [23,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,59] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1415,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [25,38,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩⟩,⟨⟨Z175,(zb 24 0 (by decide)),Z175,Z175⟩,⟨Z1028,(zp true [59,62] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨Z1584,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk49.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 48 3 (by decide)),Z344,Z344⟩,⟨Z1158,(zp true [7,22,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R Z1780 u102 102),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [3,51,54] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z512,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z512,Z512⟩,⟨Z1260,(zp true [11,19,22] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨(R Z2043 u111 111),(zp true [21,31,41] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z924,(zp true [25,41] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1431,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨bk45.1.2.1.2.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(zb 28 1 (by decide)),Z193,Z193⟩,⟨Z1065,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1605,(zp true [14,21,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨Z2575,(zp false [20,57] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),(zb 57 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1180,(zp true [7,26,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1841,(zp true [19,25,31] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2838 u120 120),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1306,(zp true [11,21,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u112 Z2084 112),(zp true [22,25,41] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3077,(zp false [9,53,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 11 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z967,(zp true [28,38] [32] 0 1 (by decide)),Z967,Z967⟩,⟨(R u94 Z1493 94),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [28,38,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z247,(zb 35 2 (by decide)),Z247,Z247⟩,⟨Z1105,(zp true [7,14,25] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1621,(zp true [14,25,35] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u56 Z2646 56),(zp false [3,5,53] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z402,(m.conC 6 (by decide)),Z402,Z402⟩,⟨Z1196,(zp true [7,35,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1877,(zp true [19,38,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2864 56),(zp false [5,23,53] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u94 Z1340 94),(zp true [11,25,41] [] 0 0 (by decide)),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2201,(zp true [22,31,41] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [17,23,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z997,(zp true [31,59] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R u126 (R u94 Z1558 94) 126),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨bk113.1.1.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 41 3 (by decide)),Z310,Z310⟩,⟨(R u94 Z1136 94),(zp true [7,19,41] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [14,28,59] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk49.2.1.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z483,(zp true [7,25] [16] 1 0 (by decide)),Z483,Z483⟩,⟨(R u56 Z1221 56),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z1962 38),(zp true [21,25,31] [] 0 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R Z2971 u62 62),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [19,21] [32] 0 1 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1383,(zp true [11,31,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.2.1,(zp true [25,26,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3220,(zp false [18,51,54] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u112 (zu 63 1 [62,59,47] (by decide)) 112),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [22,28] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1419,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [25,59,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩⟩,⟨⟨Z179,(zb 25 1 (by decide)),Z179,Z179⟩,⟨(R Z1037 u92 92),(zp true [7,11,19] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1588,(zp true [14,19,21] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z349,(zb 51 0 (by decide)),Z349,Z349⟩,⟨Z1162,(zp true [7,25,26] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,21,28] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2793 56),(zp false [5,6,53] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1278,(zp true [11,19,35] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R Z2048 u111 111),(zp true [21,35,41] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(m.conC 9 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z931,(zp true [25,62] [32] 0 1 (by decide)),Z931,Z931⟩,⟨Z1435,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1435,Z1435⟩,⟨(R u45 Z2312 45),(zp true [26,41,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 31 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1071,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨Z1609,(zp true [14,21,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2600,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),Z2600,Z2600⟩⟩,⟨⟨Z376,(m.conC 2 (by decide)),Z376,Z376⟩,⟨Z1184,(zp true [7,28,35] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1853,(zp true [19,26,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2845 56),(zp false [5,17,63] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z589,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z589,Z589⟩,⟨Z1311,(zp true [11,22,28] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [22,26,31] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3092,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z983,(zp true [28,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨(R u94 Z1498 94),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp true [31,35,38] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z267 38),(zb 37 1 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1114,(zp true [7,14,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1630,(zp true [14,25,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2663,(zp false [3,9,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1201,(zp true [7,41,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1885,(zp true [19,59,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1350 94),(zp true [11,26,35] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2205,(zp true [22,35,41] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1003,(zp true [31,62] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1572,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z321,(zb 42 2 (by decide)),Z321,Z321⟩,⟨(R u94 Z1141 94),(zp true [7,21,25] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z489,(zp true [7,28] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1233,(zp true [11,14,21] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R u38 Z1967 38),(zp true [21,26,31] [] 0 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u126 Z2984 126),(zp false [6,17,53] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 Z779 16),(zp true [19,31] [32] 0 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1398,(zp true [11,35,38] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.2.1.2.1,(zp true [25,28,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3236,(zp false [20,23,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u126 (R u112 (zu 63 1 [61,47,31] (by decide)) 112) 126),(zp false [23,33,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z904,(zp true [22,35] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1423,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z184,(zb 26 1 (by decide)),Z184,Z184⟩,⟨(R Z1041 u92 92),(zp true [7,11,26] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1592,(zp true [14,19,38] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z354,(zb 51 5 (by decide)),Z354,Z354⟩,⟨Z1166,(zp true [7,25,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk43.1.1.2.2.2.1,(zp true [19,21,41] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2801,(zp false [5,9,51] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1286,(zp true [11,21,22] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u56 Z2055 56),(zp true [21,38,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3063,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 1 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z936,(zp true [26,41] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1477,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 31 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1093,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1613,(zp true [14,22,35] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.2.1.1,(zp false [51,54] [40] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z385,(m.conC 8 (by decide)),Z385,Z385⟩,⟨Z1188,(zp true [7,28,62] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1862,(zp true [19,31,35] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2851 56),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1322,(zp true [11,22,41] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,26,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z3102 u92 92),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z87,(zb 14 0 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z87⟩,⟨Z988,(zp true [31,35] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1503,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk49.1.1.1.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 38 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1126 94),(zp true [7,14,62] [] 0 0 (by decide)),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u16 Z1642 16),(zp true [14,26,38] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2677 u120 120),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,14] [16] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u56 Z1210 56),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1890,(zp true [21,22,31] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2942,(zp false [5,30,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z724,(zp true [14,31] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1357 u92 92),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.1.1.1,(zp true [22,38,59] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 (R u94 Z3191 94) 126),(zp false [17,51,54] [] 0 0 (by decide)),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨Z161,(zb 20 2 (by decide)),Z161,Z161⟩,⟨Z1007,(zp true [35,62] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1576,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨bk113.1.2.1.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z332,(zb 44 1 (by decide)),Z332,Z332⟩,⟨Z1150,(zp true [7,21,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u38 Z1742 38),(zp true [14,35,41] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z501,(zp true [7,35] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1248,(zp true [11,14,28] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨Z2018,(zp true [21,26,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u126 Z2991 126),(zp false [6,51,54] [] 0 0 (by decide)),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [19,41] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1404,(zp true [11,38,41] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [25,31,38] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3258 u111 111),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 0 1 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z908,(zp true [25,31] [16] 0 0 (by decide)),Z908,Z908⟩,⟨Z1427,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk45.1.2.2.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z188,(zb 27 0 (by decide)),Z188,Z188⟩,⟨Z1057,(zp true [7,11,38] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1601,(zp true [14,21,22] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,51] [40] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 55 2 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1176,(zp true [7,26,28] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,22,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2834 u120 120),(zp false [5,9,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z565,(zp true [11,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1301,(zp true [11,21,31] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u56 (R u38 Z2065 38) 56),(zp true [22,25,26] [] 0 0 (by decide)),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z3073,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 7 3 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z958,(zp true [28,31] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R Z1488 u30 30),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk45.2.1.2.1.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1098,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1617,(zp true [14,22,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2628,(zp false [3,5,9] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z392,(m.conC 0 (by decide)),Z392,Z392⟩,⟨Z1192,(zp true [7,31,59] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1867,(zp true [19,31,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u56 Z2857 56),(zp false [5,20,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,35] [32] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1330 u30 30),(zp true [11,25,28] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2176,(zp true [22,28,41] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z992,(zp true [31,38] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R u126 (R u94 Z1549 94) 126),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨bk49.1.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 38 4 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u94 Z1132 94),(zp true [7,19,26] [] 0 0 (by decide)),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u94 Z1653 94),(zp true [14,28,31] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2681,(zp false [3,18,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z472,(zp true [7,19] [16] 1 0 (by decide)),Z472,Z472⟩,⟨(R u56 Z1216 56),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u38 Z1950 38),(zp true [21,22,59] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2961,(zp false [5,39,53] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨Z764,(zp true [14,41] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1365,(zp true [11,28,41] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.2,(zp true [22,59,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 (R u94 Z3199 94) 126),(zp false [18,23,51] [] 0 0 (by decide)),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨Z166,(zb 21 1 (by decide)),Z166,Z166⟩,⟨Z1021,(zp true [38,62] [16] 1 0 (by decide)),Z1021,Z1021⟩,⟨Z1580,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨(R u113 Z2521 113),(zp false [5,20] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,(m.conC 10 (by decide)),Z340,Z340⟩,⟨Z1154,(zp true [7,22,25] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1771,(zp true [14,38,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u56 (R u38 Z2746 38) 56),(zp false [3,39,53] [] 0 0 (by decide)),(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,59] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1253 u120 120),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,(zp true [21,28,59] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z794 16),(zp true [21,31] [16] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1410 u92 92),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp true [25,35,38] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3264,(zp false [20,30,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u126 (zu 63 1 [62,61,59] (by decide)) 126),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,59] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1416,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.1,(zp true [25,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 24 1 (by decide)),Z176,Z176⟩,⟨Z1031,(zp true [59,62] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1585,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk49.1.2.2.2.1,(zp false [6,51] [40] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z345,(zb 48 4 (by decide)),Z345,Z345⟩,⟨Z1159,(zp true [7,22,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1781,(zp true [19,21,22] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2787,(zp false [3,53,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1267,(zp true [11,19,25] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R Z2044 u111 111),(zp true [21,31,59] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 0 4 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z926,(zp true [25,59] [16] 1 0 (by decide)),Z926,Z926⟩,⟨Z1432,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk45.1.2.1.2.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 28 2 (by decide)),Z194,Z194⟩,⟨Z1067,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1606,(zp true [14,21,38] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 57 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1181,(zp true [7,26,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1847,(zp true [19,25,38] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R u56 Z2841 56),(zp false [5,17,30] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1307,(zp true [11,21,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u112 Z2093 112),(zp true [22,25,59] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3078,(zp false [9,54,63] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 11 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z968,(zp true [28,41] [32] 0 1 (by decide)),Z968,Z968⟩,⟨(R u94 Z1494 94),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 Z2478 112),(zp true [28,41,59] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z261,(zb 35 3 (by decide)),Z261,Z261⟩,⟨Z1107,(zp true [7,14,26] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1622,(zp true [14,25,38] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R u56 Z2647 56),(zp false [3,5,63] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z404 u80 80),(zb 62 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,(zp true [7,38,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1879,(zp true [19,38,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2865 56),(zp false [5,23,54] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1341,(zp true [11,25,59] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R Z2202 u110 110),(zp true [22,31,59] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,24,63] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z998,(zp true [31,62] [16] 0 0 (by decide)),Z998,Z998⟩,⟨(R u126 (R u94 Z1560 94) 126),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨bk113.1.1.1.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z315,(zb 41 4 (by decide)),Z315,Z315⟩,⟨(R u94 Z1138 94),(zp true [7,19,59] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,28,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z484,(zp true [7,25] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1222,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨(R u38 Z1964 38),(zp true [21,25,41] [] 0 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z2972 u62 62),(zp false [5,53,63] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [19,25] [32] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1384,(zp true [11,31,41] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.1.2.2.2.1.2,(zp true [25,28,31] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3232,(zp false [18,54,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [22,28] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1420,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp true [26,28,31] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩⟩,⟨⟨Z181,(zb 25 4 (by decide)),Z181,Z181⟩,⟨Z1038,(zp true [7,11,21] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1589,(zp true [14,19,26] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z350,(zb 51 1 (by decide)),Z350,Z350⟩,⟨Z1163,(zp true [7,25,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,21,31] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2795 56),(zp false [5,9,23] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1279,(zp true [11,19,38] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2049,(zp true [21,35,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 10 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨Z932,(zp true [26,31] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1437,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1437,Z1437⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 31 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1089,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨Z1610,(zp true [14,22,26] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z380,(zb 59 0 (by decide)),Z380,Z380⟩,⟨Z1185,(zp true [7,28,38] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1856,(zp true [19,28,31] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2847 56),(zp false [5,18,23] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1315,(zp true [11,22,31] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [22,26,35] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3099,(zp false [17,18,51] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 13 2 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z984,(zp true [31,35] [16] 0 0 (by decide)),Z984,Z984⟩,⟨(R u94 Z1499 94),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp true [31,35,41] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z268,(zb 37 2 (by decide)),Z268,Z268⟩,⟨(R Z1119 u30 30),(zp true [7,14,38] [] 0 0 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u16 Z1631 16),(zp true [14,26,28] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2669,(zp false [3,9,63] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1205 56),(zp true [7,41,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1886,(zp true [21,22,25] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z676,(R (zp true [13,62] [32] 0 0 (by decide)) u78 78),Z676,Z676⟩,⟨(R u94 Z1351 94),(zp true [11,26,38] [] 0 0 (by decide)),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2206 u110 110),(zp true [22,35,59] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z139,(zb 18 3 (by decide)),Z139,Z139⟩,⟨Z1004,(zp true [35,38] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1573,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1573,Z1573⟩,⟨bk113.1.1.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z328,(zb 42 3 (by decide)),Z328,Z328⟩,⟨Z1144,(zp true [7,21,26] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,31,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z495,(zp true [7,31] [16] 1 0 (by decide)),Z495,Z495⟩,⟨Z1235,(zp true [11,14,22] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u38 Z1969 38),(zp true [21,26,38] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u126 Z2985 126),(zp false [6,23,51] [] 0 0 (by decide)),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u16 Z780 16),(zp true [19,35] [16] 1 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1400,(zp true [11,35,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.1.2.2,(zp true [25,28,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3237,(zp false [20,23,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u112 (zu 63 1 [59,47,31] (by decide)) 112),(zp false [23,39,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z905,(zp true [22,41] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1424,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1424,Z1424⟩,⟨bk107.2.2.1.1.1,(zp true [26,31,35] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 26 2 (by decide)),Z185,Z185⟩,⟨Z1042,(zp true [7,11,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1593,(zp true [14,19,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z355 16),(m.conC 3 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1167,(zp true [7,25,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,21,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2807,(zp false [5,9,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1287,(zp true [11,21,25] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R u56 Z2059 56),(zp true [21,41,59] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3065,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 4 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨Z941,(zp true [26,59] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1480,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1480,Z1480⟩,⟨bk109.2.1.2.1.1,(zp true [28,31,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 31 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1094,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1614,(zp true [14,22,38] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.1.2.2,(zp false [51,63] [40] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z386,(zb 59 3 (by decide)),Z386,Z386⟩,⟨Z1189,(zp true [7,31,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1863,(zp true [19,31,38] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2852 56),(zp false [5,20,30] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1323,(zp true [11,22,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,28,31] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3103 u92 92),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z88,(zb 14 3 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z88⟩,⟨Z989,(zp true [31,38] [16] 0 0 (by decide)),Z989,Z989⟩,⟨Z1518,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk49.1.1.1.2.2.1,(zp true [31,38,59] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 38 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 Z1129 94),(zp true [7,19,21] [] 0 0 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1643,(zp true [14,26,41] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨Z2678,(zp false [3,18,23] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z455,(zp true [7,14] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R u56 Z1211 56),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp true [21,22,35] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2946,(zp false [5,30,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1360,(zp true [11,28,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.1,(zp true [22,38,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 (R u94 Z3193 94) 126),(zp false [17,54,63] [] 0 0 (by decide)),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨Z162,(zb 20 3 (by decide)),Z162,Z162⟩,⟨Z1009,(zp true [35,62] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1577,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z334,(zb 44 4 (by decide)),Z334,Z334⟩,⟨Z1151,(zp true [7,21,38] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u38 Z1743 38),(zp true [14,35,59] [] 0 0 (by decide)),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨Z2731,(zp false [3,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z505,(zp true [7,38] [32] 0 1 (by decide)),Z505,Z505⟩,⟨(R Z1249 u120 120),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2020,(zp true [21,28,31] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2996,(zp false [9,17,20] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z788 16),(zp true [19,59] [16] 1 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1407 u92 92),(zp true [11,38,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,(zp true [25,31,41] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3260 u111 111),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z920,(zp true [25,31] [16] 1 0 (by decide)),Z920,Z920⟩,⟨Z1428,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨bk45.2.1.1.1.1,(zp true [26,31,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z189,(zb 27 1 (by decide)),Z189,Z189⟩,⟨Z1062,(zp true [7,11,41] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨Z1602,(zp true [14,21,25] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.2.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 55 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1177,(zp true [7,26,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1833,(zp true [19,22,35] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R Z2835 u120 120),(zp false [5,17,18] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1302,(zp true [11,21,35] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u56 Z2068 56),(zp true [22,25,31] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3074,(zp false [9,33,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 9 0 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z959,(zp true [28,35] [16] 1 0 (by decide)),Z959,Z959⟩,⟨(R Z1489 u30 30),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp true [28,35,62] [] 0 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1099,(zp true [7,14,19] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1618,(zp true [14,25,26] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u56 Z2633 56),(zp false [3,5,17] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z395,(m.conC 1 (by decide)),Z395,Z395⟩,⟨Z1193,(zp true [7,31,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1870,(zp true [19,35,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u56 Z2858 56),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1333 u30 30),(zp true [11,25,31] [] 0 0 (by decide)),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2177,(zp true [22,28,59] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk45.2.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z993,(zp true [31,41] [16] 1 0 (by decide)),Z993,Z993⟩,⟨(R u126 (R u94 Z1552 94) 126),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨bk49.1.1.2.1.1,(zp true [31,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zb 41 0 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1133,(zp true [7,19,28] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u94 Z1655 94),(zp true [14,28,35] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z475,(zp true [7,21] [16] 1 0 (by decide)),Z475,Z475⟩,⟨(R u56 Z1217 56),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z1955 38),(zp true [21,22,62] [] 0 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2962,(zp false [5,51,53] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z767,(zp true [14,59] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1371,(zp true [11,28,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.1,(zp true [25,26,31] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 (R u94 Z3202 94) 126),(zp false [18,23,53] [] 0 0 (by decide)),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨Z167,(zb 21 4 (by decide)),Z167,Z167⟩,⟨Z1022,(zp true [38,62] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1581,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨Z2522,(zp false [5,23] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z341,(zb 48 0 (by decide)),Z341,Z341⟩,⟨Z1155,(zp true [7,22,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1772,(zp true [14,38,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u56 (R u38 Z2750 38) 56),(zp false [3,39,54] [] 0 0 (by decide)),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z509,(zp true [7,59] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1254,(zp true [11,14,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2032,(zp true [21,28,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z798 16),(zp true [21,31] [16] 1 0 (by decide)),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1411 u92 92),(zp true [11,59,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp true [25,35,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u56 Z3269 56),(zp false [20,51,54] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u126 (R u112 (zu 63 1 [62,61,47] (by decide)) 112) 126),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1417,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk107.2.1.2.2.1.1,(zp true [25,38,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z177,(zb 24 2 (by decide)),Z177,Z177⟩,⟨Z1034,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1586,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z346,(zb 48 5 (by decide)),Z346,Z346⟩,⟨Z1160,(zp true [7,22,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1782 u102 102),(zp true [19,21,25] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2790 56),(zp false [5,6,18] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1275,(zp true [11,19,26] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R Z2046 u111 111),(zp true [21,31,62] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 4 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z927,(zp true [25,59] [32] 0 1 (by decide)),Z927,Z927⟩,⟨Z1433,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1433,Z1433⟩,⟨bk45.1.2.1.2.1,(zp true [26,38,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 30 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1068,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1607,(zp true [14,21,41] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,51] [40] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z372,(zb 57 3 (by decide)),Z372,Z372⟩,⟨Z1182,(zp true [7,26,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1849,(zp true [19,25,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2842 56),(zp false [5,17,53] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z579,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z579,Z579⟩,⟨Z1309,(zp true [11,22,25] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R (R Z2098 u102 102) u120 120),(zp true [22,25,62] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3080,(zp false [9,57,63] [] 0 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 11 5 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z979,(zp true [28,59] [16] 1 0 (by decide)),Z979,Z979⟩,⟨(R u94 Z1495 94),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp true [28,41,62] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z262 38),(zb 35 5 (by decide)),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1108,(zp true [7,14,28] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1623,(zp true [14,25,41] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨Z2648,(zp false [3,6,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z405 u80 80),(zb 62 2 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,(zp true [7,38,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1882,(zp true [19,41,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2866 56),(zp false [5,23,57] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1342,(zp true [11,25,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R Z2203 u110 110),(zp true [22,31,62] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1000,(zp true [31,62] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨(R u126 (R u94 Z1563 94) 126),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨bk113.1.1.1.2.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z318,(zb 41 5 (by decide)),Z318,Z318⟩,⟨(R u94 Z1139 94),(zp true [7,19,62] [] 0 0 (by decide)),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,31,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z485,(zp true [7,26] [16] 1 0 (by decide)),Z485,Z485⟩,⟨Z1230,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨(R u38 Z1965 38),(zp true [21,25,59] [] 0 0 (by decide)),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u126 Z2978 126),(zp false [5,57,63] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [19,26] [16] 1 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1385,(zp true [11,31,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.1,(zp true [25,28,35] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3234,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u112 (zu 63 1 [61,59,47] (by decide)) 112) 126),(zp false [23,30,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z883,(zp true [22,31] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1421,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [26,28,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩⟩,⟨⟨Z182,(zb 25 5 (by decide)),Z182,Z182⟩,⟨(R Z1039 u92 92),(zp true [7,11,22] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1590,(zp true [14,19,31] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z351,(zb 51 3 (by decide)),Z351,Z351⟩,⟨Z1164,(zp true [7,25,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,21,35] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u56 Z2796 56),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1281,(zp true [11,19,41] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R u38 Z2050 38),(zp true [21,35,62] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3047,(zp false [9,24,63] [] 0 0 (by decide)),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 11 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z933,(zp true [26,31] [32] 0 1 (by decide)),Z933,Z933⟩,⟨Z1439,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1439,Z1439⟩,⟨bk109.1.2.2.1.1,(zp true [28,31,35] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 31 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1090,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1611,(zp true [14,22,28] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.2.2.1,(R (zp false [27,54] [40] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z382,(zb 59 1 (by decide)),Z382,Z382⟩,⟨Z1186,(zp true [7,28,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1858,(zp true [19,28,41] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2849 56),(zp false [5,18,53] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,(zp true [11,22,35] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [22,26,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z3100 u92 92),(zp false [17,18,53] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 13 3 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z985,(zp true [31,35] [16] 1 0 (by decide)),Z985,Z985⟩,⟨(R u94 Z1500 94),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp true [31,35,59] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,(zb 37 3 (by decide)),Z276,Z276⟩,⟨(R Z1121 u30 30),(zp true [7,14,41] [] 0 0 (by decide)),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1632,(zp true [14,26,31] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R Z2675 u120 120),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1206,(zp true [7,59,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1887,(zp true [21,22,26] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1352 94),(zp true [11,26,41] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk43.1.2.2.2.2.2,(zp true [22,35,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z141,(zb 20 0 (by decide)),Z141,Z141⟩,⟨Z1005,(zp true [35,41] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1574,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨bk113.1.1.2.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 42 4 (by decide)),Z329,Z329⟩,⟨Z1148,(zp true [7,21,28] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z499,(zp true [7,31] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1239,(zp true [11,14,25] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z1996,(zp true [21,26,41] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2986,(zp false [6,23,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u16 Z782 16),(zp true [19,38] [16] 1 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,(zp true [11,35,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.1,(zp true [25,28,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3246,(zp false [20,23,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z906,(zp true [22,59] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1425,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1425,Z1425⟩,⟨bk45.1.2.2.2.2.2,(zp true [26,31,38] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z186,(zb 26 4 (by decide)),Z186,Z186⟩,⟨Z1044,(zp true [7,11,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1597,(zp true [14,19,59] [] 0 0 (by decide)),Z1597,Z1597⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z356,(zb 55 0 (by decide)),Z356,Z356⟩,⟨Z1168,(zp true [7,25,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,21,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2829,(zp false [5,9,54] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1292,(zp true [11,21,26] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u56 (R u38 Z2061 38) 56),(zp true [21,41,62] [] 0 0 (by decide)),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨Z3067,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 5 2 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z956,(zp true [26,59] [32] 0 1 (by decide)),Z956,Z956⟩,⟨Z1481,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1481,Z1481⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp true [28,31,62] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 11 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1095,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1615,(zp true [14,22,41] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.2.2.2,(zp false [51,63] [46] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z389,(zb 59 4 (by decide)),Z389,Z389⟩,⟨Z1190,(zp true [7,31,38] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1864,(zp true [19,31,41] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u56 Z2853 56),(zp false [5,20,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1327,(zp true [11,22,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2155,(zp true [22,28,35] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z3104 u92 92),(zp false [17,20,30] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 14 4 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z990,(zp true [31,38] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R u94 Z1546 94),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨bk49.1.1.1.1.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨(R Z296 u102 102),(zb 38 2 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u94 Z1130 94),(zp true [7,19,22] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u16 Z1644 16),(zp true [14,26,59] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2679 u120 120),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z459,(zp true [7,14] [32] 0 0 (by decide)),Z459,Z459⟩,⟨(R u56 Z1214 56),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,22,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2949,(zp false [5,33,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,38] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1361,(zp true [11,28,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.1.2.2.1.2.1,(zp true [22,41,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u126 Z3195 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z164,(zb 20 5 (by decide)),Z164,Z164⟩,⟨Z1016,(zp true [38,41] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1578,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z335,(zb 44 5 (by decide)),Z335,Z335⟩,⟨Z1152,(zp true [7,21,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u38 Z1744 38),(zp true [14,35,62] [] 0 0 (by decide)),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨Z2734,(zp false [3,33,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,41] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1251 u120 120),(zp true [11,14,35] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2021,(zp true [21,28,35] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2999,(zp false [9,17,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z789 16),(zp true [19,59] [32] 0 1 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp true [25,31,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3261 u111 111),(zp false [20,30,51] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 2 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z921,(zp true [25,31] [32] 0 0 (by decide)),Z921,Z921⟩,⟨Z1429,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1429,Z1429⟩,⟨bk45.1.2.2.1.1,(zp true [26,35,38] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z191,(zb 27 3 (by decide)),Z191,Z191⟩,⟨Z1063,(zp true [7,11,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1603,(zp true [14,21,26] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z365,(m.conC 9 (by decide)),Z365,Z365⟩,⟨Z1178,(zp true [7,26,35] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1837,(zp true [19,22,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2836 u120 120),(zp false [5,17,20] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1304,(zp true [11,21,38] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u112 Z2080 112),(zp true [22,25,35] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3075,(zp false [9,51,53] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 9 3 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z960,(zp true [28,35] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R Z1490 u30 30),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [28,38,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1101,(zp true [7,14,21] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1619,(zp true [14,25,28] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R u56 Z2639 56),(zp false [3,5,20] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z398,(m.conC 7 (by decide)),Z398,Z398⟩,⟨Z1194,(zp true [7,35,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1875,(zp true [19,35,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2859 56),(zp false [5,23,33] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u94 Z1338 94),(zp true [11,25,35] [] 0 0 (by decide)),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2178,(zp true [22,31,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,23,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z994,(zp true [31,41] [32] 0 1 (by decide)),Z994,Z994⟩,⟨(R u126 (R u94 Z1554 94) 126),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨bk49.1.1.2.2.2.2,(zp true [35,38,41] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z300,(zb 41 1 (by decide)),Z300,Z300⟩,⟨Z1134,(zp true [7,19,31] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1660,(zp true [14,28,38] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z478,(zp true [7,21] [32] 0 1 (by decide)),Z478,Z478⟩,⟨(R u56 Z1219 56),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u38 Z1956 38),(zp true [21,25,26] [] 0 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R Z2968 u62 62),(zp false [5,51,63] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [14,62] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1381,(zp true [11,28,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.1.2.1.2,(zp true [25,26,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 (R Z3205 u110 110) 126),(zp false [18,23,63] [] 0 0 (by decide)),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z172,(zb 23 0 (by decide)),Z172,Z172⟩,⟨Z1025,(zp true [41,59] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1582,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk49.1.2.2.1.1,(zp false [5,53] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z342,(zb 48 1 (by decide)),Z342,Z342⟩,⟨Z1156,(zp true [7,22,28] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R Z1778 u102 102),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u126 Z2769 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,62] [16] 1 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1255,(zp true [11,14,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2035,(zp true [21,31,35] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,31] [32] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1412,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.1.2.2.1,(zp true [25,35,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3271,(zp false [20,54,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u126 (zu 63 1 [62,61,31] (by decide)) 126),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1418,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk107.2.1.2.1.1,(zp true [25,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z178,(zb 24 3 (by decide)),Z178,Z178⟩,⟨(R Z1036 u92 92),(zp true [7,11,14] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1587,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,27] [46] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z347,(zb 50 2 (by decide)),Z347,Z347⟩,⟨Z1161,(zp true [7,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1784,(zp true [19,21,26] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 Z2792 56),(zp false [5,6,23] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1276,(zp true [11,19,31] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R Z2047 u111 111),(zp true [21,35,38] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z930,(zp true [25,62] [16] 1 0 (by decide)),Z930,Z930⟩,⟨Z1434,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1434,Z1434⟩,⟨bk45.2.1.1.2.2.2,(zp true [26,41,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1070,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1608,(zp true [14,21,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 57 4 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1183,(zp true [7,28,31] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1850,(zp true [19,26,31] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2844 56),(zp false [5,17,54] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1310,(zp true [11,22,26] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,26,28] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3089,(zp false [17,18,23] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 13 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z980,(zp true [28,59] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R u94 Z1497 94),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp true [28,59,62] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z263 38),(zb 37 0 (by decide)),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1111,(zp true [7,14,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1625,(zp true [14,25,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2652,(zp false [3,9,39] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z406,(zb 62 3 (by decide)),Z406,Z406⟩,⟨Z1199,(zp true [7,38,62] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1884,(zp true [19,41,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2893,(zp false [5,23,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1343,(zp true [11,26,31] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨(R Z2204 u110 110),(zp true [22,35,38] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 18 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1002,(zp true [31,62] [32] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨bk113.1.1.1.1.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z320,(zb 42 0 (by decide)),Z320,Z320⟩,⟨Z1140,(zp true [7,21,22] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [14,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z488,(zp true [7,28] [16] 1 0 (by decide)),Z488,Z488⟩,⟨Z1232,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1232,Z1232⟩,⟨(R u38 Z1966 38),(zp true [21,25,62] [] 0 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u126 Z2983 126),(zp false [6,17,23] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z778 16),(zp true [19,28] [16] 1 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1397,(zp true [11,31,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(zp true [25,28,38] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3235,(zp false [20,23,30] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (zu 63 1 [61,59,31] (by decide)) 126),(zp false [23,30,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z894,(zp true [22,31] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1422,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z183,(zb 26 0 (by decide)),Z183,Z183⟩,⟨(R Z1040 u92 92),(zp true [7,11,25] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1591,(zp true [14,19,35] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z353,(zb 51 4 (by decide)),Z353,Z353⟩,⟨Z1165,(zp true [7,25,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk43.1.1.2.2.2.2,(zp true [19,21,38] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u56 Z2797 56),(zp false [5,9,33] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1283,(zp true [11,19,59] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R u56 (R u38 Z2052 38) 56),(zp true [21,38,59] [] 0 0 (by decide)),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z3052,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 0 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z934,(zp true [26,38] [32] 0 1 (by decide)),Z934,Z934⟩,⟨Z1466,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 31 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1091,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1612,(zp true [14,22,31] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.2.1.2.1,(zp false [30,51] [40] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z383,(zb 59 2 (by decide)),Z383,Z383⟩,⟨Z1187,(zp true [7,28,59] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1859,(zp true [19,28,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2850 56),(zp false [5,20,23] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1321,(zp true [11,22,38] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,26,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3101 u92 92),(zp false [17,18,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 13 5 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z986,(zp true [31,35] [32] 0 0 (by decide)),Z986,Z986⟩,⟨(R u94 Z1501 94),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk49.1.1.1.1.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z285,(zb 37 4 (by decide)),Z285,Z285⟩,⟨(R u94 Z1123 94),(zp true [7,14,59] [] 0 0 (by decide)),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u16 Z1633 16),(zp true [14,26,35] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2676 u120 120),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1208 56),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,(zp true [21,22,28] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z696 u30 30),(zp true [14,28] [32] 0 1 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1353,(zp true [11,26,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk43.1.2.2.2.1.2,(zp true [22,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u126 (R u94 Z3188 94) 126),(zp false [17,30,63] [] 0 0 (by decide)),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨Z159,(zb 20 1 (by decide)),Z159,Z159⟩,⟨Z1006,(zp true [35,59] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1575,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1575,Z1575⟩,⟨bk113.1.1.2.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z331,(zb 44 0 (by decide)),Z331,Z331⟩,⟨Z1149,(zp true [7,21,31] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1731,(zp true [14,35,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z500,(zp true [7,35] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1244,(zp true [11,14,26] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2017,(zp true [21,26,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2989 126),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [19,41] [16] 1 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,(zp true [11,35,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.2,(zp true [25,31,35] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3255,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 0 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z907,(zp true [22,62] [16] 1 0 (by decide)),Z907,Z907⟩,⟨Z1426,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1426,Z1426⟩,⟨bk45.1.2.2.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨Z187,(zb 26 5 (by decide)),Z187,Z187⟩,⟨Z1056,(zp true [7,11,35] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1599,(zp true [14,19,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 55 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1175,(zp true [7,25,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,22,25] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2833,(zp false [5,9,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1293,(zp true [11,21,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u38 Z2062 38),(zp true [21,59,62] [] 0 0 (by decide)),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z3070,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 6 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨Z957,(zp true [28,31] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R Z1487 u30 30),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp true [28,35,41] [] 0 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 33 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1096,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1616,(zp true [14,22,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.1.1.2.1,(zp false [54,63] [40] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z391,(zb 59 5 (by decide)),Z391,Z391⟩,⟨Z1191,(zp true [7,31,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1866,(zp true [19,31,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u56 Z2855 56),(zp false [5,20,54] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z618,(R (zp true [13,35] [16] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R Z1328 u30 30),(zp true [11,25,26] [] 0 0 (by decide)),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2175,(zp true [22,28,38] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3105,(zp false [17,20,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 15 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z991,(zp true [31,38] [32] 0 0 (by decide)),Z991,Z991⟩,⟨(R u94 Z1547 94),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk49.1.1.2.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zb 38 3 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1131,(zp true [7,19,25] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R Z1647 u30 30),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R Z2680 u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z471,(zp true [7,14] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1215,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R Z1939 u102 102),(zp true [21,22,41] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2960,(zp false [5,33,63] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z750,(zp true [14,38] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1362,(zp true [11,28,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.1.2.2,(zp true [22,41,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u126 (R u94 Z3197 94) 126),(zp false [18,23,30] [] 0 0 (by decide)),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨Z165,(zb 21 0 (by decide)),Z165,Z165⟩,⟨Z1019,(zp true [38,59] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1579,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,39] [46] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z336,(m.conC 4 (by decide)),Z336,Z336⟩,⟨Z1153,(zp true [7,21,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1755,(zp true [14,38,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u56 (R u38 Z2737 38) 56),(zp false [3,39,51] [] 0 0 (by decide)),(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1252 u120 120),(zp true [11,14,38] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,(zp true [21,28,38] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z791 16),(zp true [21,25] [32] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1409 u92 92),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp true [25,31,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3263 u111 111),(zp false [20,30,53] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 2 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z923,(zp true [25,38] [32] 0 1 (by decide)),Z923,Z923⟩,⟨Z1430,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1430,Z1430⟩,⟨bk45.1.2.2.1.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z192,(zb 28 0 (by decide)),Z192,Z192⟩,⟨Z1064,(zp true [7,11,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1604,(zp true [14,21,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 55 4 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1179,(zp true [7,26,38] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1840,(zp true [19,22,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2837 u120 120),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z573,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z573,Z573⟩,⟨Z1305,(zp true [11,21,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2082,(zp true [22,25,38] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3076,(zp false [9,51,63] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 9 4 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z962,(zp true [28,38] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1492,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1492,Z1492⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [28,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z244,(zb 35 1 (by decide)),Z244,Z244⟩,⟨Z1102,(zp true [7,14,22] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1620,(zp true [14,25,31] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R u56 Z2645 56),(zp false [3,5,39] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z400 u80 80),(zb 62 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1195,(zp true [7,35,59] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1876,(zp true [19,35,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2861 56),(zp false [5,23,51] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 Z1339 94),(zp true [11,25,38] [] 0 0 (by decide)),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2179,(zp true [22,31,38] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z996,(zp true [31,59] [16] 1 0 (by decide)),Z996,Z996⟩,⟨(R u94 Z1556 94),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u49 Z2505 49),(zp true [35,38,59] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,(zb 41 2 (by decide)),Z309,Z309⟩,⟨(R u94 Z1135 94),(zp true [7,19,35] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u94 Z1666 94),(zp true [14,28,41] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨bk49.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z480,(zp true [7,22] [32] 0 1 (by decide)),Z480,Z480⟩,⟨(R u56 Z1220 56),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z1960 38),(zp true [21,25,28] [] 0 0 (by decide)),(R u38 Z1960 38),(R u38 Z1960 38)⟩,⟨Z2970,(zp false [5,53,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [19,21] [16] 1 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1382,(zp true [11,31,35] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R u43 Z2225 43),(zp true [25,26,41] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3211,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z173,(zb 23 1 (by decide)),Z173,Z173⟩,⟨Z1027,(zp true [41,62] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1583,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,54] [40] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z343,(zb 48 2 (by decide)),Z343,Z343⟩,⟨Z1157,(zp true [7,22,31] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R Z1779 u102 102),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u126 Z2778 126),(zp false [3,39,63] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,62] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1258,(zp true [11,19,21] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2041,(zp true [21,31,38] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,20,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,31] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1414,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨bk43.2.2.1.1.1,(zp true [25,35,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u56 Z3273 56),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
