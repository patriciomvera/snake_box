import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s28021 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212987236382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040419471) (lf 1116976278525181976) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 900822184887844922) (lf 1745107) (lf 1745107)) (node (lf 8121131065) (lf 87970862792724) (lf 8121131065) (lf 8121131065))) (node (node (lf 13624254603) (lf 954865386523361338) (lf 13624254603) (lf 13624254603)) (node (lf 35737953443865) (lf 109955995140124) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 9150593979034708475980) (lf 1007709) (lf 1007709)) (node (lf 3375385) (lf 1098986071956291652) (lf 3375385) (lf 3375385))) (node (node (lf 1677910023) (lf 2953019408) (lf 1677910023) (lf 1677910023)) (node (lf 1614019) (lf 8265042151815214858270) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8707529810309797806088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244369) (lf 936852081955274808) (lf 3244369) (lf 3244369))) (node (node (lf 303139) (lf 1144024264971190288) (lf 303139) (lf 303139)) (node (lf 59928820162629) (lf 1008908577555300396) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941739) (lf 936836692819181580) (lf 1941739) (lf 1941739)) (lf 107214597963792))) (node (node (node (lf 1089541) (lf 1116982328389730334) (lf 1089541) (lf 1089541)) (node (lf 4094058533) (lf 9150539907251877609496) (lf 4094058533) (lf 4094058533)) (node (lf 9003002017000365523092) (lf 9371864826031473524794) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 855765297222058004) (lf 2056379) (lf 2056379))) (node (node (lf 112159649513604) (lf 123158389325888) (lf 112159649513604) (lf 112159649513604)) (node (lf 138001394393259) (lf 1117004865827602460) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056347) (lf 1004417075240370184) (lf 2056347) (lf 2056347)) (node (lf 3490079) (lf 9002812838871671652388) (lf 3490079) (lf 3490079))) (node (node (lf 10330573011789929414664) (lf 1008893184392282128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377247941) (lf 100059182366760) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 8781397851398063046664) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 8707800054874742849596) (lf 3375457) (lf 3375457))) (node (node (lf 125355399856260) (lf 83567178907672) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306960629901) (lf 954875276826345516) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 6936741460621285212172) (lf 16040911055) (lf 16040911055)) (lf 136347495456784))) (node (node (node (lf 13221798021) (lf 10939269164) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950966112276) (lf 102258474024988) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2023635) (lf 927853678659469376) (lf 2023635) (lf 2023635)) (node (lf 8523800687) (lf 1062939682751217700) (lf 8523800687) (lf 8523800687))) (node (node (lf 13892837519) (lf 1144026463994478627) (lf 13892837519) (lf 13892837519)) (node (lf 35738221912093) (lf 1116979577059868702) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 122608298491966) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 8707800041680603316260) (lf 3424567) (lf 3424567))) (node (node (lf 3959660571) (lf 112155286667280) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 112155286831144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 8781496930589865377800) (lf 66527500738633) (lf 66527500738633)) (lf 3309933)) (node (node (lf 57727112224777) (lf 954846689523728408) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 7527109351664846848054) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941713) (lf 7674692288364302270476) (lf 1941713) (lf 1941713)) (lf 918841536568459288))) (node (node (node (lf 40133852274697) (lf 918841538581725238) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362543159) (lf 139646432804892) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 8265060189303468556360) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 855781796473192498) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 1144037463741677664) (lf 1220629) (lf 1220629)) (node (lf 140200551866551) (lf 8264961087021922041886) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 7010393326728413020168) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 7231970447087142141994) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 918836583665713168) (lf 1302559) (lf 1302559)) (node (lf 128107132035209) (lf 1144027563506122792) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 6051198665889813790732) (lf 7449960491) (lf 7449960491)) (lf 3359103)) (node (node (lf 59926403915789) (lf 7379517368183718068248) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 1062937482520002574) (lf 2023543) (lf 2023543)) (lf 107214866432028)))) (node (node (node (node (lf 1335429) (lf 86865713848350) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 7822320290746845429784) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1008908577555349562) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 1071944682177413140) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 13624500363) (lf 1116994973108994106) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 123151745286172) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 9371900865823608832078) (lf 1007691) (lf 1007691)) (node (lf 3490073) (lf 1099008062188847212) (lf 3490073) (lf 3490073))) (node (node (lf 3691241495) (lf 109955994845200) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 8265060166213724373022) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 87970057486344) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 882809985133166648) (lf 3473749) (lf 3473749))) (node (node (lf 1351843) (lf 1144026463994478608) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 112155286831148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 1098966279404814348) (lf 1941709) (lf 1941709)) (lf 10939269136))) (node (node (node (lf 2483134469) (lf 1144021518340046878) (lf 2483134469) (lf 2483134469)) (node (lf 7852154917) (lf 9372062965723380514840) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 8265096210403906191418) (lf 729111) (lf 729111)) (node (lf 16846315707) (lf 9002857866071852417044) (lf 16846315707) (lf 16846315707))) (node (node (lf 43431850270731) (lf 139651063988288) (lf 43431850270731) (lf 43431850270731)) (node (lf 9224227824150619963546) (lf 1117005965339246620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 738667310273036300) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 1044925280483213348) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560971784) (lf 102258474024976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 112155286667304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 6936777487219280986120) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 8781713131959281877052) (lf 3490145) (lf 3490145))) (node (node (lf 12282290311) (lf 954846689523630104) (lf 12282290311) (lf 12282290311)) (node (lf 8707854107422429315212) (lf 954876376337989676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 8781415867995595816972) (lf 1958095) (lf 1958095)) (lf 139646432993296))) (node (node (node (lf 2617368583) (lf 112163272884268) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930791) (lf 123151745089564) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 1144026463994478656) (lf 2023623) (lf 2023623)) (node (lf 1148555360443678942) (lf 91270202982438) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 44531361898505) (lf 954876383787122766) (lf 44531361898505) (lf 44531361898505)) (node (lf 35738356244535) (lf 900806791724892190) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827023) (lf 122606552809508) (lf 1827023) (lf 1827023)) (node (lf 3506491) (lf 6936741474914936373286) (lf 3506491) (lf 3506491))) (node (node (lf 12550660251) (lf 136347495268368) (lf 12550660251) (lf 12550660251)) (node (lf 57729259986953) (lf 136347495432232) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 8560226073697495678984) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342703)) (node (node (lf 10994736881380117200906) (lf 819738698689380376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 9150422830154240180278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 7674701295563557027852) (lf 16443662515) (lf 16443662515)) (lf 1008895936929988632))) (node (node (node (lf 79791760605869319544422404) (lf 1008906383028650038) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737953558569) (lf 918834384642424860) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 9371873840927309676616) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 107762877497400) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 83565836697616) (lf 5704491029) (lf 5704491029)) (node (lf 12819292319) (lf 7527109338470707314718) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 8781496949281563050026) (lf 3424585) (lf 3424585))) (node (node (lf 10551960982613777367054) (lf 1144016568389681168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262138234951729288) (lf 1144037459110920232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 6936642381429482881036) (lf 15906726059) (lf 15906726059)) (lf 3211649)) (node (node (lf 1564843) (lf 9150404799263056248856) (lf 1564843) (lf 1564843)) (node (lf 14027448525) (lf 8265060179407863906358) (lf 14027448525) (lf 14027448525)) (node (lf 16712130803) (lf 765690005736996878) (lf 16712130803) (lf 16712130803)) (lf 109964249595932)))) (node (node (node (node (lf 1335431) (lf 900827138461597726) (lf 1335431) (lf 1335431)) (node (lf 1089973376620322978) (lf 7822338305145354944536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 7822320309438543102010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708339416) (lf 6936714443421567451156) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 24740957921293) (lf 109962102112320) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 927851479636181020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 9150593983432754987092) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 6936741473815424745508) (lf 3440925) (lf 3440925))) (node (node (lf 12282175639) (lf 123151744991248) (lf 12282175639) (lf 12282175639)) (node (lf 46734412128261) (lf 9150512888952648220702) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1062937482117349384) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 1062977062656868408) (lf 3424599) (lf 3424599))) (node (node (lf 1351717) (lf 1008922871206674448) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 136347495432236) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 7010501415318493364236) (lf 69826438291535) (lf 69826438291535)) (lf 112163272884240))) (node (node (node (lf 10000343173) (lf 13086752808) (lf 10000343173) (lf 10000343173)) (node (lf 7852236857) (lf 900806791724777500) (lf 7852236857) (lf 7852236857)) (node (lf 974871) (lf 9371954898024021098554) (lf 974871) (lf 974871)) (node (lf 16443482301) (lf 765702107344224292) (lf 16443482301) (lf 16443482301))) (node (node (lf 43432789794823) (lf 1008916280780783688) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362575931) (lf 1144030862041055260) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 882782498349154316) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 7010609514903689986084) (lf 3391789) (lf 3391789))) (node (node (lf 972865490711134356) (lf 113254932480016) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5302198343) (lf 136347495268392) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 936823494652919816) (lf 15638257863) (lf 15638257863)) (lf 3309923)) (node (node (lf 31338833174565) (lf 6715326495137909162008) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806735) (lf 1008922871206674476) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960233) (lf 882782497342423052) (lf 16040960233) (lf 16040960233)) (lf 878288798956634136))) (node (node (node (lf 10134610055) (lf 123158389325868) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 102258474057756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1144027563506122816) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 93469226237994) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1225023080250851340) (lf 1008922875703066708) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 69823350956087) (lf 1008893184392396830) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288977) (lf 122608297689144) (lf 6510288977) (lf 6510288977)) (node (lf 3408193) (lf 8560136018197622521894) (lf 3408193) (lf 3408193))) (node (node (lf 33537051025429) (lf 900819985864507408) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729796874249) (lf 1008916274136809512) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 8781695088973470040072) (lf 15638257865) (lf 15638257865)) (lf 3408249)) (node (node (lf 33538124898341) (lf 918817891967926296) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 954863182198341686) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 8781587004781436207116) (lf 8121131093) (lf 8121131093)) (lf 1144021517937393688))) (node (node (node (lf 109960357789828) (lf 1144014371850010678) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524279136297) (lf 1116992771199516700) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 9371954905720602493000) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 855787294031331388) (lf 3162383) (lf 3162383))) (node (node (lf 954846693886673028) (lf 900803493189845008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019321196298398) (lf 9371783745845017919518) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990887) (lf 720657313366704136) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 855781789896474674) (lf 3391821) (lf 3391821))) (node (node (lf 8191210140627843072142) (lf 116553870213136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302231115) (lf 927841584031383596) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 8781316788803793485836) (lf 15772246187) (lf 15772246187)) (lf 10938974224)) (node (node (lf 1368207) (lf 7527109335172172431384) (lf 1368207) (lf 1368207)) (node (lf 123709085556937) (lf 9150512902146787754038) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 7674692289463813898254) (lf 17114783987) (lf 17114783987)) (lf 116559171977244)))) (node (node (node (node (lf 1597579) (lf 954870333990141982) (lf 1597579) (lf 1597579)) (node (lf 4094107699) (lf 7822347312344609701912) (lf 4094107699) (lf 4094107699)) (node (lf 134704470204565) (lf 7600977394952135344186) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332411) (lf 6936777493816350752788) (lf 8255332411) (lf 8255332411))) (node (node (lf 42334217805837) (lf 113262784528448) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916399648939) (lf 1144024264971190300) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 630578720192692232) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 8781415881189735350308) (lf 3359007) (lf 3359007))) (node (node (lf 12282159239) (lf 86865713807376) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7674584199774221926408) (lf 16443613413) (lf 16443613413)) (node (lf 3440987) (lf 8707718990081450033212) (lf 3440987) (lf 3440987))) (node (node (lf 88255274378863047984037892) (lf 1144037459110920208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 1008916274136809516) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740300070990) (lf 8781388846397831544844) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 123156241842192))) (node (node (node (lf 11074117765) (lf 139651063988264) (lf 11074117765) (lf 11074117765)) (node (lf 4093943829) (lf 1116979577059786780) (lf 4093943829) (lf 4093943829)) (node (lf 1777863) (lf 954873077803057216) (lf 1777863) (lf 1777863)) (node (lf 137454792966332) (lf 855774099891798052) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 113810124955787) (lf 954875282128011340) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124061) (lf 86864371712030) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 122606553661476) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 8707709969688055742500) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 100059182366736) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 102258876825640) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 7010609499510527197192) (lf 15503777959) (lf 15503777959)) (lf 3342697)) (node (node (lf 57728185999399) (lf 83565836828696) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 1144037459110920236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958121) (lf 1071933684510556172) (lf 1958121) (lf 1958121)) (lf 878304192119652376))) (node (node (node (lf 13745036271623) (lf 107214598045750) (lf 13745036271623) (lf 13745036271623)) (node (lf 1107989974220161174) (lf 113254932512796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 1117015860944044096) (lf 5973385241) (lf 5973385241)) (node (lf 8120967233) (lf 1062942981286101034) (lf 8120967233) (lf 8120967233))) (node (node (lf 10403094675) (lf 1144030866671910996) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 819741997895434270) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 6051162634893771505672) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 882798990016839722) (lf 3522881) (lf 3522881))) (node (node (lf 10478164998020038606868) (lf 1116992771199516688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485861384) (lf 1008918473160097832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117020816129425608) (lf 639588116658765836) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539321)) (node (node (lf 59927477723179) (lf 1116976278525018136) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 7527172402059630149686) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 6936642382528994508814) (lf 16712114389) (lf 16712114389)) (lf 13086588956))) (node (node (node (lf 2885804043) (lf 900827140340645946) (lf 2885804043) (lf 2885804043)) (node (lf 8120705081) (lf 954865381221548060) (lf 8120705081) (lf 8120705081)) (node (lf 16711884953) (lf 9371873843126332932172) (lf 16711884953) (lf 16711884953)) (node (lf 3408145) (lf 1062953976402378814) (lf 3408145) (lf 3408145))) (node (node (lf 116558434312324) (lf 1116976278524854288) (lf 116558434312324) (lf 116558434312324)) (node (lf 1441187619047702584) (lf 954849988058808350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 6936642379230459625480) (lf 1925283) (lf 1925283)) (node (lf 3408207) (lf 9002857882564526833714) (lf 3408207) (lf 3408207))) (node (node (lf 123156108132504) (lf 918844280247222288) (lf 123156108132504) (lf 123156108132504)) (node (lf 15772278987) (lf 102258876825644) (lf 15772278987) (lf 15772278987)) (node (lf 59930162339885) (lf 87970325921804) (lf 59930162339885) (lf 59930162339885)) (lf 107212987154448)) (node (node (lf 1958031) (lf 9371783742546483036184) (lf 1958031) (lf 1958031)) (node (lf 1008921229322191048) (lf 9371900852629469298742) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 738678309751390228) (lf 16577781943) (lf 16577781943)) (lf 136350381572124))))) (node (node (node (node (node (lf 1106053) (lf 89620801224734) (lf 1106053) (lf 1106053)) (node (lf 16040583335) (lf 1143997876692058136) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 918836583665762362) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 846764700808478740) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403045515) (lf 954870335869190202) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023593) (lf 112155286831132) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 9371954907919625748556) (lf 761883) (lf 761883)) (node (lf 3408153) (lf 1062963872007028816) (lf 3408153) (lf 3408153))) (node (node (lf 3691192343) (lf 100059182235664) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 9150485867354883948574) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8781316786604770230280) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 1044938474622779448) (lf 3375445) (lf 3375445))) (node (node (lf 319523) (lf 927853678659469328) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 1116994970222805036) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 1044923083876270092) (lf 15906726093) (lf 15906726093)) (lf 102265520603152))) (node (node (node (lf 872488965) (lf 1116979577060089886) (lf 872488965) (lf 872488965)) (node (lf 4094058517) (lf 9371900836136794882072) (lf 4094058517) (lf 4094058517)) (node (lf 778329) (lf 7822347331036307374138) (lf 778329) (lf 778329)) (node (lf 17114816755) (lf 936830091722686484) (lf 17114816755) (lf 17114816755))) (node (node (lf 13691363466) (lf 136350381572160) (lf 13691363466) (lf 13691363466)) (node (lf 105015911211163) (lf 1144026463994478620) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 950340894631034892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 846766893926121508) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028832560988180) (lf 1116979577059786768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747289221) (lf 102258474057768) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 765686707202113544) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 8781587031169715273788) (lf 3408225) (lf 3408225))) (node (node (lf 10847144904496058220550) (lf 900803493189877784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 1008918473160097836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958119) (lf 7010528436916257636364) (lf 1958119) (lf 1958119)) (lf 136352529055760))) (node (node (node (lf 7231862348606289805445) (lf 4496818220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11363716799950563344404) (lf 4295295004) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1728663) (lf 954875276826345536) (lf 1728663) (lf 1728663)) (node (lf 8523735103) (lf 1071946882005975076) (lf 8523735103) (lf 8523735103))) (node (node (lf 927828394254614662) (lf 1144026466477916236) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094009373) (lf 1144001175226744862) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 129756533358700) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 8707908128071660404772) (lf 3506487) (lf 3506487))) (node (node (lf 3959676955) (lf 113254932512784) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 113254932676648) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 7674701293364533772296) (lf 57731139051561) (lf 57731139051561)) (lf 3162479)) (node (node (lf 57728185999369) (lf 1008889885857480728) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 7600896327959819272246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1908945) (lf 8560136003903971360780) (lf 1908945) (lf 1908945)) (lf 927848735823216664))) (node (node (node (lf 40134926016521) (lf 927848737836482614) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655849) (lf 837769590141796380) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 9150503904843137646664) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 1062947379332612146) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 1144050655733727352) (lf 1946361877) (lf 1946361877)) (node (lf 12819325087) (lf 9150404802561591132190) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 7674692304856976687146) (lf 3342663) (lf 3342663))) (node (node (lf 10551960965571011592206) (lf 954865381221548048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769540) (lf 1008922871206674472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 6272559594774731063308) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 59927477723149) (lf 7527091320773662916632) (lf 59927477723149) (lf 59927477723149)) (node (lf 12396576851988690042896) (lf 9371846809433940754486) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 6936714440123032567822) (lf 8523817079) (lf 8523817079)) (lf 10939269148)))) (node (node (node (node (lf 1597573) (lf 89620801388574) (lf 1597573) (lf 1597573)) (node (lf 102816619585683) (lf 8265042148516679974936) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1116994970222854202) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437736) (lf 1098966279941685268) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1155085) (lf 1116999922454822970) (lf 1155085) (lf 1155085)) (node (lf 67624193466427) (lf 136347495432220) (lf 67624193466427) (lf 67624193466427)) (node (lf 614427) (lf 9150593980134220103758) (lf 614427) (lf 614427)) (node (lf 3522841) (lf 747687701855387684) (lf 3522841) (lf 3522841))) (node (node (lf 10268893331) (lf 112155286536208) (lf 10268893331) (lf 10268893331)) (node (lf 55530505183301) (lf 9150503881753393463326) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 846764700003172360) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 936853181466918968) (lf 3490133) (lf 3490133))) (node (node (lf 1368227) (lf 954876376337989648) (lf 1368227) (lf 1368227)) (node (lf 100344237589254090412032012) (lf 113254932676652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 6272631652368769122316) (lf 15906676941) (lf 15906676941)) (lf 4496818192))) (node (node (node (lf 4630618117) (lf 10939105320) (lf 4630618117) (lf 4630618117)) (node (lf 7852154901) (lf 86864103194652) (lf 7852154901) (lf 7852154901)) (node (lf 680007) (lf 9150539925943575281722) (lf 680007) (lf 680007)) (node (lf 16846250171) (lf 8707800032884510294036) (lf 16846250171) (lf 16846250171))) (node (node (lf 43431850270727) (lf 918844288233209928) (lf 43431850270727) (lf 43431850270727)) (node (lf 9224218816401005428890) (lf 1144027563506122780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321693) (lf 846753701330124812) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 1062939679261130788) (lf 3326247) (lf 3326247))) (node (node (lf 119307280490633) (lf 4295294992) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670170696942895236) (lf 113254932512808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 7674647250169005228040) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 15503646887) (lf 1008889885857382424) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898083468) (lf 1008919572671741996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 801717703244398604) (lf 17114718443) (lf 17114718443)) (lf 139651063988240))) (node (node (node (lf 4765048839) (lf 116559171977260) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 136347495235612) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 954876376337989696) (lf 1630359) (lf 1630359)) (node (lf 1148555360443547838) (lf 1044926383753330726) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 44531361882121) (lf 1008919579315667022) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356244511) (lf 918821190502809630) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 122607492333618) (lf 2089183) (lf 2089183)) (node (lf 3522875) (lf 846767993437749286) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 139646432804880) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874309) (lf 139646432968744) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 8707800026287440527368) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3482023)) (node (node (lf 12550758539) (lf 837753097467297816) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 9371783759039157452854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 8707718963693170966540) (lf 16577880243) (lf 16577880243)) (lf 1008913529116033048))) (node (node (node (lf 110511187370119) (lf 1008913531129298998) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737953558553) (lf 927841584031383580) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 9150539933640156676168) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 127554087092280) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 819738698689216528) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 7822257243650597011486) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 8781280757807751200776) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 8707718980185845383210) (lf 3457353) (lf 3457353))) (node (node (lf 86441664369572064459407374) (lf 109955995140112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769480) (lf 1144050653250650152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 7010429357724455305228) (lf 16846282987) (lf 16846282987)) (lf 3277185)) (node (node (lf 1400975) (lf 9371765728147973521432) (lf 1400975) (lf 1400975)) (node (lf 123709085573321) (lf 9150503894947532996662) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 6936741461720796839950) (lf 17114800375) (lf 17114800375)) (lf 112161125400604)))) (node (node (node (node (lf 1597575) (lf 918841536971112478) (lf 1597575) (lf 1597575)) (node (lf 1089971177395601554) (lf 8265060162915189489688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974708232082422267924) (lf 8265042167208377647162) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905574121688) (lf 9002749779680795328532) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 42333143965709) (lf 109964249595968) (lf 42333143965709) (lf 42333143965709)) (node (lf 105016045559987) (lf 954873077803057180) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 9371954912317672259668) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 7010528450110397169700) (lf 3473693) (lf 3473693))) (node (node (lf 10671546515) (lf 136347495137296) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943860034904130) (lf 9371873817837565493278) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 1098966279136378888) (lf 16443580645) (lf 16443580645)) (node (lf 3539287) (lf 1071986461069115448) (lf 3539287) (lf 3539287))) (node (node (lf 3020234789) (lf 1117009263874179088) (lf 3020234789) (lf 3020234789)) (node (lf 130305886871749) (lf 139646432968748) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740300103782) (lf 7674584201973245181964) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 113262784528400))) (node (node (node (lf 11074084997) (lf 109964249595944) (lf 11074084997) (lf 11074084997)) (node (lf 3825508373) (lf 918821190502694940) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038938879508502) (lf 9372062984415078187066) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 137455329968348) (lf 801730904363253796) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 9961376916589078724614) (lf 1117002671837872200) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35738222026797) (lf 1117015860944044060) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 1062926485121818636) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 7231970443788607258660) (lf 3375413) (lf 3375413))) (node (node (lf 972861642219094152) (lf 116553870016528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98531217785703672605851654) (lf 139646432804904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1044909887320424456) (lf 15638257831) (lf 15638257831)) (lf 3342691)) (node (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 1117009263874179116) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960209) (lf 936825693676175372) (lf 16040960209) (lf 16040960209)) (lf 89620398571544))) (node (node (node (lf 13355835527) (lf 136352529055788) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 4295327772) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 1008922871206674496) (lf 6510288981) (lf 6510288981)) (node (lf 8523817057) (lf 846770199171924010) (lf 8523817057) (lf 8523817057))) (node (node (lf 1225023080250851336) (lf 1008922877850550356) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 69823350956063) (lf 1116979577059901470) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 855787288863948860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 8707709970787567370278) (lf 3440961) (lf 3440961))) (node (node (lf 33537050976269) (lf 918834384642424848) (lf 33537050976269) (lf 33537050976269)) (node (lf 99135754527527676485877828) (lf 1117002666804314152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 720654015100207116) (lf 16712016101) (lf 16712016101)) (lf 3424633)) (node (node (lf 24741897609229) (lf 927825091356885016) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 1008906378532094006) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712114419) (lf 8707908114877520871436) (lf 16712114419) (lf 16712114419)) (lf 89620801110044))) (node (node (node (lf 109961364447366) (lf 1144021519950659638) (lf 109961364447366) (lf 109961364447366)) (node (lf 66524279136281) (lf 1144014369366392860) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 9372062992111659581512) (lf 15101272217) (lf 15101272217)) (node (lf 3293455) (lf 936852087324147772) (lf 3293455) (lf 3293455))) (node (node (lf 116558434312338) (lf 918817891967762448) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362592317) (lf 900806791725056030) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 6051198663690790535176) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 1062947375842525234) (lf 3457357) (lf 3457357))) (node (node (lf 8191210140077751713934) (lf 123151745286160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 1008906378532012076) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 738678309214519308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 4496523280)) (node (node (lf 1958055) (lf 7822257240352062128152) (lf 1958055) (lf 1958055)) (node (lf 14027432137) (lf 9371873831031705026614) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 8560136005003482988558) (lf 16577880247) (lf 16577880247)) (lf 116561319460892)))) (node (node (node (node (lf 1335443) (lf 1008895937332641822) (lf 1335443) (lf 1335443)) (node (lf 3825623077) (lf 9150512885654113337368) (lf 3825623077) (lf 3825623077)) (node (lf 9003002018649834406084) (lf 7822338323837052616762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 8707664924895688933396) (lf 2089211) (lf 2089211))) (node (node (lf 81000833945388945089052676) (lf 116559171977280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916399648923) (lf 927853678659469340) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 74772361183240) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 801730897383931940) (lf 3408159) (lf 3408159))) (node (node (lf 1253401) (lf 900806791724777488) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 9150593953745941037086) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 8781388844198808289288) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 7674728343549600366652) (lf 3490139) (lf 3490139))) (node (node (lf 11074289796) (lf 1144050653250650128) (lf 11074289796) (lf 11074289796)) (node (lf 121510062301325) (lf 1117002666804314156) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 747674507715854348) (lf 17114718443) (lf 17114718443)) (lf 123158389325840))) (node (node (node (lf 13221601413) (lf 100066497314860) (lf 13221601413) (lf 13221601413)) (node (lf 7852236837) (lf 1144001175226662940) (lf 7852236837) (lf 7852236837)) (node (lf 2023641) (lf 1008916274136809536) (lf 2023641) (lf 2023641)) (node (lf 134156258083004) (lf 882795697656070180) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 13892706443) (lf 954875284275494988) (lf 13892706443) (lf 13892706443)) (node (lf 33539064438813) (lf 86865713889310) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810645) (lf 116009886548010) (lf 1810645) (lf 1810645)) (node (lf 3522869) (lf 8781496945983028166692) (lf 3522869) (lf 3522869))) (node (node (lf 2080612379) (lf 102258474057744) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 918836583665713192) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 7674692286165279014920) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178861)) (node (node (lf 57727112241161) (lf 819738698689347608) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 1144050653250650156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958097) (lf 1098955282677432332) (lf 1958097) (lf 1958097)) (lf 89620398735384))) (node (node (node (lf 13745036271621) (lf 900819991971561526) (lf 13745036271621) (lf 13745036271621)) (node (lf 1107986125593821334) (lf 116553870049308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 1144037459110920256) (lf 6510288969) (lf 6510288969)) (node (lf 211114286383168) (lf 1098971778305130538) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 12013707411) (lf 1117015863829921888) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 7379517371482252951582) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 6272523563778688778248) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 1044928579018096682) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 1144014369366392848) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107132035269) (lf 1144026463994478632) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 6936615359831718608908) (lf 7449976939) (lf 7449976939)) (lf 3187075)) (node (node (lf 59926403964941) (lf 1143997876691894296) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 7600959378354602573878) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205973) (lf 7010429358823966933006) (lf 136905641205973) (lf 136905641205973)) (lf 100066497314844))) (node (node (node (lf 9597722763) (lf 918836589504331834) (lf 9597722763) (lf 9597722763)) (node (lf 3825541145) (lf 1008908577555300380) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 8265096220299510841420) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 1098982773421408318) (lf 3440913) (lf 3440913))) (node (node (lf 1237015) (lf 1143997876691730448) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1116979577060065310) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 7010429355525432049672) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 9003074055346641010738) (lf 3440975) (lf 3440975))) (node (node (lf 15033704606) (lf 954873077803057168) (lf 15033704606) (lf 15033704606)) (node (lf 8634004080183119200394) (lf 900822184887795756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 846764700271607820) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 10939072528)) (node (node (lf 12819194023) (lf 900803493190172696) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 9150593966940080570422) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 747685509006147604) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 136352529055772))))) (node (node (node (node (node (lf 1138821) (lf 107212987269150) (lf 1138821) (lf 1138821)) (node (lf 1071961176328683662) (lf 7527172385566955733016) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1990867) (lf 927843783054721082) (lf 1990867) (lf 1990867)) (node (lf 8121032761) (lf 882793497827508244) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624270987) (lf 1008908582051905594) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023577) (lf 113254932676636) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 9372062994310682837068) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 1062977066146562152) (lf 3424537) (lf 3424537))) (node (node (lf 2080563219) (lf 102258473926672) (lf 2080563219) (lf 2080563219)) (node (lf 1663171) (lf 9371846796239801221150) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 738678308946083848) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 1062952873400696888) (lf 3391829) (lf 3391829))) (node (node (lf 352291) (lf 954875276826345488) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 1144016568389681196) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941733) (lf 1062937482385784844) (lf 1941733) (lf 1941733)) (lf 107214866432016))) (node (node (node (lf 4630585349) (lf 1116999920575774750) (lf 4630585349) (lf 4630585349)) (node (lf 7852236851) (lf 9150593950447406153752) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 9150512904345811009594) (lf 729159) (lf 729159)) (node (lf 17114816747) (lf 1062930883168108564) (lf 17114816747) (lf 17114816747))) (node (node (lf 13691363460) (lf 136352529055808) (lf 13691363460) (lf 13691363460)) (node (lf 7010609527555859234970) (lf 954876376337989660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 87970326142988) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 855774093315080228) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252196339615170568) (lf 1144001175226662928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8412670172896167502018) (lf 4295327784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 6936741458422261956616) (lf 7449944167) (lf 7449944167)) (node (lf 3440993) (lf 8707908141265799938108) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120682653817520134) (lf 918817891967795224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1117004865827602476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 7674611223571009454092) (lf 17114718415) (lf 17114718415)) (lf 139646432731152))) (node (node (node (lf 1006706695) (lf 13086752812) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950965997588) (lf 112155286634524) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2023647) (lf 1008918473160097856) (lf 2023647) (lf 2023647)) (node (lf 115457101795695841518534718) (lf 1098968479770247204) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9346855575561) (lf 1144026463994478659) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548474) (lf 837756396002181150) (lf 1548474) (lf 1548474)) (node (lf 778271) (lf 129757338665068) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 8781713118765142343716) (lf 3359035) (lf 3359035))) (node (node (lf 10671579283) (lf 116553870049296) (lf 10671579283) (lf 10671579283)) (node (lf 57729259987013) (lf 116553870213160) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 7674728314962298044424) (lf 66527500509225) (lf 66527500509225)) (lf 3244399)) (node (node (lf 1400875) (lf 1116976278524985368) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 7822257256844736544822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130857723298000) (lf 8707709956493916209164) (lf 130857723298000) (lf 130857723298000)) (lf 954852741401444376))) (node (node (node (lf 40134926082057) (lf 954863187500105782) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655833) (lf 100059853537308) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9371864833728054919240) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 103364830920760) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 1144050657881211000) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 9371765731446508404766) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581)) (node (lf 3375433) (lf 8560136020396645777450) (lf 3375433) (lf 3375433))) (node (node (lf 10551960982613777399830) (lf 1008908577555300368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7969930299079227113608) (lf 1144030862041055272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 6567707499954620760076) (lf 16846266603) (lf 16846266603)) (lf 3408255)) (node (node (lf 11068316684945203691532) (lf 7822239225953552613400) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912858317001) (lf 7600977392753112088630) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 8707601871202370748430) (lf 8121147447) (lf 8121147447)) (lf 13086752796)))) (node (node (node (node (lf 1138823) (lf 86865915412510) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 9150485864056349065240) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 1144016568389730362) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437720) (lf 6567779561946705330196) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 42333143932939) (lf 1144016570873266234) (lf 42333143932939) (lf 42333143932939)) (node (lf 67624059232307) (lf 139646432968732) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007643) (lf 9371954909019137376334) (lf 1007643) (lf 1007643)) (node (lf 3375389) (lf 6936723459416915230756) (lf 3375389) (lf 3375389))) (node (node (lf 10671562903) (lf 113254932381712) (lf 10671562903) (lf 10671562903)) (node (lf 42336097181701) (lf 9371864810638310735902) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 936836692550746120) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 1098982770468175928) (lf 3539285) (lf 3539285))) (node (node (lf 1400995) (lf 1117005965339246608) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 116553870213164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 738667308461096972) (lf 1957999) (lf 1957999)) (lf 13086752784))) (node (node (node (lf 4630683653) (lf 13086588968) (lf 4630683653) (lf 4630683653)) (node (lf 4094107685) (lf 86864371630108) (lf 4094107685) (lf 4094107685)) (node (lf 679959) (lf 9371900854828492554298) (lf 679959) (lf 679959)) (node (lf 16846332093) (lf 9003074038853966594068) (lf 16846332093) (lf 16846332093))) (node (node (lf 43432789811215) (lf 927851487487967304) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227823600260169882) (lf 1008922871206674460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 855760900584882188) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 1071946878650089508) (lf 3162411) (lf 3162411))) (node (node (lf 720660063086346376) (lf 109955994943504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8412670172895966150788) (lf 116553870049320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 846751500763332616) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 127005875298439) (lf 1116976278524887064) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 1117005965339246636) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 846753699786588172) (lf 17114718439) (lf 17114718439)) (lf 89620398440472))) (node (node (node (lf 9597689991) (lf 116561319460908) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 139646432772124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 1008919572671742016) (lf 2023575) (lf 2023575)) (node (lf 1148555359906676926) (lf 1062940782262845478) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1224988445433233416) (lf 1117005970372755534) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 69823350956091) (lf 927828389891768350) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 103359663538232) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 1062940778772758566) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 837769590141796368) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 918844280247222312) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 8781587002582412951560) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3252619)) (node (node (lf 15772115115) (lf 83567179038744) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 900819985864589366) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 8781505939988143390732) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1116999920173121560))) (node (node (node (lf 83572078723204) (lf 1116992774085738550) (lf 83572078723204) (lf 83572078723204)) (node (lf 66524816023607) (lf 954863182198259740) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 9371900862525073948744) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 129753110380600) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235077) (lf 837753097467133968) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833759) (lf 8264979101420431556638) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 6936615357632695353352) (lf 1876131) (lf 1876131)) (node (lf 3539273) (lf 8707800044979138199594) (lf 3539273) (lf 3539273))) (node (node (lf 8191210140627843104918) (lf 112155286831120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443753096) (lf 100059853537324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819)) (lf 136352529055779)) (node (node (lf 1958059) (lf 837753097870065688) (lf 1958059) (lf 1958059)) (node (lf 14027448521) (lf 9371864823832450269238) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 846754799298215950) (lf 16712130791) (lf 16712130791)) (lf 112163272884252)))) (node (node (node (node (lf 1204363) (lf 927848736225869854) (lf 1204363) (lf 1204363)) (node (lf 1089973376418857106) (lf 9150503878454858579992) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726246480931749908) (lf 9150485882748046737466) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 765693304271880212) (lf 2056315) (lf 2056315))) (node (node (lf 42334217707533) (lf 112161125400640) (lf 42334217707533) (lf 42334217707533)) (node (lf 105016045559979) (lf 1008916274136809500) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 9372062998708729348180) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 7674611236765148987428) (lf 3490077) (lf 3490077))) (node (node (lf 12282159251) (lf 139646432673808) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 8265096195010743402526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 738665109437841416) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 1099008059235991608) (lf 3359067) (lf 3359067))) (node (node (lf 3020201989) (lf 1144030862041055248) (lf 3020201989) (lf 3020201989)) (node (lf 130305886871693) (lf 918844280247222316) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648378493627318350) (lf 8560027917512914272268) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 116559171977232))) (node (node (node (lf 13221568645) (lf 123156241842216) (lf 13221568645) (lf 13221568645)) (node (lf 7852204069) (lf 927828389891653660) (lf 7852204069) (lf 7852204069)) (node (lf 1777875) (lf 918844280247222336) (lf 1777875) (lf 1777875)) (node (lf 137455329968316) (lf 90170691354660) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 9961593089371192508422) (lf 1144024269602144328) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35738222026781) (lf 1144037459110920220) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305037) (lf 122606285078542) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 7674692301558441803812) (lf 3391797) (lf 3391797))) (node (node (lf 972865490711134344) (lf 123151745089552) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893181639) (lf 100059853537320) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1062924286098341896) (lf 16040911047) (lf 16040911047)) (lf 3178857)) (node (node (lf 57727112241189) (lf 9150296712871999160344) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 1144030862041055276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 1044912086343680012) (lf 1958125) (lf 1958125)) (lf 107212584615960))) (node (node (node (lf 13356032135) (lf 878304194132918326) (lf 13356032135) (lf 13356032135)) (node (lf 855784546461073558) (lf 109955994976284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 1117009263874179136) (lf 5973385289) (lf 5973385289)) (node (lf 8523817025) (lf 882798996190953514) (lf 8523817025) (lf 8523817025))) (node (node (lf 1225023080250834952) (lf 1117009266760155220) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 34638576148511) (lf 1144001175226777630) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890896033) (lf 5460866824533992112136) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473729) (lf 8781496947082539794470) (lf 3473729) (lf 3473729))) (node (node (lf 10478020865789331144716) (lf 954863182198259728) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99135164195684672269221896) (lf 1144024264971190312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 6051171644292049518604) (lf 15638241481) (lf 15638241481)) (lf 3449251)) (node (node (lf 59926403964965) (lf 954846689523761176) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 1116992771199598646) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662549) (lf 8781713105571002810380) (lf 16443662549) (lf 16443662549)) (lf 107212987154460))) (node (node (node (lf 109961364447364) (lf 102265520652346) (lf 109961364447364) (lf 109961364447364)) (node (lf 4362543145) (lf 102258876825628) (lf 4362543145) (lf 4362543145)) (node (lf 16711885001) (lf 7822347340931912024140) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 1044938478381236284) (lf 3326223) (lf 3326223))) (node (node (lf 954846693886673028) (lf 927825091356721168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592313) (lf 918821190502973470) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 6567707497755597504520) (lf 1892515) (lf 1892515)) (node (lf 3490125) (lf 1098976173398360114) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954585) (lf 136347495432208) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772262603) (lf 1116992771199516716) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 747685508469276684) (lf 1941613) (lf 1941613)) (lf 13086457872)) (node (node (lf 1564815) (lf 8264979098121896673304) (lf 1564815) (lf 1564815)) (node (lf 15101206733) (lf 8265096208204882935862) (lf 15101206733) (lf 15101206733)) (node (lf 17114783975) (lf 8707709957593427836942) (lf 17114783975) (lf 17114783975)) (lf 123156241842204)))) (node (node (node (node (lf 1597587) (lf 1008913529518686238) (lf 1597587) (lf 1597587)) (node (lf 3825623061) (lf 9371873814539030609944) (lf 3825623061) (lf 3825623061)) (node (lf 8117540287063797563540) (lf 8265060181606887161914) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 9002812830075578630164) (lf 2056435) (lf 2056435))) (node (node (lf 9463480452) (lf 116561319460928) (lf 9463480452) (lf 9463480452)) (node (lf 138001394393267) (lf 954875276826345500) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056395) (lf 74773166489608) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 6936777502612443775012) (lf 3440927) (lf 3440927))) (node (node (lf 31337759285257) (lf 918821190502694928) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 6936723444023752441864) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 8707746011679214305340) (lf 3539291) (lf 3539291))) (node (node (lf 15302172834) (lf 83565568294936) (lf 15302172834) (lf 15302172834)) (node (lf 130306960629957) (lf 1144024264971190316) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958123) (lf 6936723446222775697420) (lf 1958123) (lf 1958123)) (lf 136347495194640))) (node (node (node (lf 11074183301) (lf 107214597963820) (lf 11074183301) (lf 11074183301)) (node (lf 7852236821) (lf 2953117724) (lf 7852236821) (lf 7852236821)) (node (lf 1777815) (lf 1117002666804314176) (lf 1777815) (lf 1777815)) (node (lf 2089087) (lf 936838893184614436) (lf 2089087) (lf 2089087))) (node (node (lf 10671480967) (lf 1008918479804039244) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 954849988058611742) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 122606956314666) (lf 1810637) (lf 1810637)) (node (lf 3359031) (lf 9002857874867945439268) (lf 3359031) (lf 3359031))) (node (node (lf 1946378259) (lf 4295327760) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 1144016568389681192) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8560136001704948105224) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 31338833158153) (lf 83567179005976) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 837769590544482358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906709713) (lf 7010609501709550452748) (lf 15906709713) (lf 15906709713)) (lf 107212584779800))) (node (node (node (lf 40133852209157) (lf 900827140072210486) (lf 40133852209157) (lf 40133852209157)) (node (lf 1107989974220062870) (lf 123151745122332) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 1144050653250650176) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 97867272749106) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1117015865977405536) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 7527091324072197799966) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976714698912) (lf 630578718380752904) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178821) (lf 1062942977796014122) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663780156267462668) (lf 102258876825616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912455598217) (lf 1008919572671741992) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 8707502790911056789516) (lf 7315742763) (lf 7315742763)) (lf 3219847)) (node (node (lf 33538124849165) (lf 6863008534118911098904) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388905489) (lf 7822320307239519846454) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443547861) (lf 738678309348737038) (lf 16443547861) (lf 16443547861)) (lf 107214597963804))) (node (node (node (lf 10403029131) (lf 918841538850160698) (lf 10403029131) (lf 10403029131)) (node (lf 8120639529) (lf 1116994970222805020) (lf 8120639529) (lf 8120639529)) (node (lf 761939) (lf 9150539935839179931724) (lf 761939) (lf 761939)) (node (lf 3457297) (lf 1044942876427747396) (lf 3457297) (lf 3457297))) (node (node (lf 1677910035) (lf 86863432089616) (lf 1677910035) (lf 1677910035)) (node (lf 565315) (lf 1144001175226941470) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 7231790284410349322248) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 855787287454646328) (lf 3457359) (lf 3457359))) (node (node (lf 123156108132504) (lf 1008916274136809488) (lf 123156108132504) (lf 123156108132504)) (node (lf 1679437) (lf 918836583665713196) (lf 1679437) (lf 1679437)) (node (lf 1639370194860933164) (lf 855771899526365196) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 13086588944)) (node (node (lf 11476983951) (lf 918817891968090136) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 9371954895824997842998) (lf 942163) (lf 942163)) (node (lf 2039929) (lf 765699907515662356) (lf 2039929) (lf 2039929)) (lf 139648916504604))))) (node (node (node (node (node (lf 1204357) (lf 878304192522305566) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 7600959361861928157208) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 954865381221597242) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 1062937482922655764) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476885643) (lf 1008913531397734458) (lf 11476885643) (lf 11476885643)) (node (lf 66524279021593) (lf 116553870213148) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 9150539936938691559502) (lf 679963) (lf 679963)) (node (lf 3473689) (lf 1071986464424575084) (lf 3473689) (lf 3473689))) (node (node (lf 2080563207) (lf 4295196688) (lf 2080563207) (lf 2080563207)) (node (lf 1613893) (lf 7822338308443889827870) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 765699906710355976) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 1098981670956531768) (lf 3424597) (lf 3424597))) (node (node (lf 417827) (lf 1117004865827602448) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 109955995140140) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 1071944681640542220) (lf 15906676941) (lf 15906676941)) (lf 4295254032))) (node (node (node (lf 1409392645) (lf 1144003926154002462) (lf 1409392645) (lf 1409392645)) (node (lf 3422855189) (lf 9371954879332323426328) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 9371873833230728282170) (lf 974937) (lf 974937)) (node (lf 17114816699) (lf 1098959680723943444) (lf 17114816699) (lf 17114816699))) (node (node (lf 1171471) (lf 139648916504640) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 1008919572671741980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 122606285062156) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 882795691481956388) (lf 3162407) (lf 3162407))) (node (node (lf 10330573028832560988168) (lf 2953117712) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 109955994976296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 7674611221371986198536) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 8781695117560772362300) (lf 3473761) (lf 3473761))) (node (node (lf 10847144912192639614982) (lf 927825091356753944) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132620) (lf 1144026463994478636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 8707628891700623392780) (lf 2089199) (lf 2089199)) (lf 139648916504592))) (node (node (node (lf 2617319431) (lf 112161125400620) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 113254932480028) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1117004865827602496) (lf 1826967) (lf 1826967)) (node (lf 140204310388927) (lf 801732003874881574) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 44531361898509) (lf 1144026468625399884) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 86865713922078) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 116009483042852) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 765703199876530214) (lf 3391803) (lf 3391803))) (node (node (lf 10671579275) (lf 123151745122320) (lf 10671579275) (lf 10671579275)) (node (lf 40136939708425) (lf 123151745286184) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 8560172030501967134728) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3285391)) (node (node (lf 10994736873683535806474) (lf 1143997876691861528) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 8264979114614571089974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 8781496932788888633356) (lf 7852679219) (lf 7852679219)) (lf 954870333587488792))) (node (node (node (lf 79791760533807327459983364) (lf 954870335600754742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8120639543) (lf 900819985864507420) (lf 8120639543) (lf 8120639543)) (node (lf 15101272277) (lf 9150512912042392404040) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 104464342564920) (lf 3326211) (lf 3326211))) (node (node (lf 5704458261) (lf 83564762955792) (lf 5704458261) (lf 5704458261)) (node (lf 140200551866527) (lf 837756396404949022) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 8707709972986590625834) (lf 3408201) (lf 3408201))) (node (node (lf 10551960982613777399822) (lf 1116994970222805008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560226109437932765320) (lf 1117015860944044072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 666609714423037964) (lf 15906726091) (lf 15906726091)) (lf 3178881)) (node (node (lf 1400999) (lf 8264961083723387158552) (lf 1400999) (lf 1400999)) (node (lf 123709085573325) (lf 7822338321638029361206) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 6936723447322287325198) (lf 8523800631) (lf 8523800631)) (lf 109962102112284)))) (node (node (node (node (lf 1204359) (lf 107212987432990) (lf 1204359) (lf 1204359)) (node (lf 837769598262853778) (lf 9371846792941266337816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762089264516544363790356) (lf 7527172404258653405242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933528) (lf 738671706507608084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944059559941) (lf 1144021520219095098) (lf 15944059559941) (lf 15944059559941)) (node (lf 94905178124558541550665754) (lf 918844280247222300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608356753915930) (lf 9372062995410194464846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391773) (lf 765702100364902436) (lf 3391773) (lf 3391773))) (node (node (lf 10268893319) (lf 116553869918224) (lf 10268893319) (lf 10268893319)) (node (lf 55531042086981) (lf 7822347315643144585246) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 1044923083607834632) (lf 7852564549) (lf 7852564549)) (node (lf 3359063) (lf 1062957271447273528) (lf 3359063) (lf 3359063))) (node (node (lf 1466531) (lf 1144027563506122768) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 123151745286188) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 6936714439023520940044) (lf 69826438324303) (lf 69826438324303)) (lf 109964249595920))) (node (node (node (lf 9463472261) (lf 107214597963816) (lf 9463472261) (lf 9463472261)) (node (lf 4094107669) (lf 86865713807388) (lf 4094107669) (lf 4094107669)) (node (lf 581655) (lf 9150593969139103825978) (lf 581655) (lf 581655)) (node (lf 16443613373) (lf 747687708834709540) (lf 16443613373) (lf 16443613373))) (node (node (lf 43432789794827) (lf 954873085252239432) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548349) (lf 1117009263874179100) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 950363984375562252) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 1098968476816965668) (lf 3309867) (lf 3309867))) (node (node (lf 7969714099905612644488) (lf 112155286634512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 123151745122344) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 855758700152291336) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 1035927981061849222) (lf 1143997876691763224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806795) (lf 1144027563506122796) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114718415) (lf 855760899175546892) (lf 17114718415) (lf 17114718415)) (lf 107212584484888))) (node (node (node (lf 11208302727) (lf 123156241842220) (lf 11208302727) (lf 11208302727)) (node (lf 93696104703966975552176150) (lf 100059182366748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002143725928598) (lf 1117005965339246656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148553160883421374) (lf 801734202898137130) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10035389073414974177288) (lf 1144027568137027662) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35738356211743) (lf 954849988058644510) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 116011227922488) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 7674692302657953431590) (lf 3375425) (lf 3375425))) (node (node (lf 837756402512576650) (lf 100059853537296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259970569) (lf 954873077803057192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 9002947931467330224136) (lf 16712016103) (lf 16712016103)) (lf 3375481)) (node (node (lf 1053944578863022218) (lf 900803493190008856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523156041) (lf 918834384642506806) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 7674728317161321299980) (lf 2007157) (lf 2007157)) (lf 1144003925751349272))) (node (node (node (lf 900803497552822404) (lf 1116999922186387510) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339772715033) (lf 1008906378532012060) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 9150593976835685220424) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 134151156957240) (lf 3244301) (lf 3244301))) (node (node (lf 83572884127876) (lf 83567178874896) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325151) (lf 9150422816960100646942) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 846774590507515954) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140627843104910) (lf 113254932676624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 918834384642424876) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (lf 107212584452112)) (node (node (lf 1564839) (lf 7379535382582227583000) (lf 1564839) (lf 1564839)) (node (lf 15101206735) (lf 7822347328837284118582) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 1062927584633225230) (lf 16712130743) (lf 16712130743)) (lf 113262784528412)))) (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 1335435) (lf 1335435)) (node (lf 8929061901273685835922) (lf 9371864807339775852568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 9371846811632964010042) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 801722101290909716) (lf 8523833403) (lf 8523833403))) (node (node (lf 42333143932933) (lf 112163272884288) (lf 42333143932933) (lf 42333143932933)) (node (lf 105016045559963) (lf 1117002666804314140) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 9372063005305799114848) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 8707628904894762926116) (lf 3522845) (lf 3522845))) (node (node (lf 12282224791) (lf 86864371630096) (lf 12282224791) (lf 12282224791)) (node (lf 97926681115941660810297348) (lf 9150539910550412492830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 6936714436824497684488) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 7674701321951836094524) (lf 3391835) (lf 3391835))) (node (node (lf 6778363941) (lf 1117015860944044048) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323589) (lf 927851479636181036) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648386740300103758) (lf 8707601870102859120652) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 116561319460880))) (node (node (node (lf 10000375941) (lf 123158389325864) (lf 10000375941) (lf 10000375941)) (node (lf 7852204053) (lf 954849988058529820) (lf 7852204053) (lf 7852204053)) (node (lf 1827033) (lf 927851479636181056) (lf 1827033) (lf 1827033)) (node (lf 137455329837244) (lf 846766900637040676) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10671480971) (lf 927853686511222860) (lf 10671480971) (lf 10671480971)) (node (lf 4094124077) (lf 1144050653250650140) (lf 4094124077) (lf 4094124077)) (node (lf 1843421) (lf 116009483894820) (lf 1843421) (lf 1843421)) (node (lf 3424565) (lf 8560136017098110894116) (lf 3424565) (lf 3424565))) (node (node (lf 972865490711117960) (lf 139646432772112) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15503794375) (lf 1008906378532012072) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1071931485487300616) (lf 16577781927) (lf 16577781927)) (lf 3228009)) (node (node (lf 31338833174537) (lf 9371657641756916432920) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 1117015860944044076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927441) (lf 1062926485121597452) (lf 16040927441) (lf 16040927441)) (lf 878301993096364056))) (node (node (node (lf 1122313) (lf 100066497396790) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161190) (lf 112155286667292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 1144030862041055296) (lf 8120901717) (lf 8120901717)) (node (lf 8523620417) (lf 1044928582776586282) (lf 8523620417) (lf 8523620417))) (node (node (lf 1543675923) (lf 1117009268907638868) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 6863008537417445982238) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 720652915320127496) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 846770192461004842) (lf 3506497) (lf 3506497))) (node (node (lf 10478164980977407000588) (lf 1008906378532012048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 954875276826345512) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016073) (lf 6272532573176966791180) (lf 16712016073) (lf 16712016073)) (lf 3506553)) (node (node (lf 33538124898317) (lf 1008889885857513496) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523123217) (lf 1144014369366474806) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114405) (lf 6272559595874242691086) (lf 16712114405) (lf 16712114405)) (lf 10939105308))) (node (node (node (lf 1006739467) (lf 107214866481210) (lf 1006739467) (lf 1006739467)) (node (lf 4362543129) (lf 900822184887795740) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 9150512914241415659596) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 1062952876890751036) (lf 3375377) (lf 3375377))) (node (node (lf 116558232961156) (lf 954846689523597328) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575929) (lf 927828389891932190) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 666607515399782408) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 7010609522600271380530) (lf 3359055) (lf 3359055))) (node (node (lf 10805821592) (lf 139646432968720) (lf 10805821592) (lf 10805821592)) (node (lf 13758980235) (lf 1144014369366392876) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 765699906978791436) (lf 59930564993069) (lf 59930564993069)) (lf 89620801110032)) (node (node (lf 1958079) (lf 9150422813661565763608) (lf 1958079) (lf 1958079)) (node (lf 15101206729) (lf 9150539923744552026166) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 8781496933888400261134) (lf 17114783927) (lf 17114783927)) (lf 123158389325852)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116979577059827742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852204083) (lf 8265096191712208519192) (lf 7852204083) (lf 7852204083)) (node (lf 9003002018649834406036) (lf 9150503897146556252218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 846758097833099284) (lf 2056427) (lf 2056427))) (node (node (lf 112159649513604) (lf 123156241842240) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399583387) (lf 1008918473160097820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1663131) (lf 950373879711924232) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 8707664933691781955620) (lf 3473695) (lf 3473695))) (node (node (lf 10330428896601853558792) (lf 954849988058529808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 9372062969021915398174) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 7674593206973476683784) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 8560226102284798001212) (lf 3318163) (lf 3318163))) (node (node (lf 125355399856260) (lf 83565836730392) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 927853678659469356) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 765688906225369100) (lf 17114718439) (lf 17114718439)) (lf 136350381572112))) (node (node (node (lf 13221666949) (lf 4295327779) (lf 13221666949) (lf 13221666949)) (node (lf 7852040213) (lf 100059182333980) (lf 7852040213) (lf 7852040213)) (node (lf 1728711) (lf 1144024264971190336) (lf 1728711) (lf 1728711)) (node (lf 8523833455) (lf 1044925284241702948) (lf 8523833455) (lf 8523833455))) (node (node (lf 13892706439) (lf 1117004870861127756) (lf 13892706439) (lf 13892706439)) (node (lf 4362575901) (lf 1008893184392364062) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 104464342736958) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 8707718976887310499876) (lf 3408183) (lf 3408183))) (node (node (lf 1946378251) (lf 109955994976272) (lf 1946378251) (lf 1946378251)) (node (lf 15503777927) (lf 109955995140136) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 8707709954294892953608) (lf 66527500755017) (lf 66527500755017)) (lf 3260781)) (node (node (lf 57728185999397) (lf 918817891967893528) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 7379535399074901999670) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941737) (lf 7231970430594467725324) (lf 1941737) (lf 1941737)) (lf 900827138058944536))) (node (node (node (lf 22541666230281) (lf 918834390481076278) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653868811560468630) (lf 136347495268380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 7822338331533634011208) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 846774597218435122) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 1144037461594194016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911309471) (lf 7822239229252087496734) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 6936606350433440595976) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 7010609518202224869418) (lf 3227973) (lf 3227973))) (node (node (lf 10478164998020038557708) (lf 900822184887795728) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128106595131529) (lf 1117005965339246632) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 720657313635139596) (lf 8255299691) (lf 8255299691)) (lf 3416479)) (node (node (lf 59927477723173) (lf 819738699360550936) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750395921) (lf 8265042165009354391606) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117027414004498644) (lf 936836692953399310) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 102265520603164))) (node (node (node (lf 11476770955) (lf 927848738104918074) (lf 11476770955) (lf 11476770955)) (node (lf 8120639513) (lf 1144016568389681180) (lf 8120639513) (lf 8120639513)) (node (lf 761931) (lf 9371900864724097204300) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 1062957274937262148) (lf 3522833) (lf 3522833))) (node (node (lf 2080579607) (lf 2684583952) (lf 2080579607) (lf 2080579607)) (node (lf 581699) (lf 7822320294045380313118) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 7674512142180183867400) (lf 1597603) (lf 1597603)) (node (lf 3539279) (lf 882808885621522488) (lf 3539279) (lf 3539279))) (node (node (lf 15033704600) (lf 1117002666804314128) (lf 15033704600) (lf 15033704600)) (node (lf 42336231399437) (lf 927843783054671916) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429720636300764741676) (lf 882793497290637324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 100066497314832)) (node (node (lf 12819193999) (lf 954846689523925016) (lf 12819193999) (lf 12819193999)) (node (lf 679955) (lf 9372062982216054931510) (lf 679955) (lf 679955)) (node (lf 8121131113) (lf 801728704534691860) (lf 8121131113) (lf 8121131113)) (lf 139651063988252))))))
set_option maxRecDepth 524288 in
private def p28021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c599882b105a195c59784b7098e11c42a9854f09b218342de85e91e9a18ca7f3c69d049a3f963aa86c09fc71c947f0c7550d093f7e2f685e90a012cae26c83cd07ea0fbc1fb892716522cac5938371015a0cc41db4fdd8126118c03083311932049c7edc4330d021d8c3874b2396462c927ecc5a507853eb626986259f5a1a62311c6250c4614027ebc4050c4617327eac401083d3f4e18d841a9fa304247cb4fcf8dae34c40b34fcd8802106a7e5c72b0e512c8e1f885eb164618327e4c0db041d3ed60a082b502b12c8e2f584cb07e2114423c846b08e211d44dc8b2d165e129c25f8fb50c3618dc32582af058e28f40728ca115720bb41738b21164609ac08181411f8f048c7e2c1591f87349c3414ca1827603fc65081649f833cfc0914fbf81fe3e5a7dacb2f165a2c9c4dc84bf094e0fec25e8a3d165203941ed8309081e153429c407589960bbc7da407380e6000c03a4fbd8c3612dc31b4f2b8aa63caa7d9c5eb09963eca1f8c3f1166617ac265882b105a3ece2e985d70c363eca7ddc0e51f030fec7c046a184121a8409b872b0d913ee62f58fb789963ed630d864a9f6719247d8c59b0b3e14027d7c26504993eb63b187209a9f11e46a74f87899a05d468f43f1947a2c941f88ab90bb22cb415f8f869f1711641fd8f8a9f573e242084fa98e521cac36b4fa788ea155c3084fa58ec61d821f8c3f116493e8e3108fa1897a162431c43f19f4213342ec8b2d0b9e195c5978a3d096e0afc1f84fa1899a3e0c597865716493e7e16f81171e713e7617083a09f37131c7c14f998a9a10427cbc4c50596050c0b24f958e0a3e4e3af86e69f2303a42084f8f81d205627c6c7550e0d3e1e1698f8687e303a425783fb0cae2cbc23884d902ea26e4493827708b2104438287070ebe1d5434186910252057c0308093164e0fc459447658ebe1d927c5c41102463e26382875f0d053e1e26184af07f6173c09d80e902b21a3c348875f0eaa1a6c3838165085210427c2c7050ebe1a6a7c1c4711a3d3e0620887070eaa1a440ac4f7f8a5a1922795c5eb0996153c28086250b3619226a7c11102613536265861b0bd619242cf859b0c1a352e2e985d70a0134c639586a09a573d4c0ac4d278ebe1a3a68fc4b709b5346609d8f3b1943056464fc6990ec61a3239dc10d1e71184e235860c8a73117c269453789720c6c20e45038a7214dc22743a18c4e0e562fb864a814b029439d8d2a853b11d430642538ad201fc0e74087810e128a052cf7f014a34c42818d1905263caa052cf7f04a60e8467285031a32327c65080a51a760a6414e829b1a4e07546a583950145029612985031a3207447c08d268147028c00280a484a7094c698818f0a06184c68c42539efe350c69885031a3232841168d3b053a0bd459281b11a3e094c3258b930c8607cc6a64613846608d467f86131a9d3e067bf8d310a06346414c8f2a9eff34c42818d19046608d467f8d4f0e67063c3994f2b845a34ea0e3c561038d351621c843b09ad071e03c81c68e9b12cc20f43a18a0634640e981dd1a890e561ca83a109451cf6321859286730ce400f431785fa102c18b457d8ab615f239dc5031a32086c69846138b920662305c60b0876184a39bc74d0e6d05360a6814b003d197632e80008cc31984000472f8e9a1cf21cec1891e550e4e1ce8393094519ae335868a8c77156c292857d09c61cec3ad872e8c6b18d424a863a80a7014c227432d86020cb202ac055089d3df60c4803903353dce0c4819c8e67036c2bf46a78eb61a9a354c1890a420672331c6630d5119a627186690e6535167b98d268acb15942b384a2835b140400f81ad0a02007c2fc811904b9140e0cf8d4503120674281819a834306240d04f7b8602010429183289ef3062428b819c8d5b1d6c3564f77887a09721d5c4bd075533be25d841e8cdf19bc32fc74d0dbd15fe2e482148a0700f467f803919ca008400382fd031213a428185170a3a14846a48d4b1a9e0e1c20583190dba1b7c32f86630d4e1cbc39e8cef1a4e15740ed857e99df07b40f581e71a9a33bc68f855b0a4a01240c184e3034e171c12382131a55067e0c480410a46067a7bac5710112073a7b9c2991a753dc60c2804903453dbe33b8f6d8ec61a627b5c51b0c653da62e485de9ecf011c29381a289af131c26b8649093a0f0a7b2c74b0dd53d8e263840108ce113a7b0c4c707ce0dcc1e24f5f89923d222b6c62b0c5214021b6c58b02e6051c00f436786da10e41b3456b8ada15ac2514f5d88ee04ca7adc47702691536391854b8ebe1c1226fc54d09be152a7acc4af081e055c7abc7070eaa1a427aac4ab02ae134c7a9c68f0ebe1c8a7a8c2bf04f20be27a7c37107153d3630f85009e97132419a837307ca0f127a4c33507913d1e313864c9e8b131c1f884b509b13d0e1b983a29e83131423280ff050a05a40938f3f8d321d8c34042a788f204d209bc14105720a3a096c137087a04b2152c2a709420a922c5c113028a05ca2c1c5830b16140279ecf3d14f60acc52e4f3d856a0b045c04f3b898a04ec23d4f39829205b279bc26105923cd6104824c9e670824158824088f70b3c797442387f6108c23d84109e633cc413b826517a93cc6500826113d13cbe08481649e5b12a41ef838a80fb01f404084a29e5700f40d0419981b6084a0c0c1810331) (q (ReplayFast.packedGroup 6 0x13640b984a302060f341df80a706de2ccc5c5868b09820ee436d86fe8837333c4e6862101c60a1c23284b708361d5c51e872b170e1a2403281288837178c42284b7147a2e1c2a286070b9e17443198b8d0b0a16242008467083e106c01f83289f33178c25b86370b9e28f43038545170d333e25b8b21898e05d47f741998c4206645688b21158e3e648138cce9f3306645688ac705ca333a795ccef159d333e32b8ad4975717ac7d986091fae3caa590cb21158d07f62658ff4833307f4822819907e209d47cc8bab13ae038c17190310c420b8c8138bb916e60b446678e21204a10f408980f301de176425d803f08352eae7cc8199029213341578621021a0b8c5d58172891b123424081589f2303840748cef17612eae0868bab0bde40b25d5d02717720fc44a380a704ea2dcc16882f90da21b543af874b0d1e1c1433e80c11756412c5d190390b12173c2ec8bb107f612bc07484151f22057c183845501162e64829c3f307553e462e785d9176212bc7c84f999f320b7c2f78117203640b60f8825c9f3306641f88f99095612fc13a86210cae0b8c81389db16ee117c0718103024640b4342860b0eaa155c3928b9d1056252a828cfe10da533be2008cee9f33043425584bf02921334310865705c6409c0b980a7129603045d783d9209e2e9c25e85890c66173c2ec8bb507f6114c0748f9909a5413e1ec84ab097e0dc482586770cfa1d8c3a586f70e4e0edc21284d2a09b0fec22b80e90ba212bc2084fd388023f4a825c09307a6034229bc4010a6d41262a2846100c60cc41eb8356a08b07f40cc84cd0c4241145db90490caa3fd45dc504985ce411e32a8bb8a08b133431090450cb2195c7fa8bbaa08b0b9c821c659207b195c5dd41998332188417384cd1fe906665c78b9303320b7c08b902505be406c49e8653172211e42f780c117160f6481f860c83332e4c5c784ab055e0fc45b6826305c606644e6845f01c6040c59986830ca61d7c5c8868f0e0a05642439025205e40ee21e844d0c1940e625e85890c650666266893d029204340b980c117160f6405b80bd0ca62e4481f847910822114310903b207a410481c82130332001c203809d208a12f425d904317122e34321809301d235c2822c4a30c6620b42c4837aa08712f425d8b89171a024c0748d6aa08317b42a78608a07f12ac25f85d9171a0fec229902f0a9a134a81ec62103d60ab281dc4cd029207e40b95039880a17a481bc44f0c12155c1a05035897a18ca817c5cf0bb23e445c642018ca62e4a0fec1fd04022b44563862105ca409c590c65915a50c7618e841a8403188417384cb04022c848125027899617ac3254b3381c6048a100c2e7099618840a482a9021a05cc1008f4683fb2ccc0fe8bbb15aa409c817903385be40c608b9024a05f2e4c1f88bb9204e276c14084ab16ee040c81682e3204a10f422686350b7e1822816c5cf0bb22ed4815c0e31f15409e0868149099a1884171817303d60aa20fec1fd204e195c5684cef8bb233ba814c1170bde0972813c62102920b8c15484cd204e05fc0f5816ea04f18840a482a9099a04340f58172a04b13340bf8f38a04711647ff4ff99da60e146ce41fd96660fc45638b911ff240940fe827b139907f63108149055213340868173204617bc0fe5023a0460fc2812c3f105be408e1318b6c9ff3052431082e305523fe42f7901b022e07f60fe825c9ff305241f88b8f099a12ac2618b6d1ff22734081845f02fe24f40b7805f0182049c5c5868507b21d5439285389ff318840a482a9099a04340b9893d1f422e2405180931b5e190c1008db896672ccc5c9865917712cce32a8926964b0fb47af49278ca62e3a1f8cb2507e2131c4938ff9166617dc30d902185d6192a80fc0e502b140767e18122a037133408b814902e540660a082b901c6056280bc09302ad40562e78634a0271754280501181d212bc2e88f8084af079c12ac255089a095a807c0ff1f1540362fb8fb69f3f04442368130966313347cf4b2f898e3fba1f8cb2507e22cc432c8b2ea017152c3a850078286401a804c4770261401e126828f200b1afc801c75f0d8d40061fd830908193fce01780a09fe31d8c35e4fef88e6136a596c5ab164d2cae1988b298ec61c3c2194b278be217d42804b21889a192a55cc46d083d28f626383f708de136236cc6db0db11bf63a586fc937301840934927947a2c845928927165a2ae421d83f116622c9432a80751665249e59083f116622c9451e892715723cec34f874b0dfa196459784c7098a12dc595492796420fc45988b2504da3fbc2668ff1165e05d449389b9147a12dc26c83f507ee2ca40518b2700e6024c0308cdc9fdf28f45908ff315723fbc5928b2d88a204241f88b3104da3cec34c87630d021964597847308ce26e45968fff81ca048a7fec4c71a3d3fbe7f78b249ff7169419a837307853cd62f282671e693fbe1f88b311ff22ccc26586591fdd3fe61f8865516613fce51e83f116622c847f98ff1165e11cc23389b9165a040c1398ff7895e03942e88f8a9feb169c3264ff3899a3fbc7f8c3f1166219645924fef9a3e2cba09bc209026d3fb626682e71e713fae2f7860c9fd312d41fa84d89e9b154c416850096470184090482d8b02187c319482b88b60f84269474d88021d32351c6db0d450fc659283f10c16) (ReplayFast.packedGroup 6 0x2b40b38f6f20953e0e0568fcf05f127260fb84c70332058431083f113921a245c881771f051a264e680ff027613140b084651aa21a0434186890ec61d7c39586990d1e1d5c0b282c7139a0a1c23284b7098e3f1c21d84670c962e345c984af01ca3e647e9c2af02b13f1e263817709b52e8e1988356939307dc0cc83f1098e24f425b847309b2212e1e684c5147a0fbc1fa8b8717162e2403180ad06620dc404980cf107b0edc2d8cfab0ced12962589016883f11cc25b84c709b224f41e684c5147a0fbc1fa83bf170e2e2c5c486e5015a0cc41b887631fdd0efe51e83ef170e41245c54201895e0efa0fbc199027618841f8820103ee12942d889d7050203fc42586990ec61a04346883d08a2118c22c8b99176210042ec84bb1fa62e8c258841e909704ec2628f3b02ca2dcc1699031177120f67ff81231762038441dc46b19dd16c61f88199040207dc2528657107a1144229845f1076276c81885b0907b195c15f8275095604ec41e903113b603fc0718fc6907b195c15f84ab0c4220f4235884b01c603a44ea484b898a34645bb89c91fb23282252c19903ee080442584790276131415f8f91094a17648308bb1085212bc0ac8d190d1e2dcc3af90310d362ee41698164894b11e47c882bf0c4212947f58b72894b346425284b10c6616245d150618b9e17645d89025895e3e02425c201204a114c0cc81f708b6212a82fc4790c19212e23c8657107616c42f79031173a2ed42ec85570c1d16c632b884b0b6120ee32b82bf09563464070883a909712ac4255025840211e40cc81f7204a17bc81884ab02760afc32b905d8c1a416e2e785d9176a40be0748f80a04b11e441e484d8bd6183241ec4ab057e213432b85b11a320384074883b99de415c5da45b18c4220ec41e8b77099617ac81386490c122eac2d882930c69213625586571097176415f90251a3203a45da884d10963eca812c83b107a3ecc5bb4e7b858e409a268c5d9205e0fec5c641f78332080431083f103ee40945c941f7971e12ac09d84c51cf607dc16d8b6d09a2273407f845f01c62ccc34086830d0a1d8c3af87550d321a3c392816302ae14e4063893c9cf709ec13189cd09a22db20fbcb8f027613140fb8b6d09a2273407f845f02ca3cfc59944d18bde12ac23c860d0c22173c2ec903f0aae2e342688b8701d20f6c7c08b89197f0abc7d041f7971e04ec26281091e5e1a643b1868103ee273422f8b3283ef04ec5c784ab098a3cbc34c87630d1a179c084869d0eaa1b04126905d0e421c0c0b0847920b607dc0bd8cbf205e39ea82ec22b044a05620fbc4c5171e134c0fb83cd03ea24f441583d9170e3d7c5c5505b8956114c2688b8d207e100420f42018402416c5db865520ae2ee2332c0010e3e199282dd05b20ba2eec82bc62120ad417632b8200a0b71964100505981fe048a55cc40109762ae282bc2e503f941564a58093174d2dbe49c809316dd107e25d8637083e0abc0708158a08b131416d8f2ea063132c7ce4ffb8b4e1922100cb8f04022e42699cb890146024c1ef8d80840306641f88d33127a1174255813b0c4240b45c38201098a18847ce8b6d1fea1a643b1872109a60f341ec83df17163fec5c44ff5898a3fd2816c45d098a1514031882b07c21c8439287630eaa1a643748357085e059416381fd04013fd67978fd9858e07f26a8c0ff050e2cca699c4cb04010efe1fd80e91a65067619a8fd883330fc40cc84c7096e067456383bf08e2136415f89171aa23fd2812c2e5204d3fd61e68a3d07ea2b2456580631faf12c404980d502be3cae69386789aa303840748f2a9a6f3d9434343bf8332067456984b7098e0fc433f8177122e0efc26e470b8e561c2a699c5d1082119fe56984c707e211cc26c8917077f0f3451e83ef07ea2b245668acb00c6412404986ed01aa0e8636d867e833b0fc41df82751a66131c7c18175077e188469b82df2036045c1d0819c9a3704a47f0867a833b0fc425b8471098e17bc7eb80a709b20f3451e80730d16034c33d867d0eaa1d2c34286d50b76170c2e081f10c1218e412f85d7055e063c0ce82f91a36190c4ed8d2181c604a268dcd511a3606d46904fd7814e131c26c83f111d2252c26180e31fad3fbe37b83b69faf0f3451e83ef07ea24fc4a1894100ca0cc41b88129076e1a047d5c7630ded34de25b8d33098e11c426c8f8302ea0efc31082e3204e3eac1f88a3d07ea01cc34580a30b7634bc66e8d370126190c5d34fab87e223a449c894b05a228f4039893f00ca34ba699c3bf07e209d41df84b70c42333c1718fd72036045c7d584c707e20e840f881f9147a0974039868b087634bc69b84d90c86170c5dd8b9d0a8a34ca7d5c4c712920e847d54fd79fae131c7fa83f1096e28f4039868b1a5e3fbc5dd89db16ee2e7423285e5020615140938d330d1216fc39586330eae173c3034fef85a219545ba4fd79292131c7fa8fab8caa252a345c05f00c6273a20dc02f01390efe26383f1077e2e447c18175139a09ec26383bf17223e0c0ba89cd07e224f402f84b708e2210442281490c42106c3458632825304a4214811e8d17183430584410bda17a428884a30ace140220dc5cf0bb22e3407183fb095e11647d58128877f052425b84c70c420fc466789cd08ca0a1c171841b1726192c32683a108761134220858d16da))) (q (q (ReplayFast.packedGroup 6 0x17dc39486bd08f61a643b186cf202e0be415a893a8d7b2dc435e89388e53186c7ec470f8c360dfa383c6eb0c36132c0cc81f709ae2e0437b8ad10b4e19242f085f716e63f44382c1090d3a1b063aa86c11e6d1bde30d84d08dd706640fb84d70dd62e6c32a8b9c8dd70fc40cc81f70b6e05042a184c7096e136466783cd07de0fd433f84c505963f3c32a894b175e1af605686bc8b6f2e0c32a8b848a87411c5db45399702333c56244d7a0860a2e30d828b0cb22e6a145c659051605041bf85f7095612fc5ba82c909a22b4c79786990ec61c84415894889a3132c2d3906286ff132c7fd430f8cae2e72145c659170509be3488fe1025107de145826f171e11c425b84c709b20f340fb89cd0bfa06645bc8141108221141f88a3d07de0fd45c3893d00e62e2c5c480a308c6019426084b101260dc464c865b0ed61d1c39f830f091e185430b8b930bd63ecc32485b70c110c3e1b8833109821c5c38a875f0ec61b9c37c86ef06ae0ed41c685430af909be1f88199051607dc4e684ab097e2de40a0826f1726132c30d85eb0c9216342d28b8b061e11ac23a8b8d170e0f54198853906fe1c8424487630dee0ed2187c5eb108a210426b426f939a117c0a0861704de2db4187846b08ea2e345c383fb01ca0dfc1e683d507b62e2c5c48373097a16241d183a7060e022c7ac437f81ca0fec22f84ab097e14e47aa87210e461d8c3af87150d1e1c1424781590822103c1bf82af0b9e2e242c48634861f17bc22f84ab203209ec071868f0d221d7c3aa86830e0e04a426880650c12155c5c3426f8c2e273422f84ab099e12fc16b826f0bce040c59986810d0a1d8c3aa87610e4a191429c858d079a05fc49e830f105616245c385570b891a8625784551f011a263b286c683ef0a2c23c8841108a0fc434481f7171e131c25b84d9199e2b1c425893c8d1311e46a644d79f6618320fbc28b03322e4c0fb893c865f0b6430b81410d4241120fbc4ab08f22de40a081f7170e155c15c832f02b21a343b186c5074a2db41dfc5ef0c210e9630b82d7026d0cbe07080e919de2e320fbc4ab097e2de40a0882b07c21c8c3af868f058a0ae481f815b0c6a024c0fb430f9a6624f2145c3f103322e44145830f171e12dc26389cd050e119451e8b8700ca0e945c9861b0d122b1c1ca8b6d127a01cc2f28103193a326c5998d090d021a1c3b1874b0e1e1bac21983bf20920cbc26c8b8b0876169426b43a587e206645c8828b061e2e3c25b8b790282130c30b89cd07e228f45c38065050e119449e8073074a0efc1f783f50dca2e2c5c480a30ec612c41b880930e2a326424743a5898e13642338b8d07f612bc07281290d021a0c3b1875f0e2a1a3c382848f02ae103c1b7808b01260c1c1d28b88861f2734143846516f205043298b930e522b1c6a886810ec61a6418747298c3612ac1ca8b6d02062ccc31dc683083f1d7c347901885170a2c5638b9103320fc431d841f171d1af603190648c772de40a084ab158e194c5c9861b08ba131449e902d170e18ec5c583d91f5a0c3a31dc4cb0b4a0fb432681f51e910c3e30d84cb1fea2db4146c5f720410a2e1458ccf171d0a2e5c8883d1726186c1ca8b6d0bca0fc4138845d095612fc266819916f2050449e828b051a2e1c1878b8b07b2134c391875f0d1e1bc4836809306e2056c1c682af0aea18e2187c5a507da39ea146c45d097e186c42088450a8a20ac39487250e561d543ab86e90c0e41242e78b8b105a18cc2d28585164e1922145c93d0bca09c422e84ab097e050441f8843097a12ec5c480a3171a024c1ef83fb1eaa134c39087230e521c943b1875f0e561d5435e86f70e2a1a3c37887570dd2056c8378b871b660fb45c583711e9e0e34247830f08161864145828d0c0e093431d842f076941be2a2806306120d621cac4cd05da0e52836cb8920d70b147d0506385de19327fbcfab0dc939ee26680c11e91249e1fd840e907b2e4466789268403024c0ad41f78b122e220ccc19902c207dc25b883d040211c47e349c985ca192a100c3f1139220f40cc81f7096e131c0b08fc708761144233906320d218847fb8e7b027613147a886cf0da21d8c3af86990e0a059410080ff13a93fde163864b13b62eec5da80ff1fed418e0fb819902c212dc41e90631f8d39ee15f8e7aa0d30a0c14089d8a0c707dc233883d0332272416982bf0caa39ee26289d91766038c2578ca0907b27240fb819907e220f48318e7aa04f2e7482a8fff80c6035273dc4c708e612dc26c813b0c420fbc1fa8e7b04ea028c3108fff058e0b3c8138b7720cf17bc2e186109cf7252c73d8feea0c70fc44e481f7107a06641698473096e131c26c813b07de0fd40518fef04ea3ffe09d84c51ffe1d8c34c8f3b02ce02b45b88b9f05ba024c6d74fff8d9e0afc17c4fef928209d415f8fff09623fbc17c4fff81c203a467789449fdf05647cecd270da120f60fb8473096e131c26c8fef079a06640fb84b7098a28f41f783f51f3a25245cd8bad174a02b41988371107a412a7cec1f7096e28f40cc89c9098e0fc47ff906300c6405c3b186991e763e740569065a092034c37487550cf5418e82b8b9c9f3b2ebc7ce8b70a02f018c3728677209203540498b9e9fff415c4a54fef833227240fb82d3096e131c26c813b098a0fbc1fa86551f9f25245d68ba51f33) (ReplayFast.packedGroup 6 0x11ea18ec4bb063924f6265893c877f11e41df470787da1c1a0fec61b03f92dee0c78fc896f3132c68f41c7830a071a5bac5211ed115fe0c7857e96e3132c7a3432586020c92195c3010655173620285cc81bf101c06f419b8312066a0d7c18b035d137626384dc89b7131c26d44d9898e1362210c40108411076200841c86f70c141bd432786020c9a194c30106510f1626483c486830c0c1a041cf831a073a1e3c4c9078d0f0e26483c2879313241e443cb89920f2a328c4cb0ca1192626586488c9b132c3264215831e085210bc18f042d084e0c78212841f063c1074211831e0842153c111054d05c6266817096db133479c416d899a05b20b7c4cd02dd192e265864a8c9f132c3274b3385be406a129c18d04a52b1e0c68f74958b11bc7a2458b899a162a4e6c60d0c1641042f48f4c9397045c1748173899a05ca4e4c337089d251e0b1848b076d25061b983a6927f00bc036431d8802177418e493d8bea3dfa49dc5dd0baa3ec249cc61b0729212e2c08b26908b186c7d04843846e08fc75148418bd601d2397c2df022e096236fc72f0dbd1bd639586f48ed7131c7f4476586623d3c1aa8f930de11d8608881328eaf132c31389c88e773e541a946eba016181a374c44b06d51b1e7e281288d1f05d4598467f898e05d439d437f898a03fc0b2428d895e03947da428b81c204c20ccc61f0c3a140208fc1f703320fc4145811f086e10ec23c846b08e211d41bf867f05191a163aa86e8881f0fec0728fb51eae103a1bfcb9917022ec44eb830f80ca0a0439f428d851a0a0432b89da851b0a3432b876a823f0a2c08f81518c3617ac1bf411f851607dc0cc83f102a2155c35e830f04ea1a3c5dc89d717023cf40a0811f16e617bc30485d91f222ec422c9060823f0b3435e8103128e017c17c873f0da62ec43aa8cef0d0a038408f46998a02352c2f486088d1f09d42ab84ab051a050415a865713b6117c34c8b7705921a3a34cc5ef20b61822347c1031296017c345c2f920a2049a29cc5850ead0c3e0a886bd0516155c0fb8199077e1a2c187853917723cf45b982cd074a1b1c3af86d105f11a2e13a83f0861f155c14682b509560efc32b8b77061e0b2426bc5b71f690c3e07080e919de2ed20a8c28b03ee06641f8830f04ea135c0a8868b173a2ee44ed8065098e12dc26c83f500e6028c82a8cdc8d1707dc14583f1059a1a6441f84b703ee0ad40a083f1051609d40cc84cd09b20f341fa80730d1e0b147f7868b05d234e2347c2b50d1e1a2c17c86d30daa1d543a586850cfa03540498b6f13a22e540818463024d1a3e474893f128224e423180650962040c39f8127128a1a0c677875f01c21a3c7da4699859a0ad413a8b9913ae019439f8bb119de038434bc1290d0a1d5436982f882a307dc145830f07e2066413a84d7170a272c5bd8b810986019426384b709b20f341f783f500e624ec5bf8b7d014612c41b88093193203542dd86770cf619f467587630eaa1d2c321863f0e2a1a1436a848f0252054417c44d7851a12ac32b8b9d13b61dac0328cef01c21baa187c1f707e209d41f8819903ee0a2c1878539056a1a5c5dc84c7096e136466783cd07ea2b5416584d68d2f0fc40cc81f705160c3c29c82b50282130c30b82cd0d2e1d8426384b709b20fbc1fa906701460bc43b282f90d9e1d8c34c8daf01262dbc23d8aca8ecb250c49c8917128211ec25883710d3634643af80e10e2e33bc24783fb12891d8616684c3056a05045cc8ad10ec217bc30685d91f222ec422a90608d2f07dc1f8819905160c3c29c82cd056a333c17c86cf0ec61b141d28b7305d21d9229ccb85170214e426184c7096e136409d82d307de0fd449d8b7f1f322df2187c275051a1a5c1874765858a3bf234bc2b5028212ac16682c9173a2ddc22d85ef20b90c3e18782b50956195c4a584bf10563ea417c428d8cae2e12145c1f703320fc4145843708760a3433fc61b1ff516de7ce82f8851b0a34237867e8a871b6c34b428d851a410c2db854308ce41a43b5865513b22e6c3b28bb28ed7276c5ce8bb50ecb019439fc4af01ca1bae0948fc31f690a36239867e851707dc0cc83f1051a41a414586bd0dd61cfc5c08f3d02821bdc3b5473f8dd641a425f86591706050415a86f715a60b2c3b2428b87e207dc146906903321cfc420828b107e2e645c08ad113ae118c03280ff024e3cfc7cb4841a086150c41fc4b71f8d1cfe37b873e907b019449f473f87e207dc1469043099a41a42a184b709b20fd403980a30e7e25245d289d900be024c66e473f814619544ed8b9d20aa01942a285c319cd135e4a582f90daa1d2c33e9026851b07dc0cc83f109ae1bac39f828d0d7a2e0479e81410ed60a0c5db476b8d7a2e0456882cb098a186c26585a70c9217dc3b0c76116e50a3630d84cb097e19645c18ad302820ad4165876504d20a345ba476595a6186c0fe82eb16ea1d8623d87478d321d8c3a347578b0214023a3c6cf05f11cfe0fb84d70dee1baa383c5a91cf51bae33f86bd896e28f233fc67f207a2eda33fc659208d135e0fb819907e2135c37584cb0cfe2e645cd8b7b096e1364667828302820ad41f78ac9127e2e5c26282cb1f0519fe37584cb03ee06641f88707096e136466783ef07ea19fc262813b0d7a2e0c4a48bad174a0b2c7cc46bd827613141e682830e1e)) (q (ReplayFast.packedGroup 6 0x397e1d1849d20711ae672f86b9044e088c71b4e5f9bfe397c11c8e32994305146504b9988a612ac34d8f6d1a4e152c3908157124e0e0c26944bf88a612bc1ef809309a612fc391848b0de2152c1c68b990821430e07184ab203b407480c46c381260c246b6442388461b0c80d50c18206430a815c0610251403e0498d5e965713045954fc18d0a17fc1a94f3f896a4302375c4570dd610423acc4af020640aa3a8c46500c23cfa211c10908451d3e1bd84a28d8734c436146b99c0608846fc442385aa3cd2120c4110d720902209c03d069314840d04345894e403a092c3fb068a1c0c386854b165219ac3a881250692181a1a3c0ff1f820dfa1a2c3fb0846104c1a381250d0219ac594875906890d1e1a3834f16521d3c3034531895a1042297c5310a5e113a867c4a708214336229845908aa282a865c20912ad43262f185e512b5431e0818122a18b0c2449350c381fe2b8a385c3ef09b91ae638586b8a1830fd426e50bf8206401610482d70bce0e94802824ca17b0cd41f6836aa15b038c8564f918d7a12dc1fa85891f223e827a1c5891e8542ee693815aa173056434a86c88c4b189484d40f9897a16241d140f381f2001c079483d80be20f285bc3df012612fa85acf6d208942ce23a855706c53e16366868c9733173c5cc466982ca3e1420840598cd2016400050b18b821362857c49309b1428e8518634a15b099409150ab9fe21a02854c5a9214f0fa41e350a5809e24fa851c5bf0c15428601a832ca13f0c142514345868a181a84ec06301a5426e25384d28c4716941e1452d8a5a188a84cc44d02e5425e01c81a08b5b02b42d683b8a12b02b40675093815a058a848d09113aa117c5d8509188b2114c4eb508b88aa422a847cfd51f9a18cc0769074a11b17941338606a1170c240748738a11311cc3b5507f8c92192c2c682c720fe0eea822c13b2089421e09d8164a10b0d042275083815a3ce2840c4ad1e9e3544206507f8dfe1a8c0b3507d8d1a3db47d59021a042058a83dcf6d02cd41e628f83249277186c25d846d1faa24ec8348648a0ef162483ac5850651419e25d85d920cd01ee03d809c8ca3189c3285073866a0f0a838c1990c651226244838ca0df04ec0ac484b8b0a212a836c3710d9941a62268130a0cf11e44e65065815a059a831c33114a541860b980bd816e02f400f505d8c0639b27a1c3e91e85416e31284d2a0ab186c828c5eb0c91411e2ba86328b9b08342e650438126373a81fc523065940f61ef84d2a05f113409a47278dfa1c9a813d027082140b649390278a961c8c2695021885e0eda80dc2d502862dfa80bc3071e5916b624581628b5716b42d58d4aa017349c0ab4f7f88d212ec2c483f30a6e0c6c7bf4fe39fc6251a7fdc61b1feb17dc175864a9fdf040c13990229e9b3f847a643c587da0f127f4c331015a3fa47a64b91972210427f4c68506ad136e23784da9fb30c1c070841c824f10bc0934fd1893a0ea27e7c38d1f931bcc3494b8d971a04a27ddc2e71f513eb6037800f01dd3ea6313864a9f331bf434f4f8b81ce3e2a7cac19909453e4e01a802f07553e4624e83a7074600ec1954f83874601ec01d809c9f03122c1c54f7f87460eac1bb8f75806e02727b4cf890251072e0e582a89ecf05240b94f59802a03ba1acc3591eab3e542064f4d8d3a1bec3a546a58cba1a921e0c56b07820dea1e2c33507893d260cc8fa09e8f41040cc86369e8b040c13281269e7f040c13981269e730cc41db4327806a0c9a799c5190c1d04661ba84a2822b046408a4f2f88e2136273dc0ff0276058a6d9c7211eda058a6a8c6f30e111cee25683090e76249a6a6c4671ff934e6183841c9a6714f43074d1f8a3e0ca2677c3730785339e24583b69943044c06f4c9d9f2a0d525ccc5750c691d8e30d864c8e8312c4072902306121d8a2bec7410af9138e33284e2972714541944b919f1204825c7c4b308ce13625c6c60108212e2e2d28b898c3619225c3c93b0c91294e1b883b4928f12ac5be484388921842415c03f06511d8e7c489268ebf0da4224860e8ebb17bc307475b866a0d8a0fbc1f714a51d5601880350839045608a801e8ea7153c7a6474b8982251a3a4c4af205d1d0e2628ca08e7b12bc7dd436d899a0db239cc3fb1eb112fe25f8f548e63149439e472b84c23cca38fc23d108506761f6819c8e3b12fc415457d8a0a15f236dc1bb1ecd07260ba8a2e82cf13140b341a38306068a0d3c183034d06160c281c8862b0bf418a431385fa0c4a18cc2fd0631104e1fd8412876f13041db441187f61042206c3fb081910561fd841482d713140b54163898a058a0b4c4c502d119162618644877b13041de43bb89820eea1dac4c107690ee626083b88d971b6c36546bb8db61aea389c72b0e251a5639586948cc31d7433046f38e961bca33ec74b0cf9199e3aa86668e231d543a946b78eaa1ada371c75f0dc51bc63af86f08d6b1d7c35a46b18ebe1ac2366c7630e211b163b186c486671b34199471b8d9a1d2238cc6cd0e711b8636686e08ce71c7c339465d8eb6197238bc75b0e8519c63ad867089c71cc4271448f8e3a123a38ac719091d1c4e38d848e8e231c5424746e38e2e123a219c7130865199e388843286671b8c19940018cce00020d2c18303492dfe0848165898a05925bec45f09a712fc269447b898a) (ReplayFast.packedGroup 6 0xb8432851c587de2e3a8d8c46f2361470e2d483c69f3305a47cc91bc8ae315c41bd51c187a63d3a8dfc56d09453c6e78d83871b8146f61e983b6a1070f741b890828e9b119c3a6433986060ce28ddc3ef175d46e61ee80d4a36f19dc06951b581c245128d9c46721ae46827b7cf6f01a135162d283ef0e16351426c442b898a10aa1e2cc3f078a31428c5c5f70c9110ae1b880ad07a6462c0b1842b0dc61a6a8d8c3eb09b146be16982cf17f9464630d91910e1d46b62ee8fd4a3571bf438451a986e23eac366842b14a5316e62d8c0905a630c262dc2cb05b2316a8d3cf0704723aba88bd1171d463bbc1138e1ea34b140c0d745fb89e613ec2fd9186a07f097412a85f3042927064e0806311ed1c56020903e8b6716cc32446678cce1c52885c03d2215468e06d8214a343119c3a68d1f2289467e2b481ce9727108c5fe435b86b62e4a8cec5230739466e5118309141d46668cc8e6ca12f148484b51999c0e04746884437886e128a8cbc5cf204d028603f80a0a32b064c122433d867a0f2a8c9c61b0c713d7e1f68f5e9eef10ec7bb44898c7215d42445191909618e28bec3ed22f9463e0d5853aa31b013c038412f8eaa04ba892c2cf05962f2a856d125215a2bc28c5c371015a058c7cc83b6891312042445189839e139c0d051878606100c22750f783d2079c12e4531a1ee14c206fc10b01bd41a621d9068a30b439c7b985210c65460e0c7818b04b542b616590aca3030fec25686e28fe71fc43f9801ea2ff1f743ed801e9eab3d541a9517d8b5241ca087c10f00d604ba0b7c2e302dd2db61718b6c9ebf16a47af4b2d8c36192c596843b1ed545ee16682c914e5431625690c4a15b0b241668ae4840312c4100506f820642b239dc4550e752b9e1688ae6a04f129c8134181846e0602199c4ab20dd0bfe17f8332a2e7132c8b9432b8a3e0caa019c033033545e6238884c833b132c0ce502d88a6129c816514588ce45128bbc4b71e5d0c76234831c876b0f5419883b48783128c04283c0a2eb05242668621097a128a8b9c403060611e42f5844ea2e3119c2598fcca2df02643c8516da1d6389c10d8e129b4f128431c4da59b4e36928b5c00b003202728b4c10910d5459e0c88da103be365a8b2c4550e9119a625786689adb024c6b651598bee45628b1c6210945419616c9064a2c30f3485980f922c20f441ed88aca2c322dc1ea88aa81f30c0418280f8a2bf457c32c865711c9457e4528653115145761808305097a16241d44623860a0c0c31150b386020c0c85950fb894e43ec84d515b88f2100c18185ef22b304442275157857205040ac5155928e3d4c80c515381ce038c3f946258c4a0592334c0e9027619a28a6c2bf2299454618085a0a29f02640aa514d81d212bc68c514b912e0c2444e5149918e22d418488d8a28f0a1486d475b87da1d6a8a2c4b30839450e048809315950cae20c832a8e7b116439e514180060034050513f87ba30ea89ec5a30b3a140289dcc5718a6194c62a51398e46426a89bcc0d1812194c60546db831e0634155418383061b6a89ac657119d00e601c910aa26728a432b8a24a263145c84b512f8cae2d9a88dc0330341111e22284cb088e133488d47358e2e1cd2896ca89151644ae3298a8ca25302b465a511da23a2bf2891c2d9177933068918cc0a24f116c61c512585a60b441668ad6a247131c266817aa243292432b8a4c95cf0b6c16b8ae6a23f24ac49a8657126d447616a8c0ca2370bc40f7825aa233012429481a2a137114c84d4abf8cae2afa38cc1a30a931524337c7190d5508be23c8610830308bc1198ebc813700ac18a866f013500a60148180a22f445c70b82391d35445e11182211c1d42fe13290bea22b0cc41ea83b6a22722ec45c801ea2230304599510f8b92084a74fd10f0466087474f510f9d56089c77945a188d612ec2ec8fcc8b0f168419d83c2864312e41b983e90b0e0c841d14f95897a3e5284ac3d321293cce2888f3281070364041801ea21b00d428a835f06513a5e004801701393a4628d851f0c69369e6d38eb503a637026d3c1d703a2364a6d2cee31b4a077474a4da19b4e3a446d081d51b1d3a460ed8e909b4f371475c81d31dcd365e6cb81d703ba3a5a6cbcda703a2365a885c51d0341409e229902696df2dbc527510987421cb2312c4530c49441e15c8748a20b024c06a50f98ba243e2881cd7703a235ca880c0990122254a748c1e11d2142ee85d869aa1ff01f47ba4f6b897617747b58fcca1fb349c0aa50fb9ea6056a87cd04d01d243de38686bb048943d60ea8e06a1e7399c10d8e38a187040c22f90c2a1e3005407b50ef80fa435c04e50ed9f9a03da875d0eb21da3a8411b8e0ca1db08d41198e1ca1d73bd470b823f1d35404622b9010a1d3174437550e78a3a3dca872c03701ed057e258809902b905560aa848302bd438e25d85850bba18ca870c3b921bf11fc26950dd869e3d3a5c3c03d00821072127c639170e18da0c3c183030e093a242c69f0dfa1a7426280ad0662199c24283b6a0171a6c04984b12015436e2328122a1b33f347ea803f01dd0aa624a84970551127e04983dd019d112e1e483c70896127c0b9453788d214da86bc0370076107286ac1990c712e1e30d884b170d434e593864e9fc73f8c8114b2d8c962cb432650d1893a0e8a0b7c14902dd)))) (q (q (q (ReplayFast.packedGroup 6 0x1402026c17508e6013492146cb999e23dc238876b130a3be44a246af8c3617ac2d98fb30c650136026816c8933040c13981228887110c203849902e60e8c1d3803b017913161fa8589096e18e431a8f91093a4882244c0e304ee40720e3c90f096e0584262813b02ee11cc3b584d9130a0f341f7898b06e20afc06b84891289035e4aa8944804f0b2c1b884b102761314366848f0dc61a3435186cb0df2056c7da833d1f2e0a448318027011a035c05881c70cca1aba4aac98506e21af44bd890f096204ec262809923d2028c162868d0a863db47d58f3b20c62554818899505ba0b4c656863f091d122604c8489014632aa666c6bd12f623dc23180ff098a12dc3cb87951f2e1a7c35186fd240e264c79783f507de26144c5827720c60cc48c889950c82333421952078f2e1e5432a91911329122604c84b123ba1a3434986cd0de61854244513f8caa1bdc4ca4ef9823603cc48780e301320df4051897104ee359a75ec65513253a8607181549a3f09843a38b7e8eab1d5468f4e1d89661d548d045118a22182a70cc1171c1b05fc0b649c1856a481a327c5eb0c9d24ce4e0893300ca017c4bd49c1938228226d0c381069a0c521f1c3b107c5313689f8972847b30ec1eb8c4c8473003400280708447088c11c8da10476088470e42239c1a088c75e822b1d39088e111823d1d4138367068e11044a384a6d0c2391c3208a47144239847e08e41138ef89b2f0034002806c9b1736846cb81e303b2362a339c0b50ce61aba863c2d30e8526e613590c68673118c4dc406b88ee0ce400f806b06c93da67b490c4a4af3eac7b6813b2415475e258874d22e2038418391d702a9432e8658964a2130de41e5410f8006003c07b810e81b303640a74083a2120342026c135026201340188082a4ab101c20080f6825f11b4076812ea4a73f54928c5c90421493e0a1810905aa05aa809c4bb21c6404c3195099a09a03a43868f078a86055277ac3c1213115be2b781ce843308647508ef9045a3bd210cc2191d7a086c7834219843208847574cef8bda17a42808d4b19dd49062d29054a3130a649208215002a4622707ce0f04563aba842ce451bf2102c71d45038a064212926c2791e6109462f38250a497038c3a150219f563db481052498b62412a8cdd19b142d491e06c80eea48b0f6491483bb02d31c840b45243821a05d40b85241800e001414c81cf09ee085291fc34f062948f670f8e270476383a883c141220d48ee0728346a47303943a1433d82860b2c0b340bf817e0cf291bc857246b04442f79182a467098417c52318aae0efa906cfb323d5309e61382d905963142613cc0505a6309a892c3f30aae16242e250e198da195c61c416982d2059c214920c8b5b3eac7b685ac87771a7c87086fd084a0eea856d1252159433e22990ce81bf052c06f50c588aa4312087c477021d40de8209036824b118c09250ef880243ba847c4bb211d12161eb848486b311541ac474188b21d025c8c45917211d961e78764a45f1634322522b88b60f84056922aa45b0dd42b948438872210a8f2c2cf05a62fe21dcc0ad23ca0ee2915c33121bd183e2a9860ea4530f64673522785ba09740d48070a44b155c305474b87b202b422d871d06621c8486f8fab0e952d3e1ec8c8e926724cc0308b4ea4470a4c12e4b5580c22d5219ec3730679487e229921ea443147c1d14cef8aa6182a673cfab1eda02b40b48167085e339a21fc4c906e60fa421f8cee8aa315542a88500a13f100c84f521f8b9e433a1dac58d076948764b5921b87b230da1eac3e107aa25ba829c58920a548662c483f30745037e10580dea42f0dcc1e3521586e610fc1e550a786e60fa41d3458786e6429a190c40109920dcc1f4858706410c8e191841ca387029c8e1521386e645f2908c0a721530dcc85445ad815a16b421783baa41f018405250df8d3e3db437e872121be0eda8dfc3d90952134c3908f6d1f56482a81ec4a920790c8619091bea41b120c269520b86e240860569020a1c31a7c7b686fd0e4243821a2c0e70689302615d8c08889f186c8c5433b8676113a904cf5306651d3e0a7874ea05f10ec81741cb829a072c00f5207857607da902c0e50821480e0458154a403002400d80ee9ef70aec8ee451b9faa10842348f7a865b146c19651ff84fe09f44de51fd968e194c5a551fb83aa394a195c03f06552e4e5c98c308d571c6c3554d1f883a347c7ea51f9807a066a823c5cf208d47de08482cf02d10c7e23b80ed063d47d60c7818b04bd44961699124a3e72de421d8fb6a3e304ec07183468b9b17542e651ef81ce2ac28f6c18f031a0a928f5c61b207147a616091dca3cf0cc41e7835482bb022c0ae51e58dfe1a8c0b151e39f864162186c30d09c547867ce815aa3bf11fc0ad51dd896202640ad4f6f9ede059a832c14320c9476e048815aa3570c248d59062a3b3435c04f431f863e1d5486b8b87008519266a285a507de124c24a83c308921922831c3cf20c5475e1b88fc9071547560708f9e887f10fc25151d3850a0d1a8e8c375039a15ca83dd07b0d9d15ae251856b06f546d618391b4a0fb02b41b8907d02b5473622b85d12399473e0498fcf0401473609d80e9057e40928e5c3311f31448e16d9122a35746ac22b84ad081947262fc89c89f3302b41b88f98a38f1d5409946518bee) (ReplayFast.packedGroup 6 0xddc7978238826b0124337410b83aa07846bb85750322015c0858e071c1637f401b81350146027400a8377046a03dc1d184171cb504d601b80a3013a0e6c00a80f701de11b409a8fcd0222443c10d8e4e86571b7c2bd410b83aa07846bb80570aea382c6fe810b0a4632ea085c03b08320cac07b80f302163d6a705c1910466381e71a81d51ca101a6370866d00d1381693a8d7b1aee07646c24cc39c6239040ec8e369977396c0ea8e8896eb32ec0ea8cc292fb43d46fe46038c06077c8fd46039cb2074473b45178a4e19ba020c0410a2e074c0a981e11cb218bc72d8523846a3942020c04121ce00cc68881db1a0d145e0a98e3103b6390428b85bf1c7d145e29e81db0a463902020c04102a6145c0ed81d30c06390238ac97d12d6195c4c046038b7e38fc291c62f0a46391228bc0411c62078472c81530c5e145a300c383019625e2291c5ff0739145e72d80411c62078472c8e510c0216fc1cec60b0a35054e0a98e3103ba394a0a9c1d703a638da020c04124ea442c0a981d70082015c7019279025a4172020c1530082145c8fc839d0c5e102e7bc860a873b1aa40ed8e070e2a39fc9378e8882a747e472881530a2e1c5472a80571bfa04b408e839d0c5e2dd472d439d8e2a1aa42914153a4ea442c93c8e5300ae37f409681528083145c02b80411c0a0e74729840b1cb6104c6fe812d24f2054e0a9811d24d9102e7028e51008238142df8e570c06146a1cec7151caa16fc72b851d00ae0e743178dfd025a394472d840b023a180c5104e05808216fc28e85170e2a015c0eb8e6f1c163a0473e839d1c0a04b4734811d0c064662737c5bf0c5e146c8ce8e749c17010428b910b1cde382c70086010a35466650a809511f139be02b926f025a39bc82ec11d1cc7398c04a809911cd398e479809113492dd62058797012a2842291c057025a39646fe8e5b1ca2395408e838708162842020c51716ea3de4020852323f2015c73140419ef2015c1ce81a10082398e73181db1bfa396c11b8e509cc704b482e8e89233239fc703840b14412dd62098b7524e2076c7368e07043a398a938cdfd1ca2087472745178a2e176428d92711ef249dc0ed8e570c0a394293bce850c0a39b2938c62f1ef249ec8cec60524f1146e9388091012a2a8228bc517233a146c93852739d0a0d3c73f451b88d612ec28d519d812a49ca28dc51b233a3f32939c4bb0a360e74291831d1f9a1684631846d00c2285228bd27724e6145a93dce5703ae39d293cce5103ae399228bc39d0a2e147482e527383b6396c1ce851724e549de25d851aa0bb3a2482e8e84a4eb49d472c81d71ced49d60f181db1ca549ce72886031cad49c64c38099122549be20587970122025454e526d91ce02544d251df9546469c586926d142e196464184b708e613649388989079a0fbc63c8ba7204302b409d809101a219dc33c90211a4e477a936d1a7161a046c32c8c83239a31fc23384b71f8e469e9368989174e49bc50b8aa301c649c4142809102aa1a447f091a6a4e30b045d351a7a34e04a2937cccf24db1964641436d817a0db28d3c0610d7a3192897c2cb0286469a839c46f07d642bc839405ba25e2daa02cc05b00b149ae0bf817b021a3d9a3a1c4af01ca0b2c15a8742a4d301841eb80cea4cf0b2c1368747203505ae08485e705b605aa5d5c479175549961d080d08cff0b8c33f526381ca249a1c9c4bb080220ec2ec85a10c6600fc1c99074a4c31764235884c9f5317ac7d4525f895e481292ec0e304de055284ac09324ae19dc84a465d8cba1b7418c525b895e03940ab525988ea2132924cf2b02a912fe0498155055e12fa921c4b10126470291fc2e31ecd3e1626184af07f6050414686171f0941c625d84a2872f11cc25b84d90bb2168441d80ed20be182c2f6835b0a2a0e5c838523d9eda421a905c3d3241541f609d809307a641f2910d2570d19481e2298748a34f09dc0738346a2b31454304436b88ea0daa026c10d009944fe0c7818b04a94076284923e8cdf068c33785469f230dc492483b69f1f0b9c7dc4f2f89720c6c1d14ef987b6426a777d17311513af614080e500ca3da2043cac70ad2021c0e74e9d818a048274dc2cf05962f22699c18f031a0ab2202c405042905ae242816a999b1b84336806697230d3c04d4b8b899645624cac4b709b1264e2d290509323118c4dc44878662130423183fb01ca12bc5c881210b9e1a043438b291eca17846998ba288fb040c83780e3057e1a043418b291a4e121c23e81588d97418c22d84a90d95262e22c80ff027603a49258347046219a20dec1bd036e3a324c2cecf03623ad238fd23d0e3e469a112c225046208ee11d8e9a92f7089410c497192e2087c11a8e9c92e33a8c1148eee86b30f74184835892c712bc7c74955857e12ac68c46af896e1aba48fc2c323b9243e6a782a7006203da3cbc0d712e11e5621d870e8e4f097412c857f0e6606a400380710265071e42585b51711035e0e380d713221e5c3ca86570cb226544c985eb17122e2c7d9920d0b1a262c14e898507a225ec22d90630d971c9c26941c781ae2644255890e81af25544ca8963121e0ad4365891f096e071c79f8d45165e262c06b8ccc92c7258c82b899512ab25547cd8ebc92ab1b2c0e3891e8d5f1abc8bb46cb8d9644fc4c949459e6a42ac83748f78232)) (q (ReplayFast.packedGroup 6 0x37f613b8dfc9b1309dc07390588faf0df408583630fad2e5e91084a486c711c451e83f70aae3e9c259860b08920d8a3ebc10b1b1229547a683cd07de1f5c5cb4f4da2ee042a6c4cd89023e042c52c8f4187de45da6c4c3dd21061bfc1d080ad213a0fc2569c50302162eec5698d89176612cc5c78a3d07de0fd45cd8949175a2e9484180ad0dfe1a8c52f81f702760b4c0b34b2388c62c8a6c4c5031776042c4a481f705a612dc35e8b9b14be12bc6a989d908e61dac26c8ba5079a0fbc0498309175a470467386ee9aa712bc07282d3218e0bdc6c44d458d2619f48824a518eca024c52f4a4f815a0f5c19880ff1e9a0ce2516c0931aa5140e28181f68c272e1c1a44503821612dc31e85030c26047c35e8d4514aa29644808f41199e11cc516876b015a295c84186ff0d4647dc19e8a4f206229427a0c4b71a8a296435e8a551202267c03086f7133e24040bb8a2d23e602b41638f408f2b12dc3ca8fc69eab12bc80f47d98962024c09d90bb08f5184e08584b714be35145d686f715a6184c26c876b079a2e944a487d7a4ae02b433b904a8c27042c21d846708e63edc5d989d9058e147e6c482f7173d140e085811f0c2645e43ec87d71f650d8e1b1836b0a3e428202ac0550a053d0e22a8309079e0cc47aa4e8984d61d62740c13b0e7939f60049201234139d600e800b01de46821adcb8f0e9a45c401f83f506b539be15c814121720e9272dc10d15a9059609d8333193e0592344c5e70c2e0e9434486449caf12f47a14e4b9c9606fc7174169815a48ac914816894bb17b42a786108217042c52e4e559fe23cda085c1f70216195c309c11f14c1069e25d84010b42176441d860b0c260c0428a803f240211142f685e9248e14040cc81a69ca709948614e4f87c2465a718c4f10bf2085412c4e0b80623eb2703c4bb08d617644e6410b83ee169c085459588121652085c10b0cb2415408f8a5e8a5b144c296484f84d6213a085c6f70215275e7e086fa909f040c2d5c28d1f86408a085c5ab176e415c7fd810a8b57214442790550b56275a568c0252039275e2f590570c26417c84889d715a207da702c5eb0ead2ec6077841c8c9706f468e416382c61c8421484d28a5b17ac327852d0c952e06184876495a32e04568912f176137f60738f689b1304ec22c923a94bb047c52e4d8788ea155c85e4d8388be41ba190c4b9064135de2d085d909763a447a34d319a62406a0a7c019003a053c84f4d75874a050415c86c90d2a258a689c5cf1f790d6603183589a0f03a46834359895a0d62687d0e70d5218d2686c05f0d8d341e25790e899e341ec17c4ccd8956038c0a082b90d8d32de1fa8b8e973f12bc91c483f896241f2243c061090d1c6e2f38109059e0ac430b8209200d0d1e09d83468e3305dc6a646df88c2121233ac5b1076d093e25d861b049d19ce1fb8b8e8cdf040c23184888b2b039c0718a5a8abb0f444a345278952134a23ec463082f0cc423e439b87de2e7a1c8c471107d0d860848f98834f1594319410b96e62b442118b80805b042c36f81db034e35cc0168e3b0aea330c65c8cb700d106de03c83b10ce6061209ac527037204d20d3c02d0dbe067c0ed8f7d1afd060e1cc80a28257149438c40b58a520ec405a85950e3619d208ec6ab034d01a601d80a3058a02741cf862100f900b6095802d0cde1b7c08581831c0e38fc1b08df9023a01a471781f11bba06dc2e18e3c836f0114012850d069a36840648ccc80d337e408e81db1ae600942868047036e0e4471e834d00d236821c8cdf9197232dc10e8e330aba028c1c8839b0c5a10642518007053615fa1b0c10b03061b7c0ed8d730cde00dc1b08cb9060e105c07b846d09763f3431690ee882f00dc0778361802a02720c1c02d0dbe076c7bc8f7d1b0504ae01686df03b604ac0198cd72262343a095c10b1a0a042c0168e3f0dbe076c6b9852306c200bc1838575014602740408416805b19bc18386df03b6042c0168343069e0d2c0c18cf1196e32e46b98d051c7a00dc051809d0736003400a806f025610648764cf1882600f40198cd71a1a028c04e839b002a03dc077871788da3f320c1c02d069e042c0c18df9006633c20c1c10b0dbe076c0c18d73005a0d3c682802f1c0e32e465b866f0832157611b8e44830700b41a786a9030600cc11b8d08830700cc689402d805a3df40c14549809e42940d78071022240220c1c6df005a14340ed855d0d52066c0198d89007a335c6af83170dba1a9c38b81831aea07bc0f98d7d0e62361a189c1bb1c9100b636f81db021635cc051810b0dbe076c6b985491c5e14341be81ef03e638e47218d07062a0c4c010802d081237e4878809c9a0f157465dc6dd0e2e1cc22a4c10b0a9234144bec1bb12f9152608586df1c6a076c6b9802f0a4e06e42a48f7100f637722a4c50d0a912dd6017807a92fb149c1a7850d0e3315240c1466f8aea042c3378cc28dbf39440858e310d52396c0cd803d046e37f2337cf7d1c090c5e0168316834b011c29381bb034915ee0da852700921c6211cc35f0471148e017823901391066316863100fa0272085c1911c0e15d4085823312f9105e25e83a2821707540f08d770216341c0178cbd0aea2dd430180a3013a005407b80ef097211b403e8417073218b47e6441783aa07846bb810b1a0e00bc2ba809d0146) (ReplayFast.packedGroup 6 0x116419c806106121a1c7b291e691b30fdc85948cf91921e422aec8cf0512157446c84c7096e053c30d88b70e861ffa46cc8d9115a1d0c3fb48d99f7e3db439088d9113245844a348d982860b2c07f8a5a8a4f0f44293455d84de233c18088290c361684265881905121f540a7828d096e12f4693881d10261c8c2ae48cf8236195c46683911039233608d83910cae1fdc6a988ac9197130418088ab0b420dc48c088ae919311c43b548b78602168446c48ad8602168446948998602002c00e8019002616843f942ed8016007400c801322fe0bb47dc487f84d616aa431c20905923bc240ac3010016007407791448fdf04ec7e290588f8717bc52f47938c422b32252c46b0bde461a137c7ef113220543e1830104de232c22f86570cb212ac46788cd0b4245844648b7d01ca1c8c3928d271fc23ed44dc887f2062218a137c899102a1f0c1828403098e294425b86bd115a2b3c46682850caa233c30d84a3027203e445b879300c209bc25240f987ea03e2567c6bd115a20543e183010016006400984710b421dac46488b7013e1e4c037809306120184671481591320c0456788cb098e2cbc4678b6d102a1fbc32a88cd22b61684431914d11912db659788cf159e232c2638473021a461c5b688630bde233432a889896db2cbc56788cb02ea11cc08684c7048e3e6c2fd4b2f959e232c2398b2f02ea2de2597c30308062b3c46584731716218c3f78899102a2b5609d82cf15a70afc68f4acf91320c043f78acf119a2b4c4318657119e45cc2d0810d1192453440a4ad3959e233423c889908060c0c5c59134959f196444c4acd899a052484f4acb8c36053a564d0eb22da08741138eae94bf131c238918694b7458431246038c06330a52cc13b1732411252bc5ef14ab133408b918694a30c0407080e5228a23224ecc4bb0839275609d900b210d274e6c68d9f03aa36da4e8c08309a5166624b8da68b2f00b473644e18b2e13842cc49cf963e321441f8c8e933f12ac8aa4949a3c605524a1c4bb105a3f3418085008a0f02640488988816b156c05a43178a0e0d3c18b4917857204dc074848c92030cc4184837123ce3fdc1db48e98de60e2a39cc14108c60c2404980e50e7121268a8846b1aed211e132883d81c63802402ce9f1c491ed62ec86368f671a343488fab1fc20edc21791468ecb0304854473b80c237f2302c455220d140e08182091f5d10362f9820d04b10fc60538b3287370f4c84a4327a1e63982085c10d16d90206040840d02160c9c28186bd17390c9e040850303ee1954530810b096e020428181f707e219545d783ef09b210d48e28bb507360a14193894b01ca046c03081771ed21cfc5d38b850b2b0dcc8ba439b87e20204281810b096e16540408503021611cc26c81f70caa46ea193c3f102160c9c25b810b165e181426e4327821612dc0858d4d07e20d0c26e8f3f0e16028c1cd8a5912862ea4049830900c2335c1938d7e8c0b042c1f789d289b7018423080ff1fd2181452743f183ee24041eb83f10662020423084db00c20d54376866b0a0619541428d2114c1136e48087b507e20204230850302161cec07087b308e6136c53084b10126490c3b286ef00ae3eac09990831cb51ece04085030b291cee04085030f661cec2ca810b1a9a0204281817503ee195456a473b87ae1ed41f883310102118428184db14c21cec5da4803924e3544921473b8e76024c2ff90808f6b020428187b50b291ece1eb850309b629844ed813b172e1ed21f8c081081a1ecc085830707e24514070850314c207dc281810b1296024c258808104f20afc83e815515aa1a446678fe12056276a3d9c10b07e2119c3d944db881a02021f8c0810a06136c1f8840d14c1136e04085030f6a0c2426d47b5821611cc3d9c0810a0607dc32a876b23bd0fc6040850307e2165620689da87e3020428183f109b72ed4206c65503ed0fc61838309081a01941f8440d8102140c085840d079a07dc32a91df0b1213141d582af01164262206c08101ca12bc230840d174618142ff81291f124812206c6e70dda152c3358b8c8103042c206859509b605d40fb89d914be252425b8a3d1736118c03087b3174a1dac1fa8589086a119c5d980e50f6a2eb41eb83310fae0c1c1d583a301020274017803719fd1f5e2578463193a498a3dac4af1cae0dcc1839175081e2e0a3d9c40d0b2a042c26d817513b2252425b8a3d173601842318a5f06fa024c25883dd01461ecc3b28bad07de471467283271b9d1ece085840d09b60df405185951292297c049817513b207dc25b8a3d17360184183830917664514705827719b9136e206810b199e10342ca810b1a9a2ecc4ec8459096e1c2c26d8f3f12922eb45cd8ba500c212b41848a508b2b042c66787b30b2a0d6e2ec835b0c1516560fb810b08e21dac1b183f1023e0a0452b8a5514b620f42ca8f688f67042c8bb83ef079a12dc238876b06c6274447489cf0f6a1ecc4e9899f0126381c4e689d50b9e0c2422a9080881b2b4c3eb810b08e21dac1b18ac9159620144019177096e273470383cd07de173c5678917159a12b4184845506e20cc420690810e061c247d58f65237a03148f347d7821611c43eb876b14ba0d8c4248847172a12dc4e68e070bae352c0cc85cf1742160422a8639055e295c09d87488faf1f5c480c11f1201))) (q (q (ReplayFast.packedGroup 6 0x12c4049820120fa185c346882510723eac36691a902ea0edc1fe83ff196632c42c8858f00de1f34054850d00b232622acc0f902820ad42ba8559079a20c445f87a306e212c48e7483181f21f0c2ba8141056a1edc04047c38caa231a2acc57501f2050415a84b7132a020426e847302ee1edc2ac88be8f6f0dc41e784b123ba02647e746ed8caa1eaa2acc655234d12160ae812101ea09bc45984850caa22d2242c7e90f1e0ad407c88ab096241f44088ccf0f7e1fa449c8e7514a105a6201830308da2e2a0aec12101ea057409080f504de05a43d181210cb2195440e88e11ff6108c435416982d2196432a88b1103a238430d846106620f5c1658143015a059c83f85e10bee45a4242416991ba209445983d9059605a20aec15d11ba0d9637b915e82bb196432a86f711c1048607a826f0602002c27984eb00262294418878d02420d9444980710ab20f5c2a28063209235246a386ed0d0a19ac39287b71142057438e47b786020fd48a58d4d228a05d407087bd050e04a21b2c1210dee1eda036c06d06c91ede07a915f0d7a2282090c80f02861e3407a88a5051209bc31288a108ba457c8df84cb0c36048444b462590621e3413787e501f2225c1cd80630d7a224a252c4b71595107e2678178861b132c25b861b199e053a185c0a901560c2c18642178c3612dc37b814e82bb12ac3f24121897a053a07ac01d051213ec10a815d083e002c27581210f9622b4204845901ce03d43fb8141057240942e781a10e250486137862507b2107c18085a102421f1c25387af028203a415c84a4824309bc31283d902ba048410b91550fc91ce61048e168e272b24875821f0452383a312c1210f1915763908526894b34ac84d448f8b4203da215c08122ce362a11dc219085608ec4b8442b843208c44b8441f824209bc0ae841f0f1a10ac407810d1dde1f9418085a11aea2272215c8a107b211e4180830305aa05a4449855721660fcc1b488970fca015c1cd441f88f20574090826f0032004c3c6885922b6295c40780c302f644a21dcd05b210d08ce1198e5c85b30c042ae4217842e1fdc25788ac842f12ac253889882bb0484137815d0f1a085c39c880e842f131c8ad8859051213041808161028602b492786a30b4212dc3f2814f113a18541fd84af091e0dc410b416b815a28b20aec12102ba203c0b582179192225a0b5c289102a22743de87e501ca11c452b8859003a13ec10b800b01e200641be878d013e024c1048d6482bb0484137815d22ee0f343de878d0602168444e84ad01fe0dc40a1816b0772185430b858d20a222a20b5c0ff085505760b084c705120c042d084b702ba1dbc3cb814f0eea186c25787ab05b2262a0aec3010b42050c137800b003a006400980f90f82444c07f90930fda1a6c257841e82430c04090815d0c4a050c252816b0e261edc2d087c30f8e03ec7cb82b10d36349c4b187ae8e2705ac25284c702ba189413783010016007400c801322b616848bf88670f020ad4257907d01f221820b5c26f02ba189425284c702860a24180800b003a006400987130b4212dc0a7861b119e02b446488d92226231c455845502d51c4e2638143051211ec3898615096e053a389c8d906e20df40a184c10d361a7c8c088cb0dfa226484182b509621e5c180914501c234643ba44a582ba189425287f7056a04843e58143059609bc00c801302f6030c3cd80ad02ce32d47b6915b0d9e21ac41b826905f10576252812104de20cc176873911c2185c266915b10d613043fb814102ba22f41b884b1074a09843649005085a1c4a0aec15d0fed245e8b5915c82bb050415a83a50d921a54456915d095e03a40ae483989820df41b884b10402024c04f868d194a1b32419c7cb1192236440a87af0ede1f043df87c7056a050410083090f631a4c37992428e7305d47cd4625894a09bc40e83011192236440988110ef21f542588093056a05040ad86930de6490c184855d8b422062252c4a50aba195c0a888288abb157414482cb0286195c8b0862502a222da312c00b09f600742758625213603ec084872322e621cc2a5915b0bde417c10a81a11072173c13a90cf1996089c664455d824212943d8814305960c048b085a10cae1f1c3e886251f72042417587b6894b13340908657108222dc3ff87d122c2456c84d88730e421c8c16486c51a4e245a176c10d22e50486137855d0e72133409080fb085210c408182ed106621ac52b84a508ea234c45884af081e0c2445e828d0d2619f43468fa5056a050439e85cf127240e48ae88e10c2a022c1668f850c8a1e6c1d992689067157413787390242040c17680fb0cae20cc1468d270e46458484d4833899a22dc2f5918708d624e4433412182422264090826f0aba1ce4456845f09561222417cd2723d10486137855d0e721164417824714ae11d4176828d01ca12bc2d586911a4e103c1408fe10e46048441b8833069a426a176c7f70cae0bb43ff482f88b21024137855d0e72002c00e8019002620bc3fb917f04d6458484d87251fc2454c091482f8b5609ac140882e8e73046c40a847114ae232446c87f30e722946457884f10b91ce639c810304d6294239cc8670f021ce44304a5182820ad4005801d0032004c2d587972226080419ccfc306711fce005801d0032004c8bf87f30eea1fb43f4810304d6) (ReplayFast.packedGroup 6 0x1b42fe8364819f0164403880f00da195482b882880db035c078806d019e1f5446c88c910261de4049800b0032027c3bc88110602002c009880100e2018c671830905b103c607882e102ae05ac4544157819e12dc07880cf00da11c426c83cd06d2227417084c701ae09bc005801d0032004c061878d015a05a41c887e501ee04e48ad84af01d2216416d8ddb19ce0a8c14b868d1bae37640ab81d701010da68a8806c85c303c402c887681e301b406780f101ae131c8ad839082d3131c1828403096e458a078c06d019e016413780f102d221520b5ce0500d905a60b4905710e505a6464886111b221743c082d3015a420c37f86a30fba04ec0b340f1819e01b402c826f02120b3c07888c911b221f443c91cb0f0903c6067806d04de03c479d869b1a4e04ec0b488cf23d202020b4d177079a02040aec2c1204103c616780cf098e01b41378305080612dc31084a30eea04e45bf869f0dfa232446c87ed21061fa2067c0d7019e01b402c8887103a03c447088a102ba0b8443588ad229a1fda0aec0cf00b2221c03680f11f522382078c0cf1142033c06b881d00da1fdc0ae80f110d5057606780d7103a01b41698059110e057446687ca82bb0b748ad8cd104ea20da078d14d1159035e067806d00b2002c1828403003213ac266816901ae221c3cd80f10f960bb48ad88e110d60b443fb9175117a027c04982e310a220dc0d081931b2103c606780d700b2221c036811b02fe1fdc08d879b00160c14201801d003222b420480e522ea03c445e809f201d035e0b4806d00b209bc005801d08e2295c1b48175102a03c406b815d02d611c452b826f0016006446488d9013e1fcc4208301118e45240718d6c82d71f447c787b882bb11c452b817501ae2054180800b003205ac3dc87af0f8e232446c809f0f821efc1e98093061205746e7416b902a11c452b83f9119205aa1fcc47114ae035c005801d102a03c4180801907f2219c46488d901ca027c43086c310b90fe62388a5701ae040c13585e7102a130400580190026232446c809f00de0fe445d8fdd115d0fe6081826b0bce13041fd845920461a045948331073621e206bc8150f02035c3b78775119e09ac08188d90e821e3a1cdc4b70f250da67cd806c82d723643f9416980da05a4180800b0032004c46488d9013e1e3444b88930fca024c0b581750f7a205403780612296338a0b5c78d112e024c1808d4d229635fa0b4c0cf1141048622d90631f561572067c91700da05a4009801901860484267826f06020c0c0b583f908ea155c1b48057019e02b416c881307b21f5484d872d07424412067c3d90736204c16c84a908a61f5426980930e5a0e84067439b860216841ec840f11320e6c45d440fa1361cb41d080d282d70f64859816b015a377c267817a82d70c04005801910260b644088309013e410c3ea416980da245c0b4826f02420f642678301060605ac44b84a90b4222743f284530126134c391872d0de20e84921914b112611d42ab836900ae033c05383bb85c605be935816e82d701b448b83010b4204840b5826f07b20c0c32b88b7118e1ffc84d87230e5a1bc41d09243229211d42ab836900ae44120b5cf8f02d3210402c888f0cae21da090c79104de1e34090877907a20c042d0879721361c8c6938775027647a43be412180b21e147c787ab0cae1e3207ac0e5137101b602c888b04de03d4036812082bb13543c9406d8f461f343fd800b0032004c07c806d117e027c459806f01260f4c0308ce519ae13543c98176824301644458121104a0574053816f01ea05fa0aec121104a1e8c46e826f00b2222c182840322ea1fec82788be82431e8c07a87cd11ba09bc1ec80ad01fe1fec09d8db3128d03d602c888b04de0064009812101860574412817b11ba1fec25587a307b202b46ef80f502d21d2c1f988b282d31e8c1ec80ad0ff6058c2c6813b085210bc08490df10de059c328864311c9058e255813b07b202b41dd85ad02c503d63fd87a30016006407a88be82bb1e8c090882504de22943fd80f9117e12c483e82c110a5048602c888b024219fc46e412180b2222c090905711c9048632b88a481eb027c0b5405981ea0164090865902d2057415a8141081e12bc35e886b04da0b243cd82f90da2349c0ad809110a1103e35e8141056a0c04182886b11a609b4164879b05f21b446938201117a12e490c415d82ba19640b486bd081e17dc26587cb08de11a4469874312722072237c465050a0504180918714aa03ec40e85ab0596474c46980e113b101b6180800b0606004c23783f700d9103e35e830d8caa23820b4c6bd0fed0576201830308ee2e2c32a86590d7a238207ac059024203d4137816911ba1fec0a082b502ba235c3d183d921f6024442941698d7a01620aec15d0d7a23720aec46902ba0c043fd84ab097610747e680e10b9e3ed434886b70e5621bc0b4915e82bb11a4180800b003a12ec5d84059824203d4137815d090a01643fd840f01f2131c14484b70c360c340a783950f5e39d43f9440f8caa1ffa10bc309081d016602c84c70512085a02cc0f90ab201643e180f90dda12c40a082b50602080483e86930de6195492188292292451423380e10eda3e1c3e8476d850a0bee03086c680b3002c00c809f02820ad419884c106020bec009876d117e1e8c4728371079e)) (q (ReplayFast.packedGroup 6 0x133c36f88ae9163044487b44858d5e31ec24288af8cae31fa36fcc7b0cb2054463e46af8dbe31f454e87970d5e31fc0158be71e761a7c33e91770d7a0f341f78c5f18ea02b484e8b568d5f1b7c3578c7c8dbf195463f8485890a3fec5f344858f2e1b7c63d865918fa0b3c82a92410b1a121463a46df859e042454e90870d5e31f42f286490d7a31d436f8c5e8d5f22ec45c86ae80571e5c01588af160d00ae6678a110caa31f42f7847122ee2a7407983cd01c61af41f78c5f0b4a01cc4998c7519fa22642dd85c10056340c680858f01ad22be457865518f922be1699177079a1af41f78c5f16ae31d403180ad19ce46da455c8ab115e3adc0f18d94915f077c0f08dc29157374c76181dd1e49229604484a29133018413b8d1b01a91b0e13b91168d131b0c34489a0910f076c69a48839a96273243ec2e310f90996132827704c226ea132cb3504ca26f243ec5a9089521be1b4827704ea271202dc86f00b521e632b865911c51e4e3c98edd13a6074c7554877a3fa2d22437c6590caa2da2433c12107b62864611899f154921962c285890b423f7c01f829d20e90f0e181830507860062129c07f04a6218e2b7863890c313c42a785de90bb174c42948558b1a2bfc0908b0e8b5712b42d54637897618742ea8636836f15840db48538b52006489e485186e2050430b86cc861b0f6c186483781e6480441b483d880241c241cc009003603da41bc199202520ce23c8a5d1a9633bc82f483181d2038c4f9482ba07e097406d90688c1b3f7c30648258c863822409c02d1cb1184e25d819f0c25108625d8420902303a40718a228c27184c7e6480787be2d6a400d1dd0a4f3d4c29347f38bde3e9c03947ed800a43c211fcf0d1c4208fc752420f86120f6c81640158422083c27b8015039d1fa604890988fc309fc071846512911f763ee8e4b1c911f763ee8e6b036238fa3eec1b5037238d23eac0ff08be0c323e6c4e509de434a191c3232089172e10892510b96417a3e3c0911ffd1bd67d99258897f0f7c84d80e90e46349c25f469581261a5437a8f8104011f0e8f082f88b6f16dc16c42b1857e0ac453e47c19d362b8c1648aee8f7f098443147b9827640423d1ce2f1c72092c719479b8f361e8c74981db1b211e8e0f081d51b451e6e6e58ebf03a63baa141ca3f050629c23c9c9d303b60784747479188823bd23c7c4bb23591e1608b82e920c11e068b8882b0e991df615f877581d21dbe4b1850d9eae4312093c4630d0a3f840938354862b143401583148edb074c040474b986a318432b8c648e5b12f41d3471f805a361472c81d31c811c6e13b883c8e2718e425e809e8e171a34214923c8e03038c13d8d0c8ddb050480846cba46a21a2203c4071a391b0e07480e313fd1a8e0028f588a2b11ac28a85db0c111a3e1ec90268d13039c54345158a2a144c7e6465f81c248222ffc2d50bfe04da328c27f21b518a600380708c4b12ac38e4623992205d458b4407880e3b420b6c10d02ea05b2300d06f084e140a2ffcd310d91101e0e08e8c880b101c20245fb88f23faa026c2e900990cb61719060806b00d41964491892210d485845cd806e495221bc435086d0f8e06483e2816b031c05a43e387020f8a116c22d189106060c082930e2516ae22a900089331cec60f4231869a1802116d1df1909060638f822d0302384411a8e28843308c44b8821884770a8c0bd423192f608ea116c71f030208b41188e12816b012405a43e389320d3432f870107c502d603b80b48b4b0c9483c91588aeb3d0400c4571895e262a20fc161083d15762568f428ab30b5c34444dd84c21c6a26ac45924c512a62338e1c894b245c90644998a1a3682242c0ad248911de22c925e88df12dc385439b8c520e6a044c0890ae111a63118018885f006481b41ada27e06b2207c4c12351100e236908e87f3132490a43b988be41621cdc5f30b990da613c91fe86cb12cc8d9432b85a6448a191cc9f04010c662f68533045d0c3625583b885c306ac12e42d98582476a14fc10902c909be75485ff1d5d08ce0c98d151d5206ec745416989720c8a0abcf730336139c00281ce81af14341958318819f089c119406d9c5e391c10d8e4880b3219443386570cb22fe45fb920d1f6641542f58be70b1a169414e8bef07a21b2c5ee401980b20064067806d04de1f9409d89171142225c3c6845d237d016606786250033016431080cf02c201b4137800b0032035c25b816901f21af409c8157013e0a8c1e6808105820b640ae87910f1e1edc2ba86390c660a7c1a4827913a50b66048916e854712dc26e899508e605da0abc65520ae1ffa06bc06d01ae196418640d7a0ae0166067816100da016443b80d7110e131c32a84a5111d035e02c88770cb201b2067c059054621dc0ab80590546035c443806d019e0b643f087b910ee0a142668305080612dc40a861b072a220c2518855095e039409c8fef0eb21a0c2e78d271fa63ef216cc655111d0a8e06b81570546033c03688a120661fdc3e580f111a60394182840322ea22f4232886b09321a0c69388510582453a151c39b019d05ae2268fba82af033c266806d0bfa04340ab816b054611cc34785fa854705ac06b806d061a22820b5c6f7019d055e06780d700b2221c239817516f20164447806d0caa21da06bc0d7019d03c625d879281af) (ReplayFast.packedGroup 6 0xabc15a8bc904d6344c3ac4a118c363fd40a88a11142727a48a686f7136928460a8840901e649340728e010dee05e243fcae310fe2bba505d0b717d527661988c6e93a712bc8118f8909a9271624985729377102407989489373349c8ab49b193ea282c509898b82821df2359c97b01d21aca4bdc26113cd25c620480f302f225244d880e904c238024a4c0e504ee3802472c2bf0e1704ec4b1870b0e9122e679984b70bae18ca2d7c5af00323ec23cac14105921e52359c2090e5609043598429084e3952296c0e10ec10bae26583bf246a456c175852d0bf51e564b18f9d246515668a689e689b71df44f0446f895e27745df830909a905b6590849702d9034e03083d701a509ce26d82730dee1e52139c27309b615642378a21162e325416984b71f8e1144457c27723e111be13988b90ab205dc3cb827309b60a1435e846f0caa2c646368a4f1911156613984db0ab2288464a86bd18d61e5c2318061115e30ac5d982c101221a2c5fb9111190e0f5c471c0e311311a2e081826b05a21a2a457c79714421af4635806108c6050415a82cd115e2fdc1748797144231ac03088e300560f748828f2b0401238e3cb8a2118d601841fa8765190e0f5c0398d42915f0b3415a810304d61a2a2acc273117209cc26d87970d7a195463680610ab22ed41608091115e19e46938ea0915f033406a80a7079a0f5c43e8c888ab3136c1398655185a1e5c35e8c6d00c202044578559005522be36483dd1a89156635e8c6d0f2e0fd43b28751191109ce62a89ff04e62be40fb82c30fc202443cb427389b61af461c89ff0f2e09cc2ac91111666312c05381f701221a24161924924d1156626d8081180e1af461c89ff0f2e018404888af00561b241ee8558915f1af461c89ff0f2e01841fa876518961d461eb8073014909ce26d8c550d7a30e44ff879700c22f443a886870cfa07dc0488273237200aa139c7970d7a30e41fa876504e60f5c62544db89b622bc89d84db8dee136c89d88af915e19544638c92915f32443eac6571929136e3cb88e320ae3fec45788e519222c5c3e084db07be1f52472c0590cb22c5461482b524cd22be4578a1e91c71e5c4ff8c5315f2136c1ef87290fa92366086923e919f050415a815a919b3e740aa48bf8582020245cc655144509ce62a89ff17a209cc3f8c0f30d12388a02cc05917e90de61bc85728e0b0f74052440f87a6103a364c1411ef516de0aa85599e56035226dc02b09b6020e2ac87f10e0a020c01584cd051224e4463923522b6042a2acc08300561c142ac808100b20b2415a814109561e5c13085b68ab301642ac86f7118d156644d84a518ae1e5c2ac83a50b1a1b248928fcb0c4a4382382c02b01061fc445f8ffb117e054438785e100b2233c32c88cd0e0a22e2467caf90846315245fc289119e2704144805905e2162445f8289058a082431a92511ded233e4639235122e042a45fc2d70592315a45dc6c5026d22e65fb901b162d1fc6041802b0fe20a2426780f30572038c0bf82c51c051fc64ff88b90cb21fc451048af944219644ff47f18f8a129202cc05917a11e461d28a228107020c01584db950e195c55887f10cb21294557443f8b9e417a041c0830f21042e419861f20d5020e26d88af0106415c45f88ba810700ac70284cf0c42162448b90350bae174c21f84850292042c171926b0f2e34cc05380c1227a449432b8081191231b404883d901061892242c657163110fe3108589206a174c2eb84bd122e12ac267889b15f207dc89e814902160b8c892843f24d61e5c61c8c4b014e18941f087210e463eac6938f3909161212466c659162d22be26d88cf115e236446648af915e2366267816111a7044416e85ef04b2082c0bd890e919f233c4699057117d234e70291e50276195c5698bf8919f2f4446788bba0ae22ea467ce0503ee04ec2558c57208a1a6c69384850f2d233681888be915f31543299031115d0f2e1e58018904b02ec00f44db89b6209453c8a870cae232e8188ab0904b20943c8c79100551d4e3a9860a8f23301c32b8790904b209426d9031118f22ec45fc657115d22ee62a865318ad209645d84db099e00ac8198824917b038c13b8e20904b133c0bc903101e6209438d8c56904b188448b8fa320720abc2eb85d305ba44fc89e84ab0cae2be40718825249522ee26d89f3206222e6511865713fd136e26d802a8f23301c32c87911855136e267817f09b522de3928fe11b0522d67ef8fa68dbf3f0c19944db89b61b7a457cc570cb2325226dc8af09b522ce0488154915f195c4ff8a8717a22206079884689b7136c3c8c881094a30b236fc0f30dbe19644ff8a87108e2f4236fc0f317ee28844238aae89b7415c0798a2317f2211c558448581220b0c0ad402b988600ac36f8c7a82d705ac7f6439587ae136a015c39518fe1e4463e8c4300562f9c2f3848514222a748bb84c30d7a0fbc62f847d18e91e461ca8c7f0caa310a357c0911abd12166678b07090a310a1cac395160e1abc62143958c360e546218a9d17ce12145838ccf142212dc07188af183618843c88c7f0caa1e5c63e91770d7a0f345d08c5f012222623c8c149099a0b9c7dd879116e122be2428b07199e28440718103059222bc63f88b318fa3cd48558650916712144208b06915f1b7c63d8485160e42fc6678a108dbf))))) (q (q (q (ReplayFast.packedGroup 6 0x16740e6811f1ee648b402180a3051b0bd43cd425f83c235ea10bcccf1332114c10b82bf12d205043a485cf0bf605344ad4217999e2664229862102920b8c5278d3312961eac4c782c101d2085c2c490390bae174c419885323a1085e28389890097149c0aa40438c4220cc27385810b3a07347b9922d01461e4a000c4cd0b6612bc1fd804b08e2232435e9177096e0fbc0008043042e17bc08b82bf05be173c12f830f01260a3426180e902aa143434689ef10a2281a187c8ed131623c212fc9f10c0a281210bd17707de1af4464821704be024c15f828d061e03a46ba850d13dd0c3e4ee814109b5097e47d88eb1aea23b210bc8c9142e27c46ba89e2808745dc1f783cd0d7a232445f80811cc6010c59980a7042e097c06886791a4e03a452842179cc6281447989bf01d2018c2db40439192020473188bf042e097c146861d00862782146c4af0812283c8cd8a1d01d21154401425f895e23c447a8455061203a47a78d51124d085e50b89e311e6010e0748aca8003012c8bb83ef08e212dc35e88c9099a16cc20480e5008600042f7811701e60b7c2e784770e1a150c1468217061e024c12f430f92be3af4494421781ca085a16fc019208218242a985bd0c66126c0cc8011085d085e59d82bf075100062d982df01ca45dc1f786bd061e085c049800107821c342a1825e8783039423790c51f0a0dc45ed4001857e000210bc217109e1d044af421788b212bc4a8821712990c3e072917707de0f3423886bd119212bc18783c117822f640a082b507f3018413b86c68783040c4278c0f090e3062187c953109e258216fc6bd11920c3c2e382770e761cfc60b425f857e0552021c0e522ee0fbc1e684b70d7a232426684090c42052445f80a3010203cc021825f05be2ccc039918507f202646518d6b0782190c6b843f987f202442db806100be2d321fcc979125e064c0328cf284bf020405188bf0c42039425b84af04be0004246815519461a4434984a31f1a1bcc1b7838d88ee411c1c6425f88b2039412f83f9012216dc0308bd884bf130c4a98979130603d62f384168087102407980811192028c45f81490c4203948bb83ef003212dc35e8471099a03d428385ef022e0b7c65185a523ea01cc8c280550086097c10587848d670f740319104861f0c3c610461d81d2143628681548b8f260475e8936891b02645b743eb91920d8a07ac0e5095e123428381550d223f847c680f507d61352246cb77173a1d045d3404b8b66012c2e3865705fe123430e85ef1f4e26c230ec2ff0b8e27d46ba89e6891b171c17f89f5059a0ad4246861d0b9e03a430b8141095e1d248ab8427219a1a348928fa5245d187681c84a111d1135e15a84d6891b0ad425789e7091a173c359448d8f961f2425e848c8b8f0bfc4fc8a2702820ad4229852b0b8e05049128a9c8b8f050415a8a2708a6143c295c5cf0e91143e25e87d10f9e123681c861d0ea5061e25e8589207218d424e82af030d0ea6162811f1a1e064c708430f96b60c3c63243118b9e397a17fc2bf081203cc16280e502fe380a17ec70d01163c1a128c2c5202a441a0c3d2030751012e2d989c70096195c0a488e913ce0b444bd80e9081203cc1718e20809716cc4e38657029223a42d989c7057e03944ed8acd000209dc02585cf08ee1c342a1815501322dca025c45901ca12bc5b9809902aa1a447f08f8d0252249c8628057060e2f7c2ab84750ebd000622c80e5098612bc1fd8e89020603d413585e705a21d044e986810d0619ac21982fd0a1e0c447f88fa51a4e0934128818702b212342e3804b0a5604fc09e86450002138c2c782fe959b2fa407a8fe10da61e524edc621095e2b4a4e3cacd144e40cc15f80e913d609844e38a17097e23ea4e3c4530c4212bc81c85cf13b6104438686bb048a064c4e34acd829223a415f8acd01d22b3c58384bf12b52c1e08180f504d6274c7f18683070643f2567c621095e2b3c5f68ad384ee40e42e78f8b01f61d62567ce890b9e40ec3ac4acd8292188447480e917fa3a2407a85cf0d0640e42a58c83218a48946384acb857e29446938ac98da21e56168923287d72fb41848be287cf0f34572813b20422fcc1f383eb01751cfe39f805f16a90fe607280f51f8629420a6c2b50f2902ee5f6877d17c5007e31084bd017e053400f80bb07f11d0e3a18a26953b285c3be8a0e94f326dc58687411609297e040882f905e1a6a52dc2cb0e15295e4ad914d1249295658e914d17f90e2e184838a8e872c743a18c3094a322fc4598080949f030446c4a0b92b63cec49248e985d2386243fc13b08b20afc43f40f588b203d23a0c10304d61d023acc14905c638322d9c15120ae0ac43ac8a0b08e6186c324876b096e265466783cd11d204ec8a689630d1a293c2fb900d0b660b1c31985cf0e15293e74d895919ce2fc2474c8e91245282e30d81510dee03a415f9057149e114c528813b229a1d242e791eb1fea282c4ac4a5188a603a457789230282441c85b85cf23d62c2a527c1510dee186c58d914d1fea2fea516cc25107e307a474c4af15de2c2c32486bd0282024c1008b1116061a4c1b8830911d1288609d8f3b193e0b6250cc3df012643ea509cc81218a31ba508cbfb059230ba43fcd891f86258a3accffb02a2284c50886f720ae054486087c10eb22e7c43f475982a2) (q (ReplayFast.packedGroup 6 0x1024079808106c605dc79f80a30a36357a1b1c081081203cc074800105c60d8c051851b1ad60bd46b3436385c6052406686bd0c4212dc15f80e906b2000425787650ed640e421e8451086e173c7b3836f0822029c381870d1f561b642a18a5112fe23e44c6827706620ef432182f8821f2c0c0878b0a86b3033400085b304a211cc33f8b1f02761dac116899b01260afc845883f18e6323c2d4907284a3033400085b31452039443f8b1f13360d641168093117e14341284359933628a41fa8765158a323c63980610ea10bf622a83cf1201094635e8c728263130483640cd8262195c09884c30002033425783fb185e03a40a08617059a094458d8fb50d1a3db47d286cd02ce421c1b780a7086219141d98c8b215245f4640877d18dd094600080cd026230bc1fd84c30282185c25780e91f6a1a34366836f0d223e346ba8bfb05d20944645876522fa284a128c001019a0ac40988c2f07f6130c0a08617095e03a47da868d0d9a3e9416683711902094421384550c8a31bc1d783f3058a3c5a128c001019a30bc2c482508263000406682b10b6612bc64b8c3308a603a40a08fb50d22349c7c68723124e134c183899b14320f640988c84819b0afc17e865705fa00040668b1b02760b4c4b18d27064b1b445b382ff84ea0be2066c00101d2236c46e84af099a05241718621176e0bfc0868a4f11b2265c64580a70122055434886931f1a19f482580d1019a32041e683d700ae40e425e858918de173c2218415060e414c87f8f5c85ff00042048a2511d203cc5fd82d111790bf600085b3192e114c15f862105fa2c7c09d87490b9e40e411684bf13350bf62d98001192e0afc0748453095e05245dd82fd09a60bfc5278b4f13350bfe2d98001081228a447480f317fe05fc42342fd800216cc3918d2702aa02444cd423f85a20b4c5714235859a0b4c57741818276050457741319cae323a05dca211775015605388d8800300040c0847900aa02ec26388c9026204ec16980e9057e453438589630b9e1a342fd90411eda3eac84380fb0d7a45dc25b83ef00320b7c2f48235047e1df44a8920b17b508fe5e0895320ca2f9211ac4b70d7a188431980810a72440442d850d10bd04c6464813104070bf48bb41318d7a0afc0748081023e2b2c8a18add0a1a2b6a08fc91d1236043e04c850c8177015400081810cae02ec169813b057e1c2c4b185cf1a4e17ec368830f05f102ee32b80bb021e17ec2e985cf077e154c23c8a5d0bde3e9c55f8111246a130c25783fb15da2074580811f01d2050430b88330a72066422a82070822096412d8703040607ec366836f0ae5043e05d865715da35d457040bb957e02ec2f78fa70bf6173c08782070cae047e2578b0101d20afc13a84550481043e08885ef05ba096205dcabf0cae11e4257840915c203a415f80bb0b9e08d4117844d0882111408f8455160205ec098810f082646943ee411f857e03a4257811e846b2b842ab8b0108aa047e208870d02171b643ca40bb8c42182c81c811f0aae2c2404c850d160101560c080010b66015415f80bb021623241b185fb077e173c29e823f0282296c586877d1609042e05d85ef057e042c09d8fa70bf6173c9038234821702ec2f78055057e2bc458e814101d2114c21f90248177015408588c906c6172c17f914d027602ea085c0550216295a17fc2f115e21efc572423f967a305c610835912d1061e5e58c210fb225a202ac4af00aa232435e9177010222fc28381870276056c3468f6d1e7608fc17ec5c3077d0a5614a829904b108fe1f38a56830f2c1430e8b0c80ab061c2f785fb1f4e173c02a813b046a114c15f852b0bf508d663880e9057e1a8202ac0551639061e15f8a5500aa04ec229862108f245343a4887310e2173c41989cd0b0207342ce89c480ab18844138829106603a415f8581030e12f402a903906ea0f342e783a705fa433a0c3cb0d097e24920c0c0010b6606041c88179046a061c32b8409138603cc07482751c01061e11a818702760e443a189f908a60ad4295860b0a1e155c54e423590fe061e1c8818707820e440bc89ba830f0e4417f89b6830300042d984090c42061c1c8817901e60ea42f78fa7080a0b4c20b85cf2072182c7bc8553064a421411a8181047d105e16988e4880b0e4420480f302f225241e0c65713650ea64b882d30a3e195c2ac41878c42061c2f78fa7075204ec43f8a9d141e0afc81c84550a550ea60c385ef1f4e10244db8ac30752039414088c901e605e470041878782061c2678970878321fc8a689ea875326dc5618b0d1d7a2c120c3cb1d15ca23241b18a7880ab114c25784d3204e40b439185cf060e349c0c340018b66015400042178126143202ac04300aa333c0a6810b0cae042c23c84af057e085c18780e909ae0be43688d270a9605541d4809318390ea64428a5d097a245c4e688830b9e1674208912508aa304a0a6c10d08f217bc17485fb1f4e1c9a085c4af029a114c07484bf0216441c8ab85cf0d22349c3058f8d0e46155c49384d30e3a0c1c1ec8c651cae31a2085c88f111a042c610414d97fa0534618430f84c209d459b421785a20b345e340558086085c667810d08f2133418785ef05d217ec7d3825904ba15fc20280550182162a187c65712ae35d44b24043829218841718a4f1a66006441984e70b02) (ReplayFast.packedGroup 6 0xe460a482e311d22fec168817f1ccd0d660a0845f09561b244008d27191e1c8c3838b7d07b631ca187cffb061d0d5e818824f858a093a0e3c1c70b8211a2187c30f0dee1ca401390570562009c82b818106ae0d644f48d1f13690d6601384ab08be430424443579792347c577430f9ff6009c37b8b1b17f63cec34e8fe51fc20b3c51290570c0230ba177c303060a0f2a0fdc5e10d8104f61778b2c807f176441d84bb105a18844328632804f0004013803f06b60e4410181fb027a0afc3cb813b119200ac191883f1e822fba09ec1fb15be2af41688797119200ac25b8a3d15fe04f435941fb8f2e232401582bf03f6054458c41fb8fb220fc5fc864917dd043e2ec85fa807f009c087846b0976176441d85a1105a4104180803f03f617bc2fd8357053a41dc41b41fb907603840fd830f24c2195c4aa887104510c3e0fd92610452195c41342298b420c0470341fb907616842ec9261061e067c0fd91af057e0d641788b7b1e1a3a941148ef086b317642d083011076038425d882d0c4218cc1ac879910c90bae1788e6683f71684180881b1c0d043e013800103f6195c15f83e7021e0bac2f78fa7080a07ec04184ab18da116c1ed84d30cbe109a087c40503f60f9c0878657057e288c40883b98dbe0ee2087c083095640c47dc9241057e0b1c00c924b021d101620281fb87ce17bc4568b1511a23fec64982d3082a287c08885fb10662d8c30f858111a630a421380e10e66105c12c825b096207ec015859d2459109e0bd8d4e882f09d416984d6882b04ec15f837e87cf0f9c32b83e7080a054415f91e50276347c5fc44058106121440b881920aa490437a885487cf2c5456a8bf4878304ec1dec2cf1a3d0ee613b83b886ff0dfc13b8746875f0f84907435788d6176c3074339879e3ce20a6c0ed02d1009e0008027029a333c0d342df92d223ec4ad898902063cdc25889b90d7d09ae41d8ccf102a0ef20a6c79722ee0f3466784b710820b7c4648a3d005612c4049814d05d20afc499807306ae09ac16680a319c109ae4f98c11106222620a6c797119200ac04984b122ee0fbc25b8a3d04d60afc0a682cd0c2e233c34686c506721e444f24339828204dc5ee80e307f1053626189f3178a30440a68c2284d72fe45118c2d18da09ac0818339119d0b7e420879722ee0f3466784b708e213340a4862105c634cc040809107ce17bc08b91111172232451e82df01460ebc49980730ba60f04429864319d50f9e3cb808101220b8c3108149108245dc1e68ccf096e13344648a3d07de028c1d783c105a227944718bdc878332bc25185c1011246143cd43af944631b4408889886af288c61683c116c90d566e386431b7905362f3847c827b19f415f83ae811f05d46a6404381c601847eb846300c223144608c7904ee0cc409486c70d021a0c343848b027e04f47d58d271eca3ce40aa835506ae02ac04785090cb9009e00080270086195c45683e7080a1b2c703814c8827024c13a87c2829b10141f3814d00b110160bf81a7143e03cc38d43e7857e22b41f38405107603841284405910a381a1f3c2bf18520e948018ac886b3020404888cd05f1010e013800100860d621e8d039224a175c42e435987260d640bf8b310cae2fd21acc359072703c41de883a86b305fc32b8a1f04d60b441ac432d82920b8c699832c86b30b8c733402780020e4c01385d90b420c0493081a707a217ec1ac43d1857e20ec07082510b420c04446906684a30984164923309ae1b3c24088ba804f1e5c4208027192630b4258809307be233c3468d2704a23fc43918a230e3a134c6368429084e155c1df8f3717f10f060a08700872700040a483930c420f0415786db10910f061e0883b099a100431081490976128c1b785a1060e03841e883e701263cb47e4815487cf176407886211f1e40e4461823487a303c47c787a704690f060788f8f11be08d21ded20104690ece2b688f6875f1b5491943a981d603b405e41198bda3f7c2b6811887271e5c7c7802719260e4c5fc8b31075205fa1c9c3df1f1e0e4c51183a9949e236464483a7814e413a1c9c4b1116e2df21b1d10f05590d662ec84bb08d621c44e6425184ee267c66683db07a2015c6368d87191108d641d85d90976100426681490c4218cc2b2886482cf0b24300410fa48241542c688670f8a1bd450440cd899a05243108392804f020c64940018002043c1ac8181019a12bc1fd81670d7a0a8c1f7802706c60ad430b823504021a34098877d18cd08d60b38363056a009c066835904a20a8c1f783cd0002043c11a818108e61dac5858c7719ce1a344b14363804e03341ac825105460fbc1e686bd08e61dac087800115de305460f8c25015a0cc47c84027819a0d6412882a307de1af40b38001021e0604239876b12fe1e743d08967131a261c4918617004d059e000810f06b20604066825108e61dac2d98c33163e266c11682b5059620fc1008c8f0d1a0fbc7b684d902ce124c8e14359819a333c128c251021e033400083590d7a0d8c47c89f7141a2854049814121150d8e074810f000212bc13b8363059a135a1b1c967093230521acc409021e033416284c4804f0ad425783fb0262009c34686c8821f0334000835901d20afc1b184730cfe1dac25b86210d7a2654040810f05a61c2c2e785c10c650d8e07480cd0002))) (q (q (ReplayFast.packedGroup 6 0xba47fd8117117e010c50a8c1f190a261c63182cd00c209dc0718696808702ec0ad88bf08ce12cc26c83cd147a009c00084b1051e02fc514804318e502fe04984b1017622fc1e6815b0966119c20084c7004e130c05f89f71436050430b82cd119e0dc48eb868d0d9a32b466990d7083102fe04980bb02b6009c05f8139028205cc1288c24817f024c25888bf017612cc233802704021a4c37980bf1e9e0c1c20e80e104ee1c04363806116a502fe01380bf07f2319a147c4b1004e259c4cd898d11f225fc0a086172032118c3468489085a04c2145c0e305f5094660a80a7067216c4934415b818216a41f7844a82b33fec0ac82dd02b6094445f80bb08ce12cc26c83ef079a009c4e782d301460204309851b204236440c98b5e84a304ec16e80bb08ce12cc26c83ef00323fec01389870f3e266c4c684b105a622fc310839b01460204871851b23ba44f4656868d1b9a18fc098415b8176119c0138b0b1246024c05180810c262b0413a81931b19056605d8467096613641f78a3d1ff635340bb8027030222fc05e813702b2273c0ad8c6318ee0944187415b804e20fc1008c670d2619f43598b5e82b302ec23384b309b20fbc51e8ffb004e261c4cd898d0962185c0ad868d02b2094607081698eaa1d8209bcb0b103e208c4918b1f16062c4425882010986185c1b8868d0d26103c3668fab0de616442c783fd07fe0ce4185924282471b4436b8d270d2a3f640aa40df81d6037a05ec0bd12cd02fe0718a1a817b28b457740bb804e02ec1288c2f056a0a2c64b82cd0c2e02f45fd813720061b4491940bd8176009c1288c2f0516325c30b82cd0002324409184bb02820ad423680bf0f1e3f542ea82d902d202f40bd8f9e817b237446d913d022230bc05e9003064902f61748291051e07141038ca1017a0db40d48204817f0944013828b192e00046488123017630bc46e88db0676038407680eb056232040358c6f05e22c6c1878c8b0b5242a405f8824861f419405683d706621a6c34f8d270dfa3ed423f83b685e30ba417842b18176009c1288c2f0516325c16684b10562135a16cc0bb004e0944617828b192e0b340a082b50676320404984b10f860ac613a8b668517009c1288001192202ec46e88db049d04de05d802704a230bc5fd8a11026d094605d8027000212ac1288c2b0f2e020c15a814107be0804463868d1a4e3db439184d308523e5c37b8b1684a302ec013825105161bdc18d42518516048c2368027056a050425d8657061e094420e8307067a0b62128c657056a0ac401380e1067a09445ff433d8dee0a2a187c6570516009c37b899a85630a2c05d802712720c6c013828b1272195c4cd887922be050405d8123056212ec236830f058e0bc420e830705b30b6463985370e0e08b464787b104010bc608680ed01d60bc2187c141061e009c14589390cae266c05d82b109560cf46398537045a104c5b5433d804e195c4cd82d989561c743918d2705b20202187c027051624e443c812322be043405d80ed01d60ba4178c36d035240fa035c58907e601ac797428b804e02ec0bd84ab02460ac41ac828b1112222c5778bc90cae346461980e112750a2e091817b08da0bc4387844d05160bc405d83590e1e009c0bd81230f82132c25d861b029e17c4108837f0c8e438c2fa818108da12ac7da868d0d223db435b833d10422b8c1878942867b112423d833d10da256405380ad164e44245f8437f965a0dfc73042f18176009c1ac87c102460ac425d817b08da12ac178865717fe2c7c1048d191cc203849294359804e02ec1ac8ffb004e02ec1588657004e02ec0c0817b02462c7c4cd91d5059612ac0138fb502ca1a342148f6d245242dc19e8c8f242232121bfc20910d90d66444888b06ae0c6e32b8c32861f173c395415b9eda04c42168f968177048c013830f08da02ec18d9031097618840408359012205ec0ad839105ba0dfa0adc31b06b205ec1878027017640c40408091024611b430982bf0956195c58f813b02b6349c391862518e63dfc5b580a3032635ca1c8cb1b05a6325a1bfccc121de35f21acc027017640c419d865713350cee0138996829713242fc833a803f16a4190814b003d0c6e09180bb004e0c6c32b8997061e12ec46d88dd1666029c0a48a4f07520d6464580df19020f4c3c28f91063e27621acca4f00322ccc0a4846d0752037c0b48784851b0a343c940bb804e02ec1ac823f0cae2fec58d82bf0276347a1acc0bb02460c3c2368027099a195c5fd899704c212ec31082d1010243bc04882e31b5d02ee013831b20ae325c58f8bff133612ac05d431b82460c3c2008027099a05241ac8c97133612ec31084a306de0dfa035c3770a6e0c6c1f980eb00d50dfe255802711b2293c5dd80a7191e02441ec89d101a2109433a4359861e0b9e0a4862705ce34cc0788b2c86730dc419c430f8002009c64890570fa9048e013830f22660d6432b83590246009c58d82bf02760b4c1bf435982460c3c0138c97163e0afc07183b882470c3c0139133061e009c15f83910cae048c6198e5317fe23a42508c3301020b141ac8fa11909048e1878027000209cc25d80810722195c22f80e304ee0afc3ac843d01f6044c09190d90d06173c35a824503262daa1c8c027061e325c13b82bf072230bc85f82cd17f60ba40bf82c51ce1) (ReplayFast.packedGroup 6 0xa8a047c3d702b901762c183a28087010c0008027057e01740b3827308e61e5c25b876b09b200ac1f787d9107e2fbc7fd865519110176047847300ba0afc0218ccf0f2e265407483f707ea047c040408f8002010c013827308ae12bc07485d1057e09e4120820721f2064407990991c3e389c317808103c2201202ec0010caa023c15f800100ba02ec05e84570ba242648838093199e2ba205ec4730086000401584b101261af4667899515fe2bac1f788cf161e1a443429049157902ee02e82bf000202ec84c8091010102ee0218ccf20ae2c62047d08900bb0004021802704e603a4826870d0a862942021c0010caa1af4021805d02c2023c05e80bb0c36048c0b084b3098e053c00080d508461dfc12740d58f06093a05dc04302c202f465b8467096613641e6800104f20afc8e28169058e02ec211818701aa2f920c3c0010176108c09181610966131c30d814f057e20fc42f824e8177048c0b084b3098e186c0a791c5057e02ec3ec887b049d05a630d85bb0c99023e000804300ba09e4091808f196e477c258818712d20b2c0b480e109ad05a623384b302d1061e0008cb723be017415f883f000209e409184670966471426c8c27079a0352047c00100ba0afc0918467238a1dac0c391df08462fcc41f895a80bb023c091805d124a1de43bb824e811f1af48e28001057e048c0218cb7011e0a4405e8af11626477c582814104021a443429049158502f630d80bc852332dc021808f0032048c23384b30802131c26c83cd0522186c1278017003613e43a74291800209e415f812308ce12cc85680d523bd048e0008cb70caa119c25984d9079a1884021805d000228f48e28403010222fc30980a30b9e048c81891df0a0e12c41488925131e04ec13c91e90d221a4c35b86f31e9e0c1c20e893701c24652148c3cd052204ec0ae91e918d21a4c33e8fff16c10a460008b050b862b0c2a281931b29048e040805d02460a4409d9057131220bc505429180ba415c4924123917e02048e28123027605741de905717e5048e8e290570002017413c80810122173c45f862108ce12cc20084c723be2b945828b1301aa0b1c0918a5123d2038409c91a10946001c04483628247118425886910d261c4433e86f3211a4374882405d811e010e00082790e32048c49c8467096613641e691c50ed628f40008291056a0b6417882bf09620bec232830b0282010c3d287a91302263c1b880e320321224363868d0d221a4c3d9842d086203f4080805d1f561adc38886f30262418c30a86190abe438c3c085cf048a181c285853f069e138c03b8f4e8617000432a896885f7010c47d42b58e32048c49c846709661dac51e829105b20ad216fd1b5024d0ad616f8093057e0ad216fc0010086477a16cd1c508ce1dac2598401098e05243108b3309460204309808501120dec2b387928247000413c87190dee048c233876b05b20004864865511f6038c16f42f18086262216cc12308ce12cc3b58a3d00020a4432a82bf23be024c15ac2c51b590ac670584a88523119c25990d7013e1a8c1b2412388ce12cc26c91c50e321dac20084c70292188425180a30102184c0448122851f3d44000428d8c564742145c4e510c109462f788b08183030443e423f804a0f8a0e5c3870629060625784d482cf4734000414d88da05320adc6590001009e2fe802682b341542cd859f248200646a5413d805e152209bd1ed039504ae0dd812a81eb142c2bd40d984f2399205fc07d23b102f6339864908ce1dac25984c7080240c45c5918b0b3e0d04001800d234203642b540bb95ae2f0c41f8bc080871954000c001004e02ec05e827308e63ff445f80bd0002009c05d8043017e00ac5fb8273099e188c3ec8796817f422413940bd82b202ec8e28019117e1af4233876b017e3534021802702b602f40ba8e7d027a03d40a08027026e080434686911fe21b147f083a502ce28a209bcc85217e285207ac02713ee30cc60a8c2508c6130c07a40bd804e02ec0218d4d017e119c3b586bd238a22fc0ac815b030202f411f813709ba273a11fc0bb08ce1dac35e8043017e1c3c2f08027238a2e3c45f80bd0f8235340ac815b079a12cc104826103f6035458541fb82123f9c79d415b97922fac5f0815b028212c40ba89e91e620a2a0acc0bb08ce1dac05f8d4d004e261c4b384b101761af4013897f008625640ac81750cde23e20acc0270086256449181091e76137434e899b03f61c3a05fc0bb171e0f346a684b308ce010c0139057017e05640ba876b238a22fc4e78081047e056c128826101a909460138b0b02ba31da0adcbeb15c620fc5f841598c4202ec6a68b8f0966119c2008043098e009c0bb8f310292128c3b591c5011202048778613024717043c940d5812612c409182f8817f009c05d8467008602fc33f895912461dac09d8f3b14be261a05fc0270176415c3108d4d0966119c02184c71e6225644cd81770ed60b44171808121de146c6d7404d80c20f5c06a40438002009c02180bb1ff632541398473009a058409d82d30ed61e5c01582a301260f341f78c87015a3dba026c001004e010c05d827311aa235c0268b168087010c65b80ba808702ec0ac82e90966119c20084c702b6010c0a48b33016e476431080810c26128c044837b0b020a32021c0bb096628f40138159011e)) (q (ReplayFast.packedGroup 6 0xc0c1ab836d0ab60ad665d8ad080a70204898812b03e6014c15a836c80a707c40f982ef0a66062c1bc80a30aaa014a15ad131025607c418d85c305f6032417883b10b8607c415a80010146485c48642b583e2028c2c3896e837f116c186405da2d60172065c0cb1b8203146f840cb819603246ad41bd86f636720d8c4951fa104ae6878635070e063409581b1108a186c0ac8639056a12ec0df41b1825618d42e7805b0bb20b640008b47168a114c1928fa3220e2ce2095c387036204ac0f48762836316e40dc412b825606f41708001061e17141d1855703620d943a5896d07c23112170c30f074606c455182e1150506f609581bd061f170c0dc41bd857e00042e283a3072e0c3c88681bd1ff20e940d98eb9070a363a1d2cd3f070a337a1d1cfa1073712743964173821a05ca1cbcc49188a194c623439192ea25dc3298972870f04ac1c1cd0f085504ae095807f01463e847d1856e825704ac1c0d0970c6904ae09585bb0b4616a40518e97003201767a48fa1097a13a4748849d00b90c9616c81bf80022d145a38b41097e24aa095ce970146020409585c3037e0f0c2a785531e9104ae05185c507e60e641818523025506fe0518845037d08e60bd8602837f02042e1836301460afc02d8fa1097a000424e83a3007601ec04e90a9064a08e40df836d076203244b7437f83e607bc327430b8632184423a8072836306e40d885c3221a0c2c1b24379805e46321b2c9851e010d2e76b8f0503aa3a8a0dec34b1a7506c60d8864b1d9506c60d881b3037a3a8a0d8cd17036234b20dfced51d7606cc6a041b9837e06e478181b11d6d0d2e75a81b31d9d0bc675d81d51dd1031e69d8cdf018e33b2095c37905e20d2c095834f1a7d0d2e4be83651a2d0c0e1818f1c86170c2c78e830b06950dee6c781b51b850de618a8f2486db345c69f836583aa34920dcc1b9037d0d8e17d8f2086b30da4437827b14010d5e76f8eb103aa3c620dcc1b9036a3a8a02dc05b10ed0c3e1858f21061e37121a5c3831b8906ee0dd8406868337d46ad81e11bc50cf60f08dbc8677113c0f787cd035d0bc61788ed2862b3adc0ea8ee483770c540da81bb1a2d04ae7948f251d7234fc769850b02550c966fa831b9bc607546f543159d6e34f40d98ed0837f3b4474681bf1d950c3e1c18f1c86173c6c1c283811b7d0c0e75981d51dc10bee77181d51d690bc674681d51d910b8632b8a9e84bf01dc062825e85b3448452142c98ffe195c3f242c1935e018454c42bfa25a0afc32c8657156d0afe559865515690ad65258a430cb2292214bc9150caa241a08ac11504b5030e8af88e11142195446e4053897a4352028c0c300a2014a148cd4b1fbe184421c853a80a30144061428f86060f2a138c51d2235026e03b80c706960e0c284809a84bf14141c38b90849f11646c4424d849a45ec53f82d114c5093653a8a8d05ae2992120c4b72325084647789fb041b018c4de420995460c2454c41fb922a025455141a3805a3a1a0c3cabb04e22b620b3cdad1d46074c76b415b9cee097c71b41459b5a3a8c0f08f04807b00cc0cd803d025904be2e785fb129d048e14c825481b7036c872411f8002024404c896c82273aec6e381d31dd103ee1158237049902fe20080be81b345441cb40d5852e0a6c12c408f82821dba02fc05f125601944b5405f80c2017c59f40439fc241ba013c5f3041a1cba00fc4ed0f01000645f815b011e3fec00f80270086000432a8081023e1f82047c043003e046c013816102f2000404782c501b1023e82b802702c2010c8d7811280b317e4170402782b6007c08d804300021954013861b011e0b142688058811f1d5c2268759030d009e04080010caa0afc00f811b0086009c58e88df11c203ec1628c31028203548088bfd04e60ba408b88e90c6e023c2cc8e310a7103ee00f80e30236010c000875901f619443418d2702aa047e04889988227000400f8465008619544578b1c81ab0b2400f8103000211944a2408f8226051470640598086007c08d8179023e000200fc15b0002195400f8ffb011d007e00f8059011e0004021827912ae179416781fb20ae432a047c043003e266202cc0430246248400fc01f00b2023c7fd8043057e316c00082790276010c1478cf10da2029c0568d27191a080485491de811f016400f8043057e048c5768b1d0086048c0a0800120222c5440e881b06ad016600f80430002023c5c98ad510d621a40b3824f00b1023e0008043024605ec00f827915da2b8458e82090e1e17c41088e5c803f048c021817b01aa00040d181110c42090482b801f11be23848ef82bf02ce20fc6498c8d080211b41cd8f6b0b52052c2808539039a0de200fc1110086059c64984bb025e238446f801f00d62ee4646808f18e109060218123030d068e0918043030e415c15f804307822ff20c3d0571639048e000865502b6035404086f70086266402180910246324c0008279058211b45b481930976184c7518d8d058a435c03d88d882d314a40d186ab0b25057605184b921dd053e8d589d720c5048e00082bf21310356000865500020354091814f0cb2010c01387c90f9627d40ae835702ce09ca0aec0430002108c4f3414f8086000432c8a268247056c0219057144d047e15f80d881ab000432c804313661bdc51340bd895e12c401540bb87de) (ReplayFast.packedGroup 6 0x2aac84180ad24ca1bfa106c001009a01d435e865523be2ac454c8209199e0f7422b8a61012a174484080bb155506de35e8a8082d30504098409d80c246e2026c04d0589022e8b8874d060e038404e91e6809b01340458a0100ea311c54582af096e05a451e8c3c82d3024c07181550d2619f43488fe108c60184591849f20de497407f80a717aa2ccc185408b809a01d426382af011627f44d080930d7a12dc31089fb03ee028c84c81b70802119c7b58613238a1c641588781029218bc150820d02d1022e02682af00ea07dc04580950146188425b84c70d7a08ec84c81b70802119c7b58613238a1c641588781029218bc150805f02d108ee35e8a8104fe018411d8a85238a06dc3448f6884772a0403081f7012a01d40518621096e119426383ad072a08b451781b7029210042338f6b0c260ac415087810c5e05a2045ca83061e047c92e80610d7a30d2026c04d0002022c4d68aa907de2e3c11d807500022a8435e873b152d022e026800100ea195425b91df135e2aac8d891c515321cec558404d800201d404583d7010209e44d68aa10a36018413b873b009a226455782df0cf509e61eb8343000209e432a91df135e0b0414280950e7619ec44c82df15610a1600091df135e025402640d38cfa2ccc05380d28117000435e808a84e738144894075a11201d211dc273155d07867ed8f4481f342b417d40b98b5a190c6734075919201d204ecd370251022e1788a9680eb12d43b5858907ea3cfc21c823b00ea395c8538f61007602e404e40759e7e0fd411d876b08ce10ec25a8ac5055e01d40db80f903c2022c50086ed13d9022e2c480e505021c342a18f5502aa05040458c01180a0eac183895d066201841eb87d6850316240c08477060e0c420f0c1b70b123eec31081f701e640d42e781e111de1fa450041e181ca11dc386866b0a860554048831312ea25dc18685e3025243e4683835103c238aa07cca811342241c5458a8507ae1fc41438a4280eb2b140008075152e244c4d68aa907ae03e41408a4a81f300044d6876b08ce2abc1fa80f301ce388a03ac0011e7e0fd411d876b087603e432a8075135d03e607c80011e7e0fd411d876b08ce0a14170890505de1e5c49c91eb01e6494448180e70e710b8679f83f504761dac21d8075050a2b14170865500021dac23383f515560f5c07991ef1c450b8600082f081f3000479f83f504761dac233843d087610d407c8589158a45d47dd837706760b8432a89ae85c3000417080f30002195454c91ef15560b041eb8cfe8677106c1cd8f9300de003c1964335812a08b2195c89500021faa192caf9000228da18dc95d0002241218ac919000223f2189c96b00022422187c27f188d0c3618688ee808301046c2430d84fe25d2185c27f15f50bee17d911d17ad0c0e4ba85d10f2d0bee1958ae715b10a8615088a485e3195454c42ef80020b8632a8914845b12b45c041c1838233720e9cd09062639aa0e0c8871a4506de1398a8682d3336467481d519b5031e542890707a62a0a02ec02d1a21014e02281b6809f24b45928930806b00d40f8803503e6062c02e82ef009e0cec029827103ce07bc0b482e10b82162404081bd014602546e0812b02260f4c1ef83dd0c86031c5928c8c82d3014c02e803503e60bbc17d822c818f31bc63886551875017602e80c700a5017601a81f303ce07bc17d818b00a6170402e808105c20dfc88f90e700ba05a46d281d30256044c0e083510c86378c4c083b1164a263a170c2d90b4e0bbc0dc4291830622d2116c5810316060c1168fdf0615074e0e98cde851f30fc3298c3c844f345c67c82271a51026e04d8efe845b352c30541bb83761fd20ffcd4b0c19074e69281d31a2d00d601a85b500a506ee000889e806b014c01a81bb031a06e43b1830503fe0a3a0dec397045a195432b8c808377014c87380530b12014c2c282fb006a15a40c685c1078606ec148860a8377020402d81bb05e20b840de42fb8b7e014a178c07f1fe501c62ab807085c30afc2c4800101320e5a01ac03521ce014a16cc391056b000415f41b990962e220c1c5190a2105a675b8dc303a63b92095ceb11dbe074c6de40cb82a635ea063c5890145011e1ef8b40806b032c0fa80530b7e170404080c70b1207f402d85fd0256060c01a8f1f1b4a3b3c75a850b0a2e2dd40238d3a806b16240b4883516b221241ee83d316a22d7419a836b08ea00d43ad41698cae201a095cb4712562d045a583df1e2e190c79140cb80a616fc2e0812b1bce37dc6f18df11be614a428581b5019600040c18a490cae19641ec84e10e6a151a065cb47019624aa095c0530b8216fc063812b030605a476a8f271d763c8c07a83e107ba16245ac416983723b3c75a8ee31e3e01242b0850b0a2e19540b441b9876206e45ae90a9164a2d641ee8b5083730ec432b865907c213843a287370cc6137c88c8ed083071dec49a8657038e24da095cb471256032c7678eb51dc63c7c024850b0a2e194c791856102d1032e1ef83d91682161c5a140c780a616fc0dc40538256079c029405d8196031a029c383025607cc029805d02560e0479280a306fa02042e28f2903060fcc1818ee70ac207bc1bc8357056a34fa02ec0a30256062c29985c300b9014e09581f300a6171409580810146060c1be83f303de0de41c0831505e2)))) (q (q (q (ReplayFast.packedGroup 6 0x53e1b983e51e963e0c4a0412194d2299c0908a6a827f00b473c41258222460a085c589097a395c853803b00f642a2080c3db12d503f66288653189d03ee37b913681b31fdc00088a081a72f4c0008a6e817b28ec0008afc8163349c89c40a988a6449a047c0bd000227f45e7802b1806116431d906e803f0b1482b801e8117415c162407586121154198814e809b0a0c134826d149500a605186af0101007e0268001003e023c57e813b114e01d462480291f3612dc157897702ee024c41f80d918a2315c8d8908b187d007e35e808f00523e6c03a8177011603642ec801e811700a4026808f0d7a02c4157808b062a1e5c189813b0ee9022e014804d011e1af40588075055e034c04580e9012600040aa821701521a3485a8af281a73e6c101817681633e6c0bb800100ea0abc1958af5186a036409d802b12c6459434685cf1eda17ec8228bce815f327c822408f8052013466786bd034e333c0698ccf00ea02f48bb83cd096e0abc1f780b1015e03f407d831b011e0c4a07dc0af07f60004049821701f6055461b8c010c2a05a434640fd896e000403a82af0c42040407dc001015e14340aa89fb186e1a4434983711f1a1bcc1c640d381e601d40008065000225b44fe8c3500c2028c0fb811f00e63352068c6911f1a11da058c00113fe1e5c4998b45012609ec92e40a980022b640588bcc811700041928797005608ec5e8406581c220ec344404d805245dc02683ef00ca2454555808b135e333c0548a3a811700a48bb83ef00ca2aac35e8a99151a2454026806108c609dc39d8ab10bb2022a032c02922ee0fbc35e804d055e130c03280d1120e239c189890d199e0d6c19883150f2e0fec22a80d31206179c084810b08650346032802922ee0fbc35e8f9b009a03444d081c915022a141ad9083150e1be437d80d30a963f9453285ab218a179c16d810901f50346032802922ee0fbc1e6804d055e034407e8ccf06b604fc51a8aa505a6020404a81251ffe291a092c6790cfa152c36a8124827f020404a813f146e0b4c04ec0ad19ce19dc04e413f895a0c2422a822d2382018c37780b9145503f67cd817701fa0b12092c5ab218a08dc17c40fd81a245dc1f789a700ea09ac04089a91cc611541168063133903468bb83ef0d7a0f344d18a91199e28c416980ad19ce19dc040809d812a0342032c0290d7a3e6c25b804d00ea046c0bb809d120e0c4c03287970bb220ec135878101c20c6c28a82cd0bc217bc481850321562642032cdfd00ca23fa04ec0291f36046c0bb917707de1af4026809d15022a142318061058a09ac0408335150d02760148f9b023605dc02682c522ee0fbc03a82af04d605240518081012a03f42318061013a1a2c33b8fab024a1cec5524125845a0ce41f88a6c81fb046c079862107de1af425b8075098e0abc549827708b2039c65185c1054218cc6b78d630b9e075429840a987a602b41f580a881a70efc2fd853d0b9e1572054ca9921061bfc1d0909d149901360148075009a45dc1e6890b154626946678a330d7a0fbc5478a9b015a02e433b909d1489013608d802922ee3e6c03a8a8312162a8c0bb86bd07de2a6c162827700ea2a3c0308463055e033401580e70d1604a453480d30d0d00a601480a9000201344ba40b182761dba057c40900021a22014c0a90002013403a82af12ee1e2c3c3896d0d7a0c4c014879708ce47144b780fd199e0c540fb813b013247743db80a30c261a342bb8fab20c60ce431f8591016202bc0ca40fd80022e3c1e6807512da178c15788ef061a03f4080c11f03ed03f607184610962055492e91d70d221a4c2e787110de6437430340298bc6130c1578029199e1ee418a402980ea00044b686bd0626102423084b10f0e1e2c15788ef01ca0c3418186eb024a14c42a08545020203f439e850d027e047c04b86a5005104c61e781310dde3d3a055c30901ca06047ab815e81530134489804d052d015e23280e304fe0d1a026c075055e01340548057188e2a2c6678afb107e02ec6274057815201340008ab700ae2abc6678a3905a611cc4ca83cd0d7a471454b8aa9015a339c33b909d1495015e0008ccf14720b4c2398995079a01d45508a3908e61af405d8a9715520cc40568ce71f320bf4381810900ae43142968a708153013403a82af041a02a46248a8d199e2bf441f80bb18a102a6106804d08e60abc6678279036e0a1435e80a9107e04ec10086930cfa07dc2398995079a471461b87c7168502a6157899501260f3425b8075098e471457b91d70c5a02fc16282af238a2bdc0558093132a0f348eb862f0d7a2bcc25b8613015102ae049868d0dde05548da9242815307dc57b833106e220244068093080201d426382af1f560edc52980ab0152190c31f85910b1e065409c82a10f360b740c38792832b12c409887b707fa0ffc6548579032a138a142c04d041a09e42398995079a333c03a8af50d7a471461a8c4101721b948248b40836f11cc4ca83cd1ffa07240db91c5150a02e43729049148509e60268473132a0f347fe8ccf041a01d41578279050a024c143883f027608043488f8d209a02ec6254287a1320c92142c02b0f722bd213cca83150e07240db85d10b5602ec38180b9150908ee09d8322841b0134106865500022e3c6a6817514760fdc54c807523be0f345308095238a) (ReplayFast.packedGroup 6 0x7c16382a500020b343ef401d89fa13b47cd85de803312548684013801618d40c184b708e23d1a005c019060a13ec27f84eb122e0074009819d0b5e186c3b1918b058e036400580010052216444b8893101e04240df400b80161fec32c87e48027004c00ec01907de03fa009c0c30017002c2ba80d88017002c00c9241115200043ff400b8cae002c40780290fc9002e005845f0602195c3c685a1122e227444b903d00aa1f92005c00b0f7a00043d7400b821a002c009801d20d204b4038822e821b0434176817501b200a4164410d8aea05ea07fc5a9078503b630d87b481bf05fc0b840cd8bee0492058cc4500022a7a042cc0b000229f2028c05105ba03fa028c051080211b408891c90bf213c404291a3088e0962042c051066e13c427984ef09ea1544200846d0222472426384cd09ca12ec20e80b1010a0d740bd812c816317e42da918e810b214c2e2405188da0444278810d016213d427884e510a606ac02885f909e603b425d862101be0b7409b833f0a7616fc31c4051821a12ec066846d080204440a584f301da046427a84f109ca214c0d5801f0bf20b140bd862105ba0a6c14c820500f6014465e8cb90eda329a028c401107a0214028411981da0444162862101be0cb2058d1a301622ae2086c5f9022206ac12d40ff8222016207ec2c3056e0af453a40ed822212ec076406b80d60afa07dc0fb1aaa078c6f240fb83be07746ae40f181e2077c0ee8d8481e335cc0f18e4081db11b407640cb82a6440c06540ed81da471a072c11110560952068ccb702990336236819f170e0d2438b40bf89d2084a058c7330afe020c099408f9c66087471a4083801e18a2035c043006901563928fe10e46349c3908f6d0276039407f8e7b1d3a496a025cef90a9a16aa021c2c3010100a6058808f05ce023c0a48083005202c4236804b0086133400088a9114e317422e84bb0c4220f41b781f7012201546288321189240f43918d270de202fc0ea40558106000404780b1097607dc04886210292133441e836f0086012c62e845d0052229c23684ab07b2134c39087231f56349c378805503aa30fc070806b083a405c62440bf81c234e479640b1811e415c041804b0086000462e8c5701d2174425f902718920f841ec8589097a30fc0a78c50811f0344000804b099e03ea041c11920ae0004021897680ab015488a404b808600a4000808300963e3c45488a70c4200fc62b80e9097e312405890391c9e30fa041c0430002012c7c78976809700a402180d1000221d40ac8c0c8087034401484cd099e000431e8653009612ec2368083011e010c60588a30c4201ac05f81f70c2606f404883df019a0fb46c980eb8326016a066c4cf0c7a012c01480430002194c0688c0b011e228c03581bd010603f41d388d8808700a402584bb011e0c7c068846d021a13342d0883b060203ac02186210659010e00088750085023e000802901a218f4329804b010611b420084bb021a133425584cf011e302c147915f1146052431090e30e3a128c0fb87210e460dbc04882c31f56349c378803503aa03847ea841d0baa18bc1838f2d188e06041d9838f01fa14bc1da85c48107020c4ae878901e1023e066887502d1020e26782d88097020c047804b02d60654000802911b21c1c053904f1895065604184bf009505ae041804b01a2000425f8c068107023c02586530c7a0344000808302d6302c62386210b1212f481c814f0b9e03f4074868e82d7020c229808f009600a425584cf0002065405888d90e0e07dc0538203188102c60d388d8815302c40db408f82320004054804b005212ac00081f70122236452780a7011e274208cc4cf0329012e068831b023205ac000879708a603a438381f712de0264161804a82d718f426782d90c4200043c483d112d9046608c84cf0c7a1c540b587968233133c31e82d9010600044b6802901a20c6c310810d122e0464004801b06590466068831b0c4240e42eb85cf1f460abc00081f7097a245c0548149099a12ac08c80e9125610440c9870d0d7609141218263040e1cbc4a741b781d207520d3c1f922490606200859482d703a41074169897617642d0882d060220ca0acc47902b22132068c4cf05120b144e0803480870c7425d84010aae20ec2ec8043003a20b434c408f87aa487200ec01d0602123a021c5ed139100a601484cf02fe05ac0ca4029899e0004014804308be038c10682d9030241bc3418d2703aa07da021c029000205a2014c20d036e010c047839301c6133c0bf80f300521884071800106fa40e404181f70b9e03440ea408f899e00040bf894f0f1a1e2401f88808087117c2558043079a085c1ef822d0e1a069c0e4808e845b0004335854320de40645de421780020c6c729894e836f083400084ab0f7623bc50189df00ca39bc4f680f113fe12fc4fe81b703ee1c342a181d4841b133c0bf8b310329080e1ec809113a108060798cf683ab0b0c45941c986fa12f414080828087117c0008947133e010a0dbc5890c4200043de87bb007e019481a921f13fd010e39280431779065600081f7058a061e161803483032f5c3298bd482d328043298a0282bf0aec89b4075879e01d204ec3d3013901ae48b806a80a70324029414d803e131208cc441023101ae0a6806a82ab0af417f40f181e208d2026c0010099)) (q (ReplayFast.packedGroup 6 0xf7c08040d39c8638ec6ee8d05047e38f2032cf7d00c9005614c801480cb02040168065019b0a6416240b19db63c440ed8db4814f43dc38f404b80960a24162404b81a6048481880b1024203bc069804b0bde044406a8137052a11e42fd83bf0632144c0008009003e020408c862f1ef2292413a81930f26331c66480cd0145012e07780d30222048405380010012195c32c9031027217bc2fd83bf026e03542e785130a66020408585d30c6248c47bc8ab11532293402582750326053c6638cc901fd04e60008ab6826f488c12d40d98b7e0efa069c12101de029c09b801f01a60004004865714e63ee414980d8826f029c000801f01a619645384121826e03bc0b481210002196453e41378242000432b8a7e8243000400f8a7a81df007c077815b01de000432b8a7f0c36196407780a702a23fd45e440ef814e03bc090810b8cb20004085903124c229c2085c009003e042a090c0ef014e002400f80d32062042e01f82b481df03bc0b08001003e05e44d58aad01e609dc0738e0081df029c00080090cae1964085862114e629c482a899301de12942c681208217000405386570216129c2299031135e09dc1a2824f01ce173c341854b124e40c4000801f0c4240e415a82090bde0a72085c8cb14d9029e053808082130b14004803e8163007c15a40a7855e02c432c826102120b3c09b8139077a1b3c36b84831eda3f2c8fb80a702aa042c914871d02b2054460a8f5f184905660008e05152e3d7c554410b82aa042c0588109055e098409b8659001205ac0ac896682d7000413941558162195c000891501620b3c09c86cf1eda47dc05386d71f960abc1de84830cae48a438e815500022aaa0aac0011ebe2a62085c0b1059e04e43678f6d23ee029c36b8fcb0da63f8415783bd0906195c0aa810b24521c740b58a1d1ebe283a0aac2cf04c205840aa416b88be2df40648f4482ab007c0be8e670012071c0f485968217000432b89148163022c0588001003e2ad2058c63d059e0004004801f055e0b1415a803f155a05547b6847b23ee120c24580a70f2a244436880ad0de22a9c0858f5f01622a541ee809507150556000801f0d9e05545244169801205620b2c6a90815056e0008a7a82a73cf46048a88819b13bc1ba80cc829f000432b8aa2821b15fc0864013803e004a0a6c4c30bce040c7ed8b228297007c74885dd22e1050e00f85d90b423a443c0407d9eea17343f684b900f904e615e9232826f0b2c3a38f96825b467c431409f833e439c7be809e824b00b4720400b80160a4208cc00b03fd045600581b8821b002c08a40ff80160eca01fc00b007d03c6005883281df002c37a40ed801614e206cc00b1755033e0059190819b002c7ca40c380160662057c00b0a01027e0d891848127098c13e8bd4811f077c0f18d8c80df0994131827504f6277a032c065019e023a032cdff1c02086c6fc405786d221bc5a4405580aa290c1318a6480ab09d41308a3e808716fc0408589014636340eb8ea30c5e09bc1ce401d9d3207746d4401b81e2056a00bc01700363bcc1158f148037005c11b821d1df5005e7168e1b043e3892008c02d1d05002600b806f10ae015c45180110312063c3f1802910160424004889b08a603a400d88a71f720b1c0b282250cd1006e3f180e90052202c08482db00860592004c009002e1f8c0088029101601bc42b8057114606240c785d924c2007405788a68013005c3f180110052202c037885700ae228c267801b0012062c0c780ef00ca05e402a8dff049637ea037c01700ae228c00884cf0312006c004818f246a1eec22f87e301de019401484ab101605e435c8dff1bf20abc10d87ee80af005c0088653114e3fec0088057002e01bc405841f0f7609fc0c4818b031e215c0368e5d04960152037c01700de004202bc0170022015c037c0290fc5015e00b880b0022194c45380cd10ae108c82b8874803b2ae40708333055e086200bc0110cb2195c00087fd02a21fe2008c1bb0012006c00b80ef003e06240c7801100021b0c3d640178022000400f80170c3600740ba87d300de033402b87da80df06340c7813902860aac3ef405780220ef415e80808023005c44f801f0fc6015c008880b096e01bc43a8093019a215a049c2b902760b545bf84230d36228c69380ed12c6226a037c01f05ca47b202bc01f0312006c004818f01de1ae4008817680ab1eec3f180ff00ae228a00bc0c30376015440580118036002400e817501de1f8c00f81890012063c00881750f121eec0718017158a22440378061044e33cc1108cf4802f06240048017031e0cac04f80931ac235941108d6880ab030c3f180550376007c27e8189001213b40c7810d1146015c3dd84b708e6086406c84d90bbe45143b583f7065103660dd80c30fc6015408688a300ae1eec239801f031a0624004801710722e3c3b580d8821b06ec00f8189031e0864061805501fe48dc08487e30376173c2ec889b01d219a43c4845513aa2244562889481ff1f8c00d800901de1eec2b8883b1135030e06181bb000219543fc8471132a007c0c681890012005c06880d98b82027c215401d9a9a007c0c4801b0012063c07b801d0445015602a80c3914e00043fe4055801606340c781bb003e0b1c15284fd09f2006c004801709da015443a82d7035a215a02ac18d031e) (ReplayFast.packedGroup 6 0x7c5a384a70b8a155c59f871d0e46349c0db8a42810701dc00b80490116004c00f8081079a17042e182c502f600940c98b47168a02a402540259c8638fc72081250a4a156c0f481eb03ce0a6471c8ddd1c5e1e8c012873080ef042403b4079847a0f8490d4047808e2d1a03bc0170116020400f817b01d638d203ac02d0e3e33140ae406781461c7a020cf7d21ce01d401680408027004c4bb401781023dcc2748f7d21ce1aa48fc8033033e3de400f800703ce462400b806702f600f2033c17d1cd639a4724897d1a110126040804900ce01dc0c9827500f101f638f8d731c82390c71e81eb03ce377405a8e2e80f3007c0bd8e3480cb007c162817b0146188465c858900fa0194720407780ce012413a80810002007c37b82c505c605bc0fc80770146162414681930012007c71a817f01e20afa03bc081058a007c171816f03d6019c024827503263a3c021879280eb12f404f406781023df48738f79009209d400f800703d207ac0f3815702de00cc00f817b03a50126000801f149201240fa81f90002195c3b18a4c80a301bc81480568093000400f82c50776012a022c71f01fe10aa012c0490239001e3c980b1000e00cc0e0400780a201d43c98025069e01dc00381db03963b1c370866d23f238540f88de9018a011412f80e300cd001e6cd8d9f0d5247e47b9819b1b76359c274800704560c5c0f88dab0dba07cc6ac82150d5a36e4144807880ef01444be80758f2601d40ed819f1db101d63c9819f1b6101463c98edd0066070402886a91e2901460cf8f0f0b9e47e47b9819b1c4a005c2748007062e085405f86dd0512091c35386ad034a3b340f881f31bde01e4789403f80fe07a43268b710add008e011861b001211c42f586111e66414449e85630231008e00f82408027004c01180010cae2442011c03f0f2e008c00989730c7a0b64090817b120e0c54074805112ba188403a894f14b20b6c4b68cbf053d01d691882a70106243a028c01302420c544838973007e1e5c22980230c7a0b6430b85ff025e441a01fc02300261e2431e82d9007e043c4ae894f0242241c19783148047004c3c4863d05b208a4477863d00260b643cb80e70046182c495855704f601cc02f82008047004c2e7812111de1e5c01182af12323a044834023802602040c3890680270654068896d0f0e1e2402885fd003e133c0c491770d7a004c424865b079a0fbc4b585cf0f2e03bc3b3876912de11542d5908107f619c438187091f563d9419c906323ce011403b86410046198405981051655014600f84b70316034435e80ab11de1e244ba896d1642241c18a82a3017604ec1e6896f00ea052c31b80c300a2253c822869b1a4e247c040407592da0dc44b58331027612c423085e30f0e130c0c4879701de0fec03a863f0cce1b8c3668131020a041c37386ef0132023404b866506a615f41c440ab8056020448380ab05860344483811f01a2028c08d801f01c635a407985c1171d02ae0688907023e028c4b684b10d7a0c4c08d84b7003e18e430a862106360aec0a08cab01561e5c5c791c508ce184c4b7830d0b8622ac098834f24b906263c580010ee5050e01482be8257050c0eb8188822704ac6d181d11b210076089801d03ae07446cc4143828636b20d5cd9903be371a0d3cebf1b96077478c419d9cca39440eb8d78833339b40c7ce6503c635e20c6ce3d1d06077c739414586c605140ec81df1d29051677681d11d8100e676d8f0303ae07446da80391d51023e047814483133a3c6cf81dd1dad06166ea8f2903ba3b120adcd571aaa07446ad414d896e10dc4ca408f811e36dc0ee8eaa8287367c0e88d8c81f703ec1a040bf83363dcc00380be81a7034c72041299f42028a093c4ef09ee030a081c2f7006903868a0893e813b063c2e480ae80c31ca4126402b8d7a19540ca800101a2007c01584b3171e35341f7809d02861fe455486370296030c08180510bf226b40bb82b110de018408b8f630a6a06740ca8061171e0f340ad812901c2451418381270299056e7f0814d8da6062404041038662000455084c314e20b442f38103199e0d8451c41038002056c53889ad0562118c0308103193607820a1c0d1028600aa04ec143152d00ae32a8001003e00ac54b87e708e20632015c655032a0004068801f013a2a8401591771f360fec22a83ef15360cc40c289a502ee03cc03080e7029a29a40398cf905d20bcc67d4185803e034425b80010caa2a8419580130bae174c06184ef01e1027632a81950002066455781a7135a06146678a3901762aa404e8080834f1cec0ca419d85e6190c6a04199801211c400f818c832b000400f818b08e21dc40c6c4b70026174c2eb8a5d0185062e32a80011225062615e82f8818703b40618638830b000416982cd147219fc0424183986e0004548405f80be08420c0c34b03023a3c0ef8edc830307440ec8eaa82f331241ee8c3e82eb241c5418a811486018c382417187de16a40f5816882d736bc6978f0b04623c220b4c3c9078e10e485741618052290a03cc56100f206120adc00104c229c20acca8b005231620aac1490589054603e80a2829f2f4c0148a64827305ec722412192e600a4483405786b2015a085cda503d23722080ce731b02077471e40ff803e05ea077c79712d60c244b6404b9456012c52140d5989a))) (q (q (ReplayFast.packedGroup 6 0x441748117227e16042c28059015e009c07e400780060204003842b001207a40f58028802316fc0018081054605ec01a80cb0202079c3ee82bd002100a62cc8172804b028c0688035057e0ad47d1815e803f00ec001807f01420e7c7d1812c802f03241a683b10366013a00ac39900760282009c0d1014500465a3892b07b20f840238b4324262cfa005c1a70016078c0ef8d9080170cf4758400982f6006a003c17f003500160048003010200446878007002e001400180810022001c2e0858122ee03c4005803500e60af41618174800b004400a801f038e001405185c10006020400981eb03d218840408029029203040b780890299004e8738020800b007c2c285c10b7e005400980010022000c04080a300c200940cf827103420d9c002816b233e07d401c802d056636b4780809b1bd900b60428a410a8a29da012c02103d23bf46d781dd1d4900860958166803f000c31a8011002a1aa40018081002f028c04740158022000c00380808027004400180810026001e0038589097a3e8c0168634800f162425e80070041004e00980110006020400a8017096e1af4039805f01463374003811f02e9005e37b80030102007c2df85c10b0a160405180252236365c00b81cf03d207ac0b74025804a0d9c0cf801703d207ac06f843d0dd1009601280d50379007e001801f010100b684b82530301007e051817f0331005600980110006020400a85a7022a033c25b80a3003d00560018081002a1704014c2a30059005605181770331004e0018011002a3e8c00188450102004c014817b01f20baa014c081000621140098159006a054c014912a8043023c0cf83aa803f05ec0cc40158102000c0088013002a008482b802d003e07ac46c402d814605ec6bc811f057d00860018011006a02040518153004205ec0ce818f1cda07a40e380f91ccd008637b8142803f0b8c1544017825600d200ac003010200440098003019e01aa009c47301a212dc4ca80a3000f17042e18007011e18e431a852103421884002856e8023000c0408011009a007a008c06f214603c42eb8055024e0b0c25b8034800702040048049000600440198013058a005400b801f01e207342c0859d051a019a00fc0931692099c59a401780060044040801500260b1431080330012044416e840d00b203b400b846d00ea079c091401785ba04440198017088a41a4018815101ee1c7c1058256802f0b7402c8033014e04dc12c80db0279005602b87f300dd004e024801f0082000c1318049003e0054001826304fa012400f817b003e05544e582c503e2005a008c003003e02040108011002601bc01e802d02fa05544e582e903e20142016c193005900f60018011002605941ac402d9a0a070c71f40138006004413e8081032601240458013005a024c0888043007a3d6c61e80631a09010e00f815902f500b6024800300420044131801f077e08bc8178015829e05ea008c021000601240458013003e2d1c00a80110b8200b4020902f045e016a016c057137a210c1d7836b167d00560248021000607a40f38043002a015c0378f7704aa17bc12e875d053203742bf4015807a012c00a829901c90046024808b0026007c040802d03f216ec0208010805b022c0248b4b003e2d1c01080030102010c0168e85005a007c022805b0ca607bc0fa81651c9a378409281970269010e00f80490081008600180490116007c04085bf0b72170c7bc80211696010c0f581f5008201160d18643027d010e0098043008a00440f480cd00970954036832704922cd2022c01f008301040bd404383ce07c40214011802200b402e80c91bc1010e00f82c500820a240bd8011005a017440981a300a63782010c0811ef2170c2dc85bf003e064c02181f103de0b140b780208087000c131827d0102064c7bc85c30b7216fc024801f058a005c010c17b00ca01f200bc159029e0b8c81440038092007c0408017099a055400182c50c420b8c0b781eb03e207e405b82ad0082064c7568cc71d1e010c2b087931d5601ec20d8069014600841198ea706fa48b425e80d70c661024289828b013901060b08b46804b01cc02f80a480070b1400b80491ef21aa48738f7d004a000c0f581f50082045c8fc819f0322022c00f82af0eb210841df808302b101060aa80bf058a188415640039ee613940cd800302aa007c4e581af008207a40b781568083081417182c4804b02040f68006802f0204024808b0026005c2c685a9004a064c0f685b5003e05ec0208124804b007c5a38abb1686058c52140178116007c040804b01d6012c03b80170092022c00f82af004a0114041d13b21f20afa022c065003e012462c808b002602040228c470b1205ec03e4045812a0f7c6c94025809601dc00b80490116004c00f82af01020f342e08065004a317457d8c5918aa426c39087230d62011404a8c4707d202e4627404583ca071402240258096005c00f808302f602042e085c30092022c009801f024a009471f81eb158e016c32985451bba2bf405683c4810701dc024801f055e314c87c8a8880970204024808b002e01dc041804b0326004c04685cf01fe0b1403286211ae640e404a80911505023604080490116005c03b80830096064c00f808102f604e4032862f00f9012e5a28013011a007c5a380130b12012c25f8b40811b) (ReplayFast.packedGroup 4 0xc04085c101f600ac5558915015a02f2008c0810006001c004801d02e2002c008802102ee006c2e081008043000c00e802303d2001408b89cb1ece125c0a3812c802300040688010803b00240008023000e03440018081085600842da85c11b4a05a4008c02b155624541e98aa28013008c00380d100060204013811f001210ac0ad85b50b8200746d28169076225bc62083dd0d7a060a004c00900173fec0024009801207a40f68081000e0344013811f000600441aa800701a207b4004801103d20204013811f000600a40058643030a077c6cc4029800e002400283cd03d2008c24884c7054612dc08b89cb1ece1284043400983ce07a40f68081000e0344013811f000600241618d8f1b7a36746e08dc70b82170c32188ab036a2d2a013c023000e03440018081120e2a0c04a802703da07a40b880c700520024546402980060204014800b0c8606ac0c24029800602042e08dd10c86042a013c0d1085616d42e08da502d2031a011c00701a20204013811f0046241c04a8a828047020400380d1004e047c0f58021005607ea010c00301023fec011804d0041009e0f58081000610ac2e08da503f200740fa80070226190c01382f50041009e06881fd002325dc624817907a641cc6284009889e0012003c003006a001c2e08081000a)) (q (ReplayFast.packedGroup 3 0x41df84790aae170c0998181028a00dc08180a300f608e409090a900f1002e0028001010207b4004800304a200fc0124009800e00040018081002205f4009860303da01fc00480e1005e01cc1f985c506be006438940098002001c0088081000605f4009860303ce07ac0f680350012002c2e1818d003e034c0ef8e871c9a39fc00b8de08017171400a801b0016077c939401b9c8238fc71d897d1c5d004e2c480a30001004600280010006004425081288023001c474400b83be378472680f51d0900266828d0b03be3442003c0130003001c00e81e9002205b41518007003a07a4008816d0046002c0b880090002) (ReplayFast.packedGroup 2 0x2000c6874001800a000404080070012000c06c8ffb0049001e0028081000600240038001005e04447fd8025077e48d42fd85ef00e2155c913800d001e06a408640078006020400080051ff6009400480050222002c0408003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28021 : (runProg 6 (evenMask 217) (s28021,get4 s28021 0) p28021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28021 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1190 87),(R Z5018 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5708 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3065 64),(R (R Z7178 u16 16) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4530,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1430,(R (R Z5148 u78 78) u96 96),Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z5829,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3432,(R Z7381 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4753 u72 72) u78 78) u86 86),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5280,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6760,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,(R Z7735 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1955,(R Z5459 u86 86),Z1955,Z1955⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6926 u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨(R u26 Z1312 26),Z5044,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2206,Z5731,Z2206,Z2206⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7249 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4572 u96 96),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1501,(R Z5169 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2327 109),Z6008,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3465,Z7442,Z3465,Z3465⟩⟩,⟨⟨(R Z587 u16 16),(R Z4779 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,(R (R Z5315 u84 84) u86 86),Z1774,Z1774⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,Z7783,Z3758,Z3758⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z4911 u78 78) u96 96),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1989,(R Z5482 u86 86),Z1989,Z1989⟩,⟨(R u120 Z2819 120),Z6962,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4330 u86 86) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1330 26),(R (R Z5077 u78 78) u84 84),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2233 107),(R Z5761 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3216 64),(R Z7303 u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4645,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1533,(R Z5205 u84 84),Z1533,Z1533⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,Z7475,Z3575,Z3575⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4805 u72 72) u86 86),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1833,(R (R Z5374 u84 84) u96 96),Z1833,Z1833⟩,⟨Z2642,Z6853,Z2642,Z2642⟩,Z3816⟩,⟨⟨Z1005,(R Z4946 u84 84),Z1005,Z1005⟩,⟨Z2038,Z5655,Z2038,Z2038⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7003,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,Z4092⟩⟩,⟨⟨⟨Z159,Z4484,Z159,Z159⟩,⟨(R u26 Z1414 26),(R (R Z5101 u78 78) u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2250 43),Z5791,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3319,(R Z7345 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z459,Z4708,Z459,Z459⟩,⟨Z1611,Z5253,Z1611,Z1611⟩,⟨(R u49 Z2495 49),Z6723,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3641,Z7598,Z3641,Z3641⟩⟩,⟨⟨Z724,(R Z4851 u72 72),Z724,Z724⟩,⟨Z1882,(R Z5402 u84 84),Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6902,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3880⟩,⟨⟨Z1114,Z4993,Z1114,Z1114⟩,⟨Z2067,Z5677,Z2067,Z2067⟩,⟨Z2999,(R Z7064 u16 16),Z2999,Z2999⟩,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4213 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1255 26),Z5023,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2155,(R Z5712 u96 96),Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R Z7185 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1466,(R (R Z5152 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z5842,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3437,(R Z7393 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4759 u72 72) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,Z5287,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,(R Z7741 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4882 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1964,(R (R Z5465 u86 86) u96 96),Z1964,Z1964⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z6930 u16 16),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩,(R (R Z4010 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4252,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1316 26),Z5055,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),Z5738,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3150 109),Z7263,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z304,(R Z4588 u96 96),Z304,Z304⟩,⟨Z1516,(R Z5175 u78 78),Z1516,Z1516⟩,⟨(R u45 Z2331 45),Z6041,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,(R Z7448 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4788 u72 72) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,(R (R Z5319 u84 84) u86 86),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z6830,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3762,Z7791,Z3762,Z3762⟩⟩,⟨⟨(R u87 Z979 87),(R Z4915 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1994,(R Z5488 u86 86),Z1994,Z1994⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6968,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4340 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1365,(R (R Z5083 u78 78) u84 84),Z1365,Z1365⟩,⟨(R u107 Z2238 107),(R Z5767 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3258 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z360,Z4652,Z360,Z360⟩,⟨Z1573,(R Z5213 u86 86),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3595,Z7492,Z3595,Z3595⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4810 u72 72) u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1847,(R (R Z5379 u84 84) u96 96),Z1847,Z1847⟩,⟨(R Z2651 u56 56),Z6869,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3825⟩,⟨⟨(R Z1068 u23 23),(R Z4954 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2047,Z5660,Z2047,Z2047⟩,⟨(R u113 Z2928 113),Z7010,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4102⟩⟩,⟨⟨⟨Z165,Z4494,Z165,Z165⟩,⟨Z1418,(R Z5130 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z5801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,(R (R Z7355 u16 16) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4736 u72 72) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u87 Z1615 87),Z5260,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3654,Z7602,Z3654,Z3654⟩⟩,⟨⟨(R Z749 u16 16),(R Z4858 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,(R Z5411 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6908,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3888⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z4999,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u120 Z2078 120),Z5682,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u107 Z3028 107),(R Z7097 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1302 u90 90),Z5030,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,Z5719,Z2178,Z2178⟩,⟨(R (R Z3103 u92 92) u128 128),Z7193,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z261,(R Z4554 u96 96),Z261,Z261⟩,⟨Z1490,(R Z5158 u78 78),Z1490,Z1490⟩,⟨(R u109 Z2314 109),Z5854,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,Z7414,Z3454,Z3454⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4763 u72 72) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1749,Z5295,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6775 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,(R Z7759 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z883,(R Z4889 u72 72),Z883,Z883⟩,⟨Z1973,(R (R Z5470 u86 86) u96 96),Z1973,Z1973⟩,⟨Z2804,Z6938,Z2804,Z2804⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4276 u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1320 26),(R Z5064 u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2224 43),Z5746,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3203 126),(R Z7294 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z318,Z4604,Z318,Z318⟩,⟨(R u26 Z1520 26),(R Z5182 u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2338 45),Z6073,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3528,Z7453,Z3528,Z3528⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4792 u72 72) u84 84),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5324 u84 84) u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z6842 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3773⟩,⟨⟨Z991,Z4925,Z991,Z991⟩,⟨Z2006,(R Z5494 u86 86),Z2006,Z2006⟩,⟨(R u120 Z2867 120),(R Z6994 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4352 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1385,(R (R Z5091 u78 78) u86 86),Z1385,Z1385⟩,⟨Z2242,(R Z5773 u96 96),Z2242,Z2242⟩,⟨Z3263,(R (R Z7322 u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4674,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1579,(R Z5217 u86 86),Z1579,Z1579⟩,⟨(R u64 Z2452 64),(R Z6540 u92 92),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩,⟨⟨Z677,(R Z4840 u72 72),Z677,Z677⟩,⟨Z1856,(R Z5385 u84 84),Z1856,Z1856⟩,⟨(R u120 Z2660 120),Z6875,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3859⟩,⟨⟨Z1100,(R Z4958 u86 86),Z1100,Z1100⟩,⟨Z2051,(R Z5666 u96 96),Z2051,Z2051⟩,⟨(R u26 Z2962 26),Z7024,(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4120⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4510,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1422,(R Z5135 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2274 107),Z5810,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3382,(R Z7362 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R Z507 u78 78),(R Z4742 u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1621 u96 96),Z5267,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2512 113),(R Z6748 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,(R Z7689 u92 92),Z3672,Z3672⟩⟩,⟨⟨Z775,(R (R Z4862 u72 72) u96 96),Z775,Z775⟩,⟨(R u45 Z1892 45),(R Z5447 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z6914,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),Z5004,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2086,Z5690,Z2086,Z2086⟩,⟨(R u107 Z3037 107),Z7139,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1308 26),Z5036,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2201,Z5725,Z2201,Z2201⟩,⟨(R u45 Z3124 45),Z7239,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z267,(R Z4564 u96 96),Z267,Z267⟩,⟨Z1497,(R Z5164 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2322 109),Z5953,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,Z7420,Z3460,Z3460⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4774 u72 72) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6787,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3737,Z7772,Z3737,Z3737⟩⟩,⟨⟨Z906,(R Z4897 u72 72),Z906,Z906⟩,⟨Z1982,(R Z5476 u86 86),Z1982,Z1982⟩,⟨(R (R Z2812 u23 23) u56 56),Z6943,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4312 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1324 26),(R Z5070 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2228 107),(R Z5755 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7299 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z341,Z4626,Z341,Z341⟩,⟨(R u26 Z1525 26),(R (R Z5193 u84 84) u86 86),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u109 Z2360 109),(R Z6236 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3569,Z7457,Z3569,Z3569⟩⟩,⟨⟨Z618,(R (R Z4801 u72 72) u86 86),Z618,Z618⟩,⟨(R u107 Z1819 107),(R (R Z5363 u84 84) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z6848,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩,⟨⟨Z998,(R (R Z4937 u84 84) u86 86),Z998,Z998⟩,⟨Z2020,(R Z5502 u86 86),Z2020,Z2020⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6998 u92 92),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z4080⟩⟩,⟨⟨⟨Z146,(R Z4476 u96 96),Z146,Z146⟩,⟨(R Z1409 u92 92),(R (R Z5095 u78 78) u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),(R Z5780 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3283 64),(R Z7328 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1588,(R Z5248 u96 96),Z1588,Z1588⟩,⟨(R Z2482 u128 128),Z6716,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3619,(R Z7590 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z694 u16 16),(R Z4846 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R Z5392 u84 84),Z1863,Z1863⟩,⟨(R Z2678 u84 84),(R Z6891 u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3864⟩,⟨⟨Z1104,(R Z4963 u86 86),Z1104,Z1104⟩,⟨Z2058,Z5672,Z2058,Z2058⟩,⟨(R u126 Z2984 126),Z7044,(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R (R Z4132 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4520,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1426 26),(R Z5142 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2278 107),Z5822,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3393,(R Z7373 u16 16),Z3393,Z3393⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4748 u72 72),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5271 u96 96),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z6755,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3682,Z7703,Z3682,Z3682⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4868 u72 72),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 Z1930 109),(R (R Z5454 u86 86) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2753,(R (R Z6922 u16 16) u92 92),Z2753,Z2753⟩,(R Z3984 u72 72)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),Z5011,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2097 u72 72),Z5697,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u107 Z3045 107),(R Z7173 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4194 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1192 87),(R Z5020 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5709 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3067,(R Z7179 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z231 65),Z4532,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1431,(R (R Z5149 u78 78) u96 96),Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z5831,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3433,(R Z7384 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4756 u72 72) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5282,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6761,Z2522,Z2522⟩,⟨Z3707,(R Z7736 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4876 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,(R Z5461 u86 86),Z1956,Z1956⟩,⟨(R u126 Z2768 126),(R Z6927 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1313 26),Z5046,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2211 43),Z5732,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3143 109),(R Z7251 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4578 u96 96),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1506,(R Z5171 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z6034,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z7444 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z588 u16 16),(R Z4781 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1775,(R (R Z5316 u84 84) u86 86),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z6808 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,Z7784,Z3759,Z3759⟩⟩,⟨⟨(R Z959 u23 23),(R Z4912 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1990,(R Z5483 u86 86),Z1990,Z1990⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6963,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z4331 u86 86) u96 96),Z87,Z87⟩,⟨(R u26 Z1332 26),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2234 107),(R Z5762 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3220 64),(R Z7304 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z348 u72 72),Z4646,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1536 26),(R Z5207 u84 84),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3578,Z7479,Z3578,Z3578⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4806 u72 72) u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,(R (R Z5375 u84 84) u96 96),Z1837,Z1837⟩,⟨Z2644,Z6857,Z2644,Z2644⟩,Z3818⟩,⟨⟨Z1009,(R Z4947 u84 84),Z1009,Z1009⟩,⟨Z2043,Z5656,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7004,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,Z4096⟩⟩,⟨⟨⟨Z160,Z4488,Z160,Z160⟩,⟨(R u26 Z1415 26),(R Z5127 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2251 43),Z5793,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,(R Z7349 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z471 26),Z4726,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u87 Z1612 87),Z5255,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),Z6724,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩,⟨⟨(R Z746 u16 16),(R Z4853 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1884,(R Z5403 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6904,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3881⟩,⟨⟨Z1115,Z4994,Z1115,Z1115⟩,⟨(R Z2072 u56 56),Z5679,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3005 43),Z7073,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4150 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4214 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨Z2175,(R Z5714 u96 96),Z2175,Z2175⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7186 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z247,Z4544,Z247,Z247⟩,⟨Z1470,(R (R Z5154 u78 78) u96 96),Z1470,Z1470⟩,⟨(R u45 Z2310 45),Z5844,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,(R Z7401 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4760 u72 72) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1743,Z5289,Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R Z6770 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,(R Z7742 u92 92),Z3713,Z3713⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4883 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1965,(R (R Z5466 u86 86) u96 96),Z1965,Z1965⟩,⟨(R u126 Z2777 126),Z6933,(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4011 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4254 u84 84) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1317 26),(R (R Z5057 u78 78) u84 84),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2216 43),Z5740,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3151 109),Z7279,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z307,Z4592,Z307,Z307⟩,⟨Z1517,(R Z5177 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2333 45),Z6065,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,(R Z7449 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z606,(R (R (R Z4789 u72 72) u84 84) u96 96),Z606,Z606⟩,⟨Z1781,(R (R Z5320 u84 84) u86 86),Z1781,Z1781⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨(R u87 Z980 87),(R Z4916 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1995,(R Z5489 u86 86),Z1995,Z1995⟩,⟨(R u87 Z2828 87),(R Z6982 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4346 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R (R Z5085 u78 78) u84 84),Z1371,Z1371⟩,⟨(R u107 Z2239 107),(R Z5768 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3260 u128 128),(R Z7315 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z366,Z4656,Z366,Z366⟩,⟨Z1575,(R Z5214 u86 86),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6496 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3596,(R Z7522 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4812 u72 72) u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1849,(R (R Z5381 u84 84) u96 96),Z1849,Z1849⟩,⟨(R Z2653 u56 56),Z6870,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3830⟩,⟨⟨(R u87 Z1082 87),(R Z4955 u86 86),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2048,Z5662,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z7012,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4104⟩⟩,⟨⟨⟨Z176,Z4496,Z176,Z176⟩,⟨Z1419,(R Z5131 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2271 107),Z5804,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3339,(R (R Z7357 u16 16) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z489,(R Z4739 u72 72),Z489,Z489⟩,⟨(R u87 Z1616 87),Z5262,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2509 113),Z6728,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,Z7608,Z3656,Z3656⟩⟩,⟨⟨Z750,(R (R Z4859 u72 72) u96 96),Z750,Z750⟩,⟨Z1888,(R Z5416 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z6909,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3890⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z5001,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2080,Z5684,Z2080,Z2080⟩,⟨(R u107 Z3031 107),Z7098,(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4224,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1304 u90 90),Z5031,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2179,Z5720,Z2179,Z2179⟩,⟨(R (R Z3104 u92 92) u128 128),Z7200,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z262,(R Z4556 u96 96),Z262,Z262⟩,⟨Z1493,(R Z5159 u78 78),Z1493,Z1493⟩,⟨(R u109 Z2315 109),Z5856,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,Z7415,Z3455,Z3455⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4765 u72 72) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R Z6777 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3724,(R Z7763 u92 92),Z3724,Z3724⟩⟩,⟨⟨(R u26 Z894 26),(R Z4891 u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1975,(R (R Z5472 u86 86) u96 96),Z1975,Z1975⟩,⟨(R (R Z2809 u23 23) u56 56),Z6940,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4280 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1321 26),(R Z5065 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2225 43),Z5751,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7296 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z321 u23 23),Z4612,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1521,(R Z5184 u78 78),Z1521,Z1521⟩,⟨(R u109 Z2356 109),Z6085,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3563,Z7454,Z3563,Z3563⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4793 u72 72) u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1807,(R (R Z5326 u84 84) u86 86),Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z6843 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3774⟩,⟨⟨Z992,Z4932,Z992,Z992⟩,⟨Z2012,(R Z5496 u86 86),Z2012,Z2012⟩,⟨(R u120 Z2869 120),(R Z6995 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4360 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R (R Z5092 u78 78) u86 86) u96 96),Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R Z5774 u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3270 64),(R Z7323 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4676,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1582,(R Z5219 u86 86),Z1582,Z1582⟩,⟨(R Z2457 u16 16),Z6569,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3616,Z7535,Z3616,Z3616⟩⟩,⟨⟨Z688,(R Z4841 u72 72),Z688,Z688⟩,⟨Z1858,(R Z5387 u84 84),Z1858,Z1858⟩,⟨(R u120 Z2665 120),(R Z6885 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3860⟩,⟨⟨Z1101,(R Z4959 u86 86),Z1101,Z1101⟩,⟨Z2053,(R Z5667 u96 96),Z2053,Z2053⟩,⟨(R u126 Z2973 126),Z7027,(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4512,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1423,(R Z5137 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2275 107),Z5815,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3388,(R Z7364 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4743 u72 72),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u64 Z1629 64),(R Z5268 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2513 113),Z6749,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,(R Z7693 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z776,(R (R Z4863 u72 72) u96 96),Z776,Z776⟩,⟨(R u109 Z1918 109),(R Z5449 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R Z6917 u16 16),Z2731,Z2731⟩,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),Z5006,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u120 Z2087 120),Z5692,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3041 107),Z7140,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1309 26),Z5039,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2202,Z5726,Z2202,Z2202⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7244,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z269,(R Z4566 u96 96),Z269,Z269⟩,⟨Z1498,(R Z5165 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2323 109),(R Z5989 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7434 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z565,(R Z4775 u72 72),Z565,Z565⟩,⟨Z1768,Z5304,Z1768,Z1768⟩,⟨(R u113 Z2554 113),Z6790,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,Z7776,Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z4902 u72 72),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1984,(R Z5478 u86 86),Z1984,Z1984⟩,⟨(R u120 Z2815 120),(R Z6949 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1325 26),(R Z5072 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2229 107),(R Z5756 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7300 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u87 Z342 87),Z4628,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1527,(R (R Z5198 u84 84) u96 96),Z1527,Z1527⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6242 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3570,Z7458,Z3570,Z3570⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4802 u72 72) u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),(R Z5365 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6850,Z2626,Z2626⟩,Z3810⟩,⟨⟨Z999,(R Z4940 u84 84),Z999,Z999⟩,⟨Z2021,(R Z5507 u86 86),Z2021,Z2021⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6999 u92 92),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R Z4082 u96 96)⟩⟩,⟨⟨⟨Z152,Z4478,Z152,Z152⟩,⟨(R Z1410 u92 92),(R (R Z5096 u78 78) u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),(R Z5782 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7330 u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4698,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1591,Z5249,Z1591,Z1591⟩,⟨(R Z2484 u128 128),Z6718,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3620,(R Z7592 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z695 u16 16),(R Z4848 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1875,(R Z5396 u84 84),Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z6892,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3866⟩,⟨⟨Z1105,(R Z4965 u86 86),Z1105,Z1105⟩,⟨Z2060,Z5673,Z2060,Z2060⟩,⟨Z2986,Z7045,Z2986,Z2986⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4522,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1427 26),(R Z5143 u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2297 45),Z5823,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3394,(R Z7375 u16 16),Z3394,Z3394⟩⟩,⟨⟨Z512,(R Z4750 u72 72),Z512,Z512⟩,⟨Z1678,(R Z5274 u96 96),Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z6756,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3683,Z7728,Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4870 u72 72),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1939,(R Z5455 u86 86),Z1939,Z1939⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6923 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R u87 Z1185 87),(R Z5012 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5699,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,(R Z7174 u16 16),Z3047,Z3047⟩,(R Z4180 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1200 87),Z5021,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5710 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3070 64),(R Z7181 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1432,(R (R Z5150 u78 78) u96 96),Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z5836,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R Z7388 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4757 u72 72) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5284,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6764 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,(R Z7737 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1959,(R Z5463 u86 86),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6928 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1314 26),Z5048,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),Z5735,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3145 109),(R Z7253 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4580 u96 96),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1513,(R Z5172 u78 78),Z1513,Z1513⟩,⟨Z2329,(R Z6037 u16 16),Z2329,Z2329⟩,⟨Z3488,(R Z7445 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z589,(R Z4783 u72 72),Z589,Z589⟩,⟨Z1778,(R (R (R Z5317 u84 84) u86 86) u96 96),Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3760,Z7787,Z3760,Z3760⟩⟩,⟨⟨Z960,(R Z4913 u78 78),Z960,Z960⟩,⟨Z1991,(R Z5485 u86 86),Z1991,Z1991⟩,⟨(R u120 Z2821 120),Z6965,(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R Z4045 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4332 u86 86) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1333 26),(R (R Z5080 u78 78) u84 84),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2236 107),(R Z5763 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3237,(R Z7305 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z354,Z4647,Z354,Z354⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R Z5211 u86 86),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3589,Z7483,Z3589,Z3589⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4807 u72 72) u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1840,(R (R Z5376 u84 84) u96 96),Z1840,Z1840⟩,⟨Z2648,Z6863,Z2648,Z2648⟩,Z3821⟩,⟨⟨Z1042,(R Z4949 u84 84),Z1042,Z1042⟩,⟨Z2044,Z5657,Z2044,Z2044⟩,⟨(R (R u120 Z2887 120) u128 128),Z7005,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z4098⟩⟩,⟨⟨⟨Z161,Z4490,Z161,Z161⟩,⟨(R u26 Z1416 26),(R (R Z5128 u78 78) u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2252 43),Z5795,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3325,(R (R Z7353 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z472,Z4728,Z472,Z472⟩,⟨(R u87 Z1613 87),Z5257,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3652,Z7600,Z3652,Z3652⟩⟩,⟨⟨(R Z747 u16 16),(R Z4854 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1885,(R Z5407 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6906,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3882⟩,⟨⟨(R Z1116 u24 24),Z4996,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2076,Z5680,Z2076,Z2076⟩,⟨(R u43 Z3009 43),Z7078,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4152 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4215 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1293,Z5026,Z1293,Z1293⟩,⟨Z2176,(R Z5716 u96 96),Z2176,Z2176⟩,⟨(R (R Z3101 u92 92) u128 128),Z7191,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z256,Z4550,Z256,Z256⟩,⟨Z1473,(R (R Z5156 u78 78) u96 96),Z1473,Z1473⟩,⟨(R u45 Z2311 45),Z5846,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3451,Z7402,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4761 u72 72) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1744,Z5291,Z1744,Z1744⟩,⟨(R u49 Z2528 49),(R Z6773 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,(R Z7746 u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1967,(R (R Z5467 u86 86) u96 96),Z1967,Z1967⟩,⟨Z2787,(R Z6936 u92 92),Z2787,Z2787⟩,(R (R Z4012 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4256 u84 84) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1318 26),(R (R Z5058 u78 78) u86 86),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2218 43),Z5742,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3191 126),Z7288,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z309,Z4596,Z309,Z309⟩,⟨Z1518,(R Z5178 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z6069,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,(R Z7450 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4790 u72 72) u84 84),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1782,(R (R Z5321 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z6839 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨Z982,(R Z4918 u78 78),Z982,Z982⟩,⟨Z1996,(R Z5491 u86 86),Z1996,Z1996⟩,⟨(R u87 Z2831 87),(R Z6992 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4348 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,(R (R Z5087 u78 78) u84 84),Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R Z5769 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3261 u128 128),(R Z7316 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4664,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1576,(R Z5215 u86 86),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6533 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3613,(R Z7527 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u109 Z664 109),(R Z4838 u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1850,(R Z5382 u84 84),Z1850,Z1850⟩,⟨(R Z2654 u56 56),Z6871,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3854⟩,⟨⟨(R u87 Z1083 87),(R (R Z4956 u86 86) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2049,(R Z5663 u96 96),Z2049,Z2049⟩,⟨Z2942,Z7013,Z2942,Z2942⟩,Z4112⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4502,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1420,(R Z5132 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2272 107),Z5806,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,(R (R Z7358 u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z500,(R Z4740 u72 72),Z500,Z500⟩,⟨Z1617,Z5263,Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z6739,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3660,Z7619,Z3660,Z3660⟩⟩,⟨⟨Z773,(R (R Z4860 u72 72) u96 96),Z773,Z773⟩,⟨Z1889,(R (R Z5444 u86 86) u96 96),Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z6910,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3962⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z5002 u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u120 Z2081 120),Z5686,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3033 107),(R Z7128 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1305 u90 90),Z5033,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2180,Z5722,Z2180,Z2180⟩,⟨Z3105,(R Z7217 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z263,(R Z4558 u96 96),Z263,Z263⟩,⟨Z1494,(R Z5160 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2316 109),Z5861,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4767 u72 72) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z6783 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7764 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u26 Z900 26),(R Z4893 u72 72),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1979,(R Z5473 u86 86),Z1979,Z1979⟩,⟨(R (R Z2810 u23 23) u56 56),Z6941,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4294 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1322 26),(R Z5066 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2226 107),(R Z5753 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R (R Z7297 u16 16) u92 92),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z323 u23 23),Z4620,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1522,(R Z5186 u78 78),Z1522,Z1522⟩,⟨(R u109 Z2357 109),(R Z6108 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3564,Z7455,Z3564,Z3564⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4794 u72 72) u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5353 u84 84) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R Z6844 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩,⟨⟨Z993,Z4934,Z993,Z993⟩,⟨Z2017,(R Z5498 u86 86),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6996 u92 92),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1407 u92 92),(R (R Z5093 u78 78) u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5776 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3271 64),(R Z7325 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4682,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1584,(R Z5221 u86 86),Z1584,Z1584⟩,⟨Z2476,Z6714,Z2476,Z2476⟩,⟨Z3617,Z7536,Z3617,Z3617⟩⟩,⟨⟨(R Z692 u16 16),(R Z4843 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1859,(R Z5389 u84 84),Z1859,Z1859⟩,⟨(R u120 Z2666 120),Z6886,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3861⟩,⟨⟨Z1102,(R Z4960 u86 86),Z1102,Z1102⟩,⟨Z2054,(R Z5669 u96 96),Z2054,Z2054⟩,⟨(R u126 Z2978 126),Z7031,(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4514 u96 96),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u26 Z1424 26),(R (R Z5138 u78 78) u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2276 107),Z5817,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3390,(R Z7365 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R Z509 u90 90),(R Z4744 u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u64 Z1632 64),(R Z5269 u96 96),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2514 113),Z6753,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3677,(R Z7695 u92 92),Z3677,Z3677⟩⟩,⟨⟨Z810,(R (R Z4865 u72 72) u96 96),Z810,Z810⟩,⟨(R u109 Z1924 109),(R Z5451 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R Z6918 u16 16),Z2734,Z2734⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),Z5007,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u120 Z2089 120),Z5693,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 Z3042 107),Z7141,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1310 26),Z5041,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7246,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4568 u96 96),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1499,(R Z5166 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2325 109),(R Z5991 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7435,Z3463,Z3463⟩⟩,⟨⟨Z579,(R Z4776 u72 72),Z579,Z579⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3741,Z7778,Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z4905 u78 78) u84 84),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1986,(R Z5480 u86 86),Z1986,Z1986⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6950,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,(R Z4037 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4324 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1326 26),(R (R (R Z5073 u78 78) u84 84) u86 86),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2230 107),(R Z5758 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z7301 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z343 87),Z4632,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1530 26),(R Z5202 u84 84),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6244 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3572,Z7459,Z3572,Z3572⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4803 u72 72) u86 86) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1828 107),(R Z5372 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6851,Z2628,Z2628⟩,Z3813⟩,⟨⟨Z1003,(R (R Z4942 u84 84) u96 96),Z1003,Z1003⟩,⟨Z2022,(R Z5653 u96 96),Z2022,Z2022⟩,⟨(R u120 Z2878 120),Z7001,(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨Z156,Z4480,Z156,Z156⟩,⟨(R Z1411 u92 92),(R (R Z5097 u78 78) u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),(R Z5787 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,(R (R Z7343 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),Z4700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1609 87),Z5250,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u128 128),(R Z6721 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3632,(R Z7593 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z4849 u72 72) u96 96),Z696,Z696⟩,⟨Z1876,(R Z5398 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2688 49),Z6897,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3868⟩,⟨⟨Z1112,Z4991,Z1112,Z1112⟩,⟨Z2062,Z5674,Z2062,Z2062⟩,⟨(R u126 Z2989 126),(R Z7053 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4524,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1428 26),(R Z5145 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2298 45),Z5825,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3395,(R Z7378 u16 16),Z3395,Z3395⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4751 u72 72) u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6757,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R Z7733 u92 92),Z3684,Z3684⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4871 u72 72),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1943,(R Z5456 u86 86),Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6924 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u87 Z1186 87),(R Z5013 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5701,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3052,(R Z7175 u16 16),Z3052,Z3052⟩,(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5711 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,(R Z7184 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z237 65),Z4536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1433,(R (R Z5151 u78 78) u96 96),Z1433,Z1433⟩,⟨(R u45 Z2308 45),Z5840,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3436,(R Z7392 u16 16),Z3436,Z3436⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1731,Z5286,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z6766 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R Z7739 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4880 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1962,(R (R Z5464 u86 86) u96 96),Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R Z6929 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z4009 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4250,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1315 26),Z5050,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z5737,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3147 109),(R Z7255 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z300,(R Z4586 u96 96),Z300,Z300⟩,⟨Z1514,(R Z5173 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2330 45),(R Z6040 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,(R Z7446 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4784 u72 72) u84 84) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,(R (R Z5318 u84 84) u86 86),Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3761,Z7788,Z3761,Z3761⟩⟩,⟨⟨(R Z962 u23 23),(R Z4914 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1993,(R Z5487 u86 86),Z1993,Z1993⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6967,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4338 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R (R Z5081 u78 78) u84 84),Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z5765 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3255,(R Z7309 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z357,Z4648,Z357,Z357⟩,⟨Z1572,(R (R Z5212 u86 86) u96 96),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3591,(R Z7491 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4808 u72 72) u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1841,(R (R Z5377 u84 84) u96 96),Z1841,Z1841⟩,⟨(R Z2650 u56 56),Z6864,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3823⟩,⟨⟨(R Z1065 u23 23),(R Z4951 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,Z5658,Z2046,Z2046⟩,⟨(R u49 Z2902 49),Z7006,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4100⟩⟩,⟨⟨⟨Z163,Z4492,Z163,Z163⟩,⟨(R u26 Z1417 26),(R Z5129 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2269 107),Z5799,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3327,(R (R Z7354 u16 16) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4733 u72 72) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1614,(R Z5258 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,Z7601,Z3653,Z3653⟩⟩,⟨⟨(R Z748 u16 16),(R Z4856 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1886,(R Z5409 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z6907 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3887⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z4997,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2077,Z5681,Z2077,Z2077⟩,⟨(R u43 Z3018 43),Z7086,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4216 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1301 u90 90),Z5028,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,Z5717,Z2177,Z2177⟩,⟨(R Z3102 u92 92),(R Z7192 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z258,Z4552,Z258,Z258⟩,⟨Z1489,(R Z5157 u78 78),Z1489,Z1489⟩,⟨(R u45 Z2312 45),Z5851,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R Z7413 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4762 u72 72) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1748,Z5292,Z1748,Z1748⟩,⟨(R u49 Z2530 49),(R Z6774 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3716,(R Z7750 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4888 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1970,(R (R Z5468 u86 86) u96 96),Z1970,Z1970⟩,⟨Z2801,Z6937,Z2801,Z2801⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4268 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1319 26),(R (R Z5063 u78 78) u96 96),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2223 43),Z5744,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3202 126),(R Z7293 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z315,Z4600,Z315,Z315⟩,⟨Z1519,(R Z5180 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2336 45),Z6070,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3524,(R Z7451 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z613,(R (R Z4791 u72 72) u84 84),Z613,Z613⟩,⟨Z1784,(R (R Z5322 u84 84) u86 86),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6840 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨(R Z986 u84 84),(R Z4920 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1999,(R Z5493 u86 86),Z1999,Z1999⟩,⟨(R u87 Z2833 87),(R Z6993 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4350 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1384,(R (R Z5090 u78 78) u86 86),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R Z5771 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3262 u128 128),(R Z7321 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),Z4672,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1578,(R Z5216 u86 86),Z1578,Z1578⟩,⟨Z2435,(R Z6538 u92 92),Z2435,Z2435⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4839 u72 72) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1853,(R Z5384 u84 84),Z1853,Z1853⟩,⟨(R u120 Z2659 120),Z6872,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3858⟩,⟨⟨(R Z1093 u86 86),(R Z4957 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2050,(R Z5664 u96 96),Z2050,Z2050⟩,⟨Z2946,Z7016,Z2946,Z2946⟩,Z4118⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4504,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1421,(R Z5133 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2273 107),Z5808,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3375,(R (R Z7360 u16 16) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4741 u72 72) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u87 Z1618 87),Z5265,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,(R Z7688 u92 92),Z3671,Z3671⟩⟩,⟨⟨Z774,(R (R Z4861 u72 72) u96 96),Z774,Z774⟩,⟨Z1890,(R Z5446 u86 86),Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z6913,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z5003,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u120 Z2083 120),Z5687,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3035 107),(R Z7133 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1306,Z5035,Z1306,Z1306⟩,⟨Z2200,Z5724,Z2200,Z2200⟩,⟨(R u45 Z3121 45),(R Z7238 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z265,(R Z4560 u96 96),Z265,Z265⟩,⟨Z1495,(R Z5162 u78 78),Z1495,Z1495⟩,⟨(R u109 Z2317 109),Z5867,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,Z7419,Z3458,Z3458⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4769 u72 72) u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1755,Z5300,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6784,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,Z7770,Z3735,Z3735⟩⟩,⟨⟨(R u26 Z901 26),(R Z4895 u72 72),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1981,(R Z5474 u86 86),Z1981,Z1981⟩,⟨(R (R Z2811 u23 23) u56 56),Z6942,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1323 26),(R Z5067 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2227 107),(R Z5754 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7298 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u87 Z340 87),Z4624,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1524 26),(R Z5191 u78 78),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6234 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3566,Z7456,Z3566,Z3566⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4798 u72 72) u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1818 107),(R Z5358 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z6845 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3795⟩,⟨⟨Z997,Z4936,Z997,Z997⟩,⟨Z2018,(R Z5500 u86 86),Z2018,Z2018⟩,⟨(R u120 Z2872 120),(R Z6997 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4076⟩⟩,⟨⟨⟨Z141,(R Z4474 u96 96),Z141,Z141⟩,⟨(R Z1408 u92 92),(R (R Z5094 u78 78) u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5778 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3274 64),(R Z7327 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4684,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1585,Z5247,Z1585,Z1585⟩,⟨Z2479,(R Z6715 u16 16),Z2479,Z2479⟩,⟨Z3618,(R Z7588 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R Z693 u16 16),(R Z4844 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1862,(R Z5391 u84 84),Z1862,Z1862⟩,⟨(R u120 Z2671 120),Z6888,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3863⟩,⟨⟨Z1103,(R Z4961 u86 86),Z1103,Z1103⟩,⟨Z2056,(R Z5671 u96 96),Z2056,Z2056⟩,⟨(R u126 Z2983 126),Z7040,(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R (R Z4130 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4516 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1425 26),(R Z5139 u78 78),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2277 107),Z5820,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3392,(R Z7366 u16 16),Z3392,Z3392⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4745 u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u64 Z1638 64),(R Z5270 u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2515 113),(R Z6754 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,Z7697,Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z4867 u72 72) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R u109 Z1925 109),(R Z5453 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2744,(R Z6919 u16 16),Z2744,Z2744⟩,(R Z3982 u72 72)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),Z5009,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u120 Z2092 120),Z5695,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3044 107),Z7142,(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4241,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1311 26),Z5042,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2204,Z5729,Z2204,Z2204⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7248 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4570 u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1500,(R Z5167 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,Z7440,Z3464,Z3464⟩⟩,⟨⟨(R Z586 u16 16),(R Z4778 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1772,Z5311,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,Z7782,Z3756,Z3756⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z4906 u78 78) u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1987,(R Z5481 u86 86),Z1987,Z1987⟩,⟨(R u120 Z2818 120),(R Z6961 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4329 u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1327 26),(R (R Z5076 u78 78) u84 84),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2232 107),(R Z5760 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3213 64),(R Z7302 u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4640,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1531 26),(R Z5203 u84 84),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6261 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4804 u72 72) u86 86),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1830 107),(R (R Z5373 u84 84) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2636,Z6852,Z2636,Z2636⟩,Z3814⟩,⟨⟨Z1004,(R Z4944 u84 84),Z1004,Z1004⟩,⟨Z2032,Z5654,Z2032,Z2032⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7002,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z4088⟩⟩,⟨⟨⟨Z158,Z4482,Z158,Z158⟩,⟨Z1412,(R (R Z5099 u78 78) u86 86),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z5790,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R Z7344 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z455,Z4706,Z455,Z455⟩,⟨Z1610,Z5252,Z1610,Z1610⟩,⟨(R u49 Z2490 49),Z6722,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,Z7597,Z3635,Z3635⟩⟩,⟨⟨(R Z697 u16 16),(R Z4850 u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1879,(R Z5400 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2692 49),(R Z6901 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3875⟩,⟨⟨Z1113,(R Z4992 u96 96),Z1113,Z1113⟩,⟨Z2064,Z5675,Z2064,Z2064⟩,⟨(R Z2996 u90 90),(R Z7062 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1429 26),(R Z5147 u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2299 45),Z5827,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R Z7379 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5279,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),Z6758,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3688,(R Z7734 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z4873 u72 72),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1950,(R Z5457 u86 86),Z1950,Z1950⟩,⟨(R Z2759 u62 62),(R Z6925 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u87 Z1188 87),(R Z5015 u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5706,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3063 64),(R Z7177 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R Z4188 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28021 ok28021)
