import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 1153035865627951152) (lf 57349)) (node (lf 1035920284480454790) (lf 878307492667850806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 123156577386536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140752589619408) (lf 7231862342004387381256) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110510650499207) (lf 3342661) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 8264898028930557345808) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 900822184887795758) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 7674728318260832927758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854089) (lf 3408249) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607913) (lf 756688303369289752) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535523123217) (lf 123159530176596) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992464) (lf 114361557975096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007061) (lf 918841536971112478) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 8265096191712208519192) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 14161428530) (lf 974871) (lf 974871)) (node (lf 13872496543862660726840) (lf 8707908128071660404772) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335443) (lf 3490073) (lf 8707718987882426777656) (lf 1335443)) (node (lf 57727649128485) (lf 1080971125838446656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 837764092583591980) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 8560081958509419560968) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3490127) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577765) (lf 918813493921431568) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 1117002666804314158) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 11006345252) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256136) (lf 10939924496) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 819738698689396760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347153) (lf 17181425726) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1532059) (lf 878301994438541356) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 819741997224280094) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 116009483075620) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 7674674288259443916838) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 140751447654460) (lf 11074183301)) (node (lf 128105521160359) (lf 1080977171206242382) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 8264961094718503436332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611021445) (lf 3375457) (lf 11611021445) (lf 11611021445)) (node (lf 91276186993368266130636814) (lf 8264961079325340647440) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480331) (lf 131953610063926) (lf 15906480331) (lf 15906480331)) (node (lf 16175177963) (lf 17181229094) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295441557) (lf 107212584632344) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957911) (lf 116558433779736) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 7600977398250670227520) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 6494001601647080685604) (lf 2007157) (lf 2007157))) (node (node (lf 104464276209806) (lf 131954482479150) (lf 104464276209806) (lf 104464276209806)) (node (lf 173726931304492) (lf 136350046027806) (lf 173726931304492) (lf 173726931304492)) (node (lf 14564270233) (lf 140751649833016) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 936842186350624810) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 8855121781696298680336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120437257) (lf 12885426222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 134149948997646) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3309933) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 7600977371862391160848) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 136352327729216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 104465416306736) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546503) (lf 1080971123154092056) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 9150422813661565763608) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 828752495416639524) (lf 16712130803) (lf 16712130803))) (node (node (lf 774711505958748292) (lf 13825761358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691372703) (lf 8265060166213724373022) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 96766150443016) (lf 6510321749) (lf 6510321749)) (node (lf 141303956250849) (lf 828759092486406192) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 8781713125362212110384) (lf 1106053)) (node (lf 26940786663461) (lf 1008913531129298998) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744817) (lf 7379517376979811090472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 6494001586253917896712) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432581) (lf 3342663) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 1008908577555300398) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 93468420816916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225005488064806920) (lf 3506553) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1080969475564863656) (lf 7822176175558769311768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750395977) (lf 136354475212896) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 17181376568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667668) (lf 1116999920575774750) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136901614182553) (lf 9150593950447406153752) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023641) (lf 14161526846) (lf 2023641) (lf 2023641)) (node (lf 141303956300009) (lf 1153051257985663012) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 9002947957855609290808) (lf 2483101701)) (node (lf 31339370061833) (lf 954873085252239432) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734143692805) (lf 100067101294636) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 1153022668803866632) (lf 7047258181) (lf 7047258181))) (node (node (lf 1400971) (lf 3391829) (lf 1400971) (lf 1400971)) (node (lf 26941189349415) (lf 1116971880478523408) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 1008919572671741998) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 918817891967942680) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 8265042167208377647162) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 129756331606096) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 1116999921515298860) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 918821190502826014) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288921) (lf 950360687585460262) (lf 6510288921) (lf 6510288921)) (node (lf 2097396) (lf 8560145025396877279270) (lf 2097396) (lf 2097396)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 140753326932028) (lf 1006706695)) (node (lf 128104984289445) (lf 1117009268907638868) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181895) (lf 7527172396562072010796) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 90169483231246) (lf 16443547813) (lf 16443547813))) (node (node (lf 1417349) (lf 3490145) (lf 1417349) (lf 1417349)) (node (lf 35737416622125) (lf 8264979093723850162192) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 112162668904506) (lf 15906480325) (lf 15906480325)) (node (lf 16175177957) (lf 11408998442) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 6863008534118911098904) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265082710607389065360) (lf 7600977402648716738632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1675405039932047444) (lf 8560036937906308562980) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 319523) (lf 12483584058) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 8264961087021922041886) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 134154579509308) (lf 761931) (lf 761931)) (node (lf 17249018097) (lf 7674728333653995716650) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 86871082516496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135164195684672269221896) (lf 14227767342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 7674593210272011567118) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446953) (lf 8855364976076177129488) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071971074416656582) (lf 123158724870216) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1080995317913796814) (lf 129754184122416) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1253401) (lf 774708756708950046) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 7600959361861928157208) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307415701) (lf 9150593980134220103758) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023667) (lf 1153022670682914852) (lf 2023667) (lf 2023667))) (node (node (lf 1026915284114751620) (lf 15033720928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325111) (lf 9150359772062875484200) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 104462731952136) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 8707691961886615994416) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1153022671622438962) (lf 1597573)) (node (lf 31339370061863) (lf 900827140340645946) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441922744) (lf 7527172394363048755240) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3490121) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 7600833256674315042832) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 918839882200645678) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 17181081620) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 8264979114614571089974) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 15570108476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 837761900606865448) (lf 1269787) (lf 1269787)) (node (lf 1116994424628641944) (lf 94568603549726) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1728663) (lf 15570985064) (lf 1728663) (lf 1728663)) (node (lf 136905641107641) (lf 1153014974235623462) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1062953972912341052) (lf 4630814725)) (node (lf 97318121824421) (lf 1117002671837872200) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 112161729380396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1062924286098374664) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 109960827043856) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 1117015860944044078) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 96768163708966) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 918841536031588368) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 1080947480969199640) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178595473) (lf 8855355991966666555450) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464106941382832) (lf 129757942218856) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 1597486) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 102265185058846) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 950367285326413872) (lf 15101272277) (lf 15101272277)) (node (lf 17249001711) (lf 7674638261661448142890) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 8707908145663846449220) (lf 4764852231)) (node (lf 101716705222793) (lf 6346364587667236257808) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 8855355984270085161004) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 97866064740366) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 26941189333009) (lf 7600923328666862616592) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806735) (lf 131953878499386) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 127554758180906) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080563207) (lf 878307490654584856) (lf 2080563207) (lf 2080563207)) (node (lf 105015642841239) (lf 7600878297068635340824) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609772716176) (lf 9150503904843137646664) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114405) (lf 8560054952304818077732) (lf 16712114405) (lf 16712114405))) (node (node (lf 1368227) (lf 13422362659) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 7527109338470707314718) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 140751650029648) (lf 680011) (lf 680011)) (node (lf 17248952513) (lf 8560226092389193351210) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 7379409277394614468624) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 837769590141796398) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 7674638246268285353998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955783) (lf 3482023) (lf 113810124955783) (lf 113810124955783)) (node (lf 91882494582086001678942224) (lf 711652307095502872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071970524325265550) (lf 116561923440716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946225) (lf 101167015591986) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560988180) (lf 13087522846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023593) (lf 9150485864056349065240) (lf 66524816023593) (lf 66524816023593)) (node (lf 972894631594852500) (lf 14161133582) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 1071946878650122276) (lf 16577781943) (lf 16577781943))) (node (node (lf 88858040197222780681601030) (lf 16107462768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 1008898681950552104) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 1044931877553012784) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 936849882932019256) (lf 1597575)) (node (lf 57728185999399) (lf 1116994973108994106) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8560054936911655288840) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 819734300642885648) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 1080969471201902638) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 91270471270436) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559503) (lf 878288798419763216) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213631667) (lf 7600833261072361553944) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843385361) (lf 8265060179407863906358) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 2097212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644179) (lf 11543085091) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399027) (lf 7600833264370896437278) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108004269683425430) (lf 2097235) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445854497302812360888) (lf 8560081975002093977638) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 140750642249788) (lf 13221568645)) (node (lf 101716705222823) (lf 1008918479804039244) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 131952938975276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 8707718961494147710984) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021451) (lf 3539287) (lf 11611021451) (lf 11611021451)) (node (lf 61026049810471) (lf 123154966773776) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 112162400469046) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129722466349) (lf 114360350015526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039678052057092) (lf 1080971122617221136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104703966975552176150) (lf 105563317338136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 9150539925943575281722) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 130857722298476) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777367054) (lf 109964249595950) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816283967642) (lf 113260301500446) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272265) (lf 1071972721602969648) (lf 15101272265) (lf 15101272265)) (node (lf 17181884606) (lf 7231952432688632627242) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 1153049061915164752) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 6862873421732043227152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 9150539918246993887276) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 114358739402766) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688721) (lf 7600959357463881646096) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929432590) (lf 113262583201856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856897071) (lf 17181261866) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 7379535382582227583000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 9150539933640156676168) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 10773348923201055662114) (lf 13690830883) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 34638307647519) (lf 8265006123018195828766) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 7674485120582419595272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249018049) (lf 8707908131370195288106) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 756683905322778640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 1008906378532012078) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 882783596854083598) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927828394321764490) (lf 3277173) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751766673) (lf 7526983234382605828120) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434573) (lf 116562057658446) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 127555295051826) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 878304192522305566) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 9150503878454858579992) (lf 106115288719513) (lf 106115288719513)) (node (lf 974937) (lf 14161330214) (lf 974937) (lf 974937)) (node (lf 13872496543863466164312) (lf 8560172045895129923620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100616656707719) (lf 16644595832) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222010417) (lf 109962437656616) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589619408) (lf 6272631650169745866760) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178761) (lf 7674728336952530599984) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 8707908134668730171440) (lf 90117)) (node (lf 8486322021408760414342) (lf 918834390481076278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187618913452080) (lf 131952670539816) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3162439) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350187) (lf 8855193839290336739344) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668971721) (lf 918836583665713198) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915945) (lf 8560226076996030562318) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030800529) (lf 92369177608216) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192783) (lf 131955623329876) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 127555697705016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119309428007049) (lf 954870333990141982) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288604825) (lf 8855392002071987912728) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038938879508502) (lf 14161477688) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496542763149099064) (lf 8781695104366632828964) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3522841) (lf 8781505964177399201848) (lf 1597587)) (node (lf 31338833158153) (lf 918844288233209928) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 927836086473179180) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1153018270757289992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 15906250925) (lf 927820693310390288) (lf 15906250925) (lf 15906250925)) (node (lf 15772262603) (lf 927853678659469358) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 104464611000356) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 13087408144) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 837753097467314200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595533) (lf 8265006138411358617658) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 114362363281476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 837764099630121004) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487963) (lf 837756396002197534) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385241) (lf 950373881590972452) (lf 5973385241) (lf 5973385241)) (node (lf 8255266875) (lf 8707691956389057855526) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1062977062656868412) (lf 13221666949)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9150404810258172526636) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707800026287440527368) (lf 15906676933) (lf 15906676933))) (node (node (lf 1417361) (lf 3408225) (lf 1417361) (lf 1417361)) (node (lf 91277957943850287122169870) (lf 8855256889685120040976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 136351656640566) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 96768432144426) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235077) (lf 10200834072) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 123155503644696) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178546321) (lf 8265060184905422045248) (lf 132505178546321) (lf 132505178546321)) (node (lf 66528306159701) (lf 6789149506826970382372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 104464276177038) (lf 136352529055790) (lf 104464276177038) (lf 104464276177038)) (node (lf 173727132655660) (lf 6863008537417445982238) (lf 173727132655660) (lf 173727132655660)) (node (lf 16711884953) (lf 116011630624828) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 1044928579018129450) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 6198817656675055681552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 13422362670) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 17181032462) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723237347941498886) (lf 3162479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446957) (lf 8265060158517142978576) (lf 62126769446957) (lf 62126769446957)) (node (lf 113813078204559) (lf 112163608428616) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 107763951239216) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282224791) (lf 1116982327987077144) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 7527136356769936703512) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 9150593979034708475980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2040055) (lf 7010591500505180471332) (lf 2040055) (lf 2040055))) (node (node (lf 1026915284316102818) (lf 13826023502) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575607) (lf 9150503881753393463326) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 97865662087176) (lf 6510321741) (lf 6510321741)) (node (lf 141303956119745) (lf 7010591507102250238000) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1153051258790969392) (lf 1138821)) (node (lf 31338833174565) (lf 1116999922186387510) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197695665) (lf 8264961092519480180776) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 747672308961034248) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454789) (lf 3408201) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 6862963493724590800912) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 1080966172666970158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 96766955749396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023082331250702) (lf 3539321) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1080961228892078224) (lf 8855193843688383250456) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843418185) (lf 136355548954736) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 12751192124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822186296669536392) (lf 11274616867) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495894168) (lf 92369580261406) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 12751462462) (lf 1777815) (lf 1777815)) (node (lf 136905775456441) (lf 6494019617145101828134) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 57728186064937) (lf 1008916280780783688) (lf 57728186064937) (lf 57728186064937)) (node (lf 55531042086981) (lf 102266124582956) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 882780298319200264) (lf 7047258149) (lf 7047258149))) (node (node (lf 1663115) (lf 3473749) (lf 1663115) (lf 1663115)) (node (lf 61026184060971) (lf 100065222246416) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772246155) (lf 1008922871206674478) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 130852890460196) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403111059) (lf 878307490117713936) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 927825091356901400) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858284177) (lf 8855337977568157040698) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419117745) (lf 130855843250256) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 376867) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 1008893184392413214) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901705) (lf 936842186552115242) (lf 8120901705) (lf 8120901705)) (node (lf 2097388) (lf 8781587019075087368230) (lf 2097388) (lf 2097388)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 8781587032269226901566) (lf 2617319431)) (node (lf 101716168319113) (lf 1080987068958376032) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 7600959372857044434988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 91268994875406) (lf 15369543845) (lf 15369543845))) (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (node (lf 26941189365777) (lf 8855274904083629555728) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062963875027697860) (lf 113262180548666) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 104465013653546) (lf 16175177933) (lf 16175177933))) (node (node (lf 2080579607) (lf 819744752580083736) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 7084369463003828371480) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 7822338331533634011208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114419) (lf 1153012775078117412) (lf 16712114419) (lf 16712114419))) (node (node (lf 352291) (lf 13087752250) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 9150404802561591132190) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 17181597756) (lf 1007709) (lf 1007709)) (node (lf 17249018081) (lf 8560172049193664806954) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532267570048622626) (lf 6715326490739862650896) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877768) (lf 15033172014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 765690006005432334) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431687) (lf 3408241) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695639569) (lf 8855391997673941401616) (lf 62125695639569) (lf 62125695639569)) (node (lf 936862535504150670) (lf 131954818023496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 130853695766576) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 878296495940796446) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 7822320290746845429784) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704738771093) (lf 14161084424) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 855774093315112996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 11274666024) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 107761266884616) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 855780690384879664) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 1153035865762168882) (lf 1138823)) (node (lf 26940786663433) (lf 954870335869190202) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922736) (lf 7600959370658021179432) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990887) (lf 765686707470549000) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3375437) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 8855211853688846254096) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 927847081589604398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 792714902304587796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456911) (lf 3383707) (lf 11879456911) (lf 11879456911)) (node (lf 11289668611578869858322) (lf 6862963498122637312024) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843418129) (lf 8855274924974350483510) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 15838576700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080595987) (lf 954870334661230632) (lf 2080595987) (lf 2080595987)) (node (lf 9150449853405433495704) (lf 6715389548831227346974) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2023623) (lf 15839420524) (lf 2023623) (lf 2023623)) (node (lf 141303956185273) (lf 6567833615037838524454) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1122437) (lf 3195173) (lf 1098982770468175932) (lf 1122437)) (node (lf 101716168335525) (lf 927853686511222860) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 113261241024556) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1071931485487333384) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060943) (lf 112159850332176) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 102266795671606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 101166210285606) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 1008895936393117712) (lf 46730922074131) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 1116976278525034520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 9150503897146556252218) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818463007429755056) (lf 130857453863016) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960965571011592206) (lf 107214597963822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 104466155454634) (lf 105563719991326) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368585) (lf 950373882396278832) (lf 14564368585) (lf 14564368585)) (node (lf 17249001663) (lf 8560081977201117233194) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 1153049061109858372) (lf 4765048839)) (node (lf 128105521225897) (lf 684626311284719632) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 9150503889449974857772) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 101164599672846) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3178857) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695688745) (lf 8855301925681393827856) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 136351925076026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855504637150434525356) (lf 129753781469226) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 918823944382414872) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 7822239225953552613400) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 1153014974101405732) (lf 16712114389) (lf 16712114389))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 8264979101420431556638) (lf 34638576148527) (lf 34638576148527)) (node (lf 679963) (lf 140753059340392) (lf 679963) (lf 679963)) (node (lf 17248821441) (lf 8707800044979138199594) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 7526983229984559317008) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 864791188308672558) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1153018271159943182) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 711647915559436422) (lf 3506545) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766697) (lf 86871619387416) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 11945869362) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054252196339615170568) (lf 819744752982736926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 7822338305145354944536) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098997070630109332) (lf 950356288330924052) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 140748494700580) (lf 2039929) (lf 2039929))) (node (node (lf 88859811084653856798556166) (lf 16107044931) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356260921) (lf 100066832859176) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457348696) (lf 134149546344456) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326211) (lf 1098975073886765104) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 140749836877880) (lf 1204363)) (node (lf 57727112241161) (lf 900827140743299136) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 8855355982071061905448) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 8707628889501600137224) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 837748699420803088) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 918844280247222318) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579047833768) (lf 93469494558756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879456905) (lf 878296495001272336) (lf 11879456905) (lf 11879456905)) (node (lf 133603213598867) (lf 8855211858086892765208) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192721) (lf 9150503894947532996662) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 114361960628286) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 34638710399019) (lf 8855211861385427648542) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 2097363) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1153018272770555942) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1220741) (lf 3326245) (lf 1044949469739221052) (lf 1220741)) (node (lf 97318121824393) (lf 1080976073842098252) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 136350985551916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 8781505937789120135176) (lf 16443580645) (lf 16443580645))) (node (node (lf 1417355) (lf 3359067) (lf 1417355) (lf 1417355)) (node (lf 34637770743823) (lf 131951059927056) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504260) (lf 113261912113206) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429734148749317144620) (lf 127554489745446) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268876947) (lf 1116999919636250640) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 109961363914776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 8855446063959214129210) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 17181802604) (lf 16443662515) (lf 16443662515))) (node (node (lf 86441664369572064459407374) (lf 112163272884270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855786745484361882) (lf 116558836432926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 1098994319367241776) (lf 16711950553) (lf 16711950553)) (node (lf 17181819070) (lf 7674674290458467172394) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 8781713142954398154832) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 7379382255796850196496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 9150666019036560490540) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 127552879132686) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 3195245) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416605737) (lf 8265042144118633463824) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967755) (lf 116561118134336) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 97868346441776) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282175639) (lf 1008895936929988632) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 7527109335172172431384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7674638258362913259556) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691405495) (lf 7527172388865490616350) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667)) (node (lf 17248952545) (lf 1153049059365027882) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 92368640737296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 1080963973643681838) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 936826793187835918) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927828394321764486) (lf 3309941) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607917) (lf 8264852997332330070040) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523155985) (lf 123159127523406) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695729) (lf 17181327410) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462613) (lf 878307491057238046) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 8265069170114444247064) (lf 136902151184567) (lf 136902151184567)) (node (lf 729111) (lf 11409186858) (lf 729111) (lf 729111)) (node (lf 13872496543863466164280) (lf 8707745998485074772004) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005875314855) (lf 837769597188259894) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 112161460944936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101264080) (lf 6493992579054663139336) (lf 15101264080) (lf 15101264080)) (node (lf 3211529) (lf 8560226095687728234544) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 8781695110963702595632) (lf 90119)) (node (lf 1035927981061849222) (lf 954870335600754742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 136350717116456) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3211591) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 774698303832293392) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311039013001) (lf 927843783054671918) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108608430249) (lf 1153035863346249742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607889) (lf 7084306412609045069848) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412305) (lf 136353669906516) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488242360368) (lf 129754720993336) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 828746454143238280) (lf 1008913529518686238) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184553) (lf 9150539907251877609496) (lf 136902151184553) (lf 136902151184553)) (node (lf 1777875) (lf 1728572) (lf 1777875) (lf 1777875)) (node (lf 136905775554793) (lf 1153049058962374692) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 8560226100085774745656) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 927851487487967304) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 1080958476085477420) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 828737102253850632) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171595) (lf 3244369) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 1008885487811018768) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 1008918473160097838) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 114360215797796) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 864774695634190360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 7527172404258653405242) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 17181474884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 918828892922937388) (lf 10671579275) (lf 10671579275)) (node (lf 67624059232307) (lf 864777994169073694) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288969) (lf 1062965521542905892) (lf 6510288969) (lf 6510288969)) (node (lf 17248985325) (lf 882796790993616934) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 140753058463804) (lf 13221798021)) (node (lf 101716705222821) (lf 1080980469741125716) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 7379535393577343860780) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679505) (lf 3440993) (lf 1679505) (lf 1679505)) (node (lf 91277957943850287122137102) (lf 7379535378184181071888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432133) (lf 105565599039546) (lf 14027432133) (lf 14027432133)) (node (lf 15906726093) (lf 97867943788586) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295408773) (lf 10939990040) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 131951596797976) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353681) (lf 8855355995265201438784) (lf 132506252353681) (lf 132506252353681)) (node (lf 66528306045013) (lf 747687702123823140) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 855771350710796430) (lf 12215148598) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 116012436029500) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2105569) (lf 1071950177185005610) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 6346391609265000529936) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 13690830894) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674584203072756809742) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 3285391) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 8855355968876922372112) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405532717199) (lf 113263120072776) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 114361021104176) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159239) (lf 1116999920173121560) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 7822284261949826400280) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 8855392031758801862734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 7674674287159932289060) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412490009117514285188) (lf 14228414548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 9150593953745941037086) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 101164197019656) (lf 6241820749) (lf 6241820749)) (node (lf 141303419248833) (lf 7674674293757002055728) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 1153052358302613552) (lf 1204357)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624272048) (lf 8264979106917989695528) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3424585) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350181) (lf 7379472327789397770256) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 1116994970222805038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 101165002326036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 774702701878804504) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535388905489) (lf 7084387493895012302902) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 13153894460) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667656) (lf 11275624488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1116998273120780456) (lf 6862945487022662680606) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728711) (lf 14161576004) (lf 1728711) (lf 1728711)) (node (lf 141303956283625) (lf 6789167522324991524902) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 1153049060304551992) (lf 2483200005)) (node (lf 57727649128457) (lf 1080973874818842696) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412128261) (lf 105564659515436) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 936823494652952584) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 102264245534736) (lf 26941189316623) (lf 26941189316623)) (node (lf 8634004080183119200394) (lf 1080980466318344238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 17181212708) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 900827137522073616) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 954846689523777560) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353743) (lf 9150485882748046737466) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014896) (lf 134154378182736) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269909) (lf 1335342) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 1116979577059917854) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 116010288382000) (lf 5973286937) (lf 5973286937)) (node (lf 1999084) (lf 1153049059096592422) (lf 1999084) (lf 1999084)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 128105521160357) (lf 1117015865977405536) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 8855337969871575646252) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 93468018163726) (lf 1892455) (lf 1892455))) (node (node (lf 1679533) (lf 3539297) (lf 1679533) (lf 1679533)) (node (lf 62125695688749) (lf 9150422809263519252496) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 116560715481146) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 107763548586026) (lf 16175177901) (lf 16175177901))) (node (node (lf 3691192343) (lf 878301993096364056) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609906966672) (lf 8265060189303468556360) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905641320661) (lf 7231889378995314442276) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 7084387480700872769566) (lf 35738356211759) (lf 35738356211759)) (node (lf 761883) (lf 950373883335802942) (lf 761883) (lf 761883)) (node (lf 17249018049) (lf 8707746001783609655338) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884478223274941366282) (lf 6862900443329807499280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 16107044910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 7674611224670521081870) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124972175) (lf 3441009) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446929) (lf 8855446040869469945872) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071971074416656526) (lf 136352864600136) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946281) (lf 134152230699056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 107212987285534) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 8265042148516679974936) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470204565) (lf 950356287525617672) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 936838887815741476) (lf 2023655) (lf 2023655))) (node (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 819747494782418984) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 882802288551755824) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1153049059901898802) (lf 1204359)) (node (lf 57727649128487) (lf 1008908582051905594) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441873584) (lf 8265042157312772997160) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892547) (lf 7231889363602151653384) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3391821) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 9150359758868735950864) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 954868679756480558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 7010591491709087449108) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940559) (lf 878285499884830736) (lf 14026940559) (lf 14026940559)) (node (lf 11289920815357025861650) (lf 7379472332187444281368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 9150422830154240180278) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 15972810812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595979) (lf 1008913530189774888) (lf 2080595979) (lf 2080595979)) (node (lf 1116998273120665752) (lf 7379472335485979164702) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1630359) (lf 15973638254) (lf 1630359) (lf 1630359)) (node (lf 136904835801273) (lf 792724797909237798) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 936856480001851452) (lf 10000343173)) (node (lf 92919941079177) (lf 954875282128011340) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 116559775957036) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 140746615652360) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3473751) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743847) (lf 113259361976336) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458500) (lf 105565330604086) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1071986469458493610) (lf 11140562982) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46730922074117) (lf 1008913528579162128) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855654) (lf 100065759117336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579145) (lf 8265096210403906191418) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 134155988795496) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 102265520603182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 104466155454618) (lf 109961766567966) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885013) (lf 1044951123838697520) (lf 16711885013) (lf 16711885013)) (node (lf 17248936127) (lf 1153018273038991402) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 8707908152260916215888) (lf 9597689991)) (node (lf 128104984289417) (lf 83572547584016) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 8855364991469339918380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 9529950222) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 3211625) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622097) (lf 9150449830861283524624) (lf 35737416622097) (lf 35737416622097)) (node (lf 100948774286038799349235726) (lf 109964048269376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 130853293113386) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 918841536568459288) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 8855256894083166552088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 8855365006862502707272) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 6789194542823244169252) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 9150422816960100646942) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 78074452492296) (lf 614427) (lf 614427)) (node (lf 17249018097) (lf 8781587021274110623786) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 837764100167843978) (lf 8264852992934283558928) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035271) (lf 900819985864507438) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 7010591488410552565774) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600770206283894702214) (lf 3539313) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390276241) (lf 6862900447727854010392) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523156041) (lf 131955086458956) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 104465550524466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988168) (lf 878301993499017246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279021593) (lf 8265060162915189489688) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098995421161226388) (lf 116008409333780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440295481) (lf 8707718976887310499876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120682653817520134) (lf 16107724912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 102265856147496) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348688) (lf 17180983304) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 140749300006960) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 7674701319752812838968) (lf 1335435)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 6789194527430081380360) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 864770297587679248) (lf 15906218155) (lf 15906218155)) (node (lf 7181295691) (lf 1008916274136809518) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052578913616040) (lf 96768029491236) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14026940553) (lf 89619861717008) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 9150359763266782461976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553901283135817486237712) (lf 8265069186607118663734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856721) (lf 127556100358206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 34638710399003) (lf 9150359766565317345310) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288981) (lf 2097247) (lf 6510288981) (lf 6510288981)) (node (lf 9187586568371679461560) (lf 828753594928267302) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1351813) (lf 3162407) (lf 1062963868517138492) (lf 1351813)) (node (lf 128104984289447) (lf 1117004868713644108) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 6863008545114027376684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 1679499) (lf 3391835) (lf 1679499) (lf 1679499)) (node (lf 61026049810447) (lf 136349106503696) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432139) (lf 116560447045686) (lf 14027432139) (lf 14027432139)) (node (lf 110016382146554406048989228) (lf 129753513033766) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 878288798956634136) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091763) (lf 112160387203096) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579089) (lf 7527172407557188288576) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880243) (lf 17181818990) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421510402190) (lf 116561319460910) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738222026797) (lf 123155906297886) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 140751649767472) (lf 15101272217) (lf 15101272217)) (node (lf 140753999085758) (lf 1153022671085568042) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 8781713156148537688168) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 7526956208386795044880) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 12214255662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 129751902421006) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750411) (lf 3244397) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055115281) (lf 8855337954478412857360) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858300559) (lf 123158187999296) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 101166881374256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 8264979098121896673304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 8265069198701746569292) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 8560081973902582349860) (lf 7986896951) (lf 7986896951))) (node (node (lf 10773348921001831055364) (lf 13690830915) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691405471) (lf 9150485867354883948574) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131)) (node (lf 17248952513) (lf 8781713122063677227050) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 7084306408210998558736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 1116992771199516718) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 140747018305550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030833297) (lf 8855148807692109463576) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412361) (lf 131955220676686) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 12348522552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094462601) (lf 900827138461597726) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 8855364980474223640600) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 14161362986) (lf 974919) (lf 974919)) (node (lf 13872496543863466033208) (lf 8560226089090658467876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 819747502366670982) (lf 878304194132918326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702584) (lf 113260972589096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17181712600) (lf 6789140484234552836104) (lf 17181712600) (lf 17181712600)) (node (lf 3293449) (lf 8707800048277673082928) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 1153049059767681072) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1008906383028650038) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 7084369471799921393704) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111943) (lf 3293511) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538124898341) (lf 94567664025616) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035209) (lf 954865381221548078) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 1153049057485979662) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446778294416) (lf 7379454317788934766616) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62127843434513) (lf 131956428636256) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 130854232637496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972861642219094152) (lf 1080971123556745246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136902151184537) (lf 8855446045267516456984) (lf 136902151184537) (lf 136902151184537)) (node (lf 1777863) (lf 12751364158) (lf 1777863) (lf 1777863)) (node (lf 136905775554745) (lf 8781713118765142343716) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 57727112224777) (lf 954873083104755784) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 1116987273641312300) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349))) (node (node (lf 1269899) (lf 3375445) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1080943082922688528) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772278987) (lf 1117004865827602478) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 127554355527716) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 900803493190025240) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 7600959380553625829434) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314385) (lf 127557308317776) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 1116987276527599660) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 900806791724908574) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 140751649669156) (lf 8120967257) (lf 8120967257)) (node (lf 17181868268) (lf 936839987327369254) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1071986461069115452) (lf 1105927)) (node (lf 97318121808009) (lf 1080980471888609364) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912860231) (lf 8855274919476792344620) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 1153049057083326472) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758734481) (lf 3473761) (lf 13758734481) (lf 13758734481)) (node (lf 1450033) (lf 7527109330774125920272) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 109963645616186) (lf 15906513101) (lf 15906513101)) (node (lf 15906726061) (lf 101166478721066) (lf 15906726061) (lf 15906726061))) (node (node (lf 954846693886673028) (lf 10201096216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 136349643374616) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966728) (lf 9150593972437638709312) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1675403390463279188) (lf 7674593222366639472676) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 7527091324072197799966) (lf 35738356244535) (lf 35738356244535)) (node (lf 761939) (lf 129756532932668) (lf 761939) (lf 761939)) (node (lf 2105537) (lf 140748897353770) (lf 2105537) (lf 2105537)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 711647909048991760) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877828) (lf 13825065006) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8560027918612425900046) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 3342703) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416572945) (lf 8265069165716397735952) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532684431) (lf 116561655005256) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 127555160834096) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 878294296917508126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023607) (lf 7527172385566955733016) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771141) (lf 8855446074954330406990) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 8560118002699601379364) (lf 16712130743) (lf 16712130743))) (node (node (lf 1026913085091496068) (lf 14228676692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015911309471) (lf 94569274638376) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 9127297032) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 8560118009296671146032) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7674674294856513683506) (lf 1335429)) (node (lf 57727112241189) (lf 900822190994817082) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 8855301938875533361192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3457353) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416805) (lf 7527046280379342618640) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 900825483422728238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 9932603412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225023082331250696) (lf 3219847) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1080969475564830864) (lf 94568200896536) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62128917192781) (lf 7379535399074901999670) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 13959299132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850651272) (lf 878301994170105896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1116998273120780440) (lf 774706000413687838) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2023635) (lf 14161674320) (lf 2023635) (lf 2023635)) (node (lf 141303956283577) (lf 765703200144965670) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 882809985133166652) (lf 4630683653)) (node (lf 57728185999369) (lf 1117002669690388552) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 109962706092076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1044909887320457224) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 105562780467216) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1080987063388209198) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 918823943845543952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1008889885857529880) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573265) (lf 8265060181606887161914) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107209818288) (lf 17181573200) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261716) (lf 548910) (lf 1261716) (lf 1261716)) (node (lf 105015911276715) (lf 100066161770526) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 950363986791481392) (lf 8120901657) (lf 8120901657)) (node (lf 17181868268) (lf 7231916403891613597738) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 8707800059272789360708) (lf 2617368583)) (node (lf 128104447385737) (lf 1117024662070427760) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 9150485875051465343020) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 96766553096206) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648376964) (lf 3195235) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 35737416622121) (lf 7527136352371890192400) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806791) (lf 123157785346106) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676909) (lf 114360618450986) (lf 15906676909) (lf 15906676909))) (node (node (lf 2080563219) (lf 878304192119652376) (lf 2080563219) (lf 2080563219)) (node (lf 105015642841255) (lf 7527091320773662916632) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906933904) (lf 8855355999663247949896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662549) (lf 7674611236765148987428) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351843) (lf 13087801408) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 7379535385880762466334) (lf 35738356211743) (lf 35738356211743)) (node (lf 778315) (lf 140750642372676) (lf 778315) (lf 778315)) (node (lf 17248952545) (lf 1153029268155433002) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 7084261372214724771856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614661) (lf 16643981358) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 792711603769704462) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3457393) (lf 113810124955787) (lf 113810124955787)) (node (lf 91882494649641645491191848) (lf 6346391613663047041048) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1071971074416623758) (lf 113263388508236) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856946257) (lf 17181311024) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 10940039198) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 8855337958876459368472) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098997070630109380) (lf 140751649439752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023607) (lf 1044925280483246116) (lf 2023607) (lf 2023607))) (node (node (lf 56628540203047) (lf 16107044899) (lf 56628540203047) (lf 56628540203047)) (node (lf 864796144299327646) (lf 837761893560336424) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 936845484885508144) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 855785088431390776) (lf 1335431)) (node (lf 31338833174537) (lf 1008913531397734458) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 8855337967672552390696) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 7674611221371986198536) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 3457357) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 9664053264) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 1008911876090232878) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 855765297222090772) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015049) (lf 734173610343907344) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816619585683) (lf 7527046284777389129752) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 16375513148) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3959676955) (lf 107213926809644) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 16376291444) (lf 2023575) (lf 2023575)) (node (lf 9445854497302812360920) (lf 7674638259462424887334) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 1044942872669356092) (lf 11074084997)) (node (lf 128104447402149) (lf 954875284275494988) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 123156845821996) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8560145008904202862600) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187979) (lf 3490135) (lf 1187979) (lf 1187979)) (node (lf 25841409253391) (lf 116557896908816) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 109963377180726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 104464745218086) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 1080953530431176720) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 102264782405656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 8855392020763685584954) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679219) (lf 17181769832) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399822) (lf 107215269134382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 104466155389082) (lf 112160789856286) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564368537) (lf 1062965522348212272) (lf 14564368537) (lf 14564368537)) (node (lf 17181884654) (lf 7010591503803715354666) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 8781695128555888640080) (lf 10134560903)) (node (lf 128105521160329) (lf 6715299469142098378768) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8855392013067104190508) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 104463134605326) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446959) (lf 7527172381168909221904) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929839) (lf 134151828045866) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671562903) (lf 927848735823216664) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 9150404799263056248856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 8265096218100487585864) (lf 1728707) (lf 1728707)) (node (lf 1117027414004498644) (lf 792723698397610020) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10773096719422698307588) (lf 13423370312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638576082975) (lf 7600923336363444011038) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007643) (lf 639585917903945736) (lf 1007643) (lf 1007643)) (node (lf 17249018081) (lf 1153035865225297962) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 8855148803294062952464) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 918834384642424878) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 1153022669206519822) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927820697673220230) (lf 3195253) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833321) (lf 7379409281792660979736) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412365) (lf 136353133035596) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 114361155321906) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573028832560971784) (lf 837759151492251678) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 8855355973274968883224) (lf 106115288719529) (lf 106115288719529)) (node (lf 729159) (lf 14161313828) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 7674728330355460833316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952352403462) (lf 16644333688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356228145) (lf 105564391079976) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3473689) (lf 8560145035292481929272) (lf 1597579)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 11543101484) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 792708305234821128) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3457359) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 900799095143514128) (lf 11879686309) (lf 11879686309)) (node (lf 5302214667) (lf 1080973869248479278) (lf 5302214667) (lf 5302214667)) (node (lf 1925227) (lf 101166076067876) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 107212047761424) (lf 14027202705) (lf 14027202705)) (node (lf 1089973376620322978) (lf 10200924184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 9150593966940080570422) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 130854635290686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 67624193466427) (lf 10603577374) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973385289) (lf 950356289404665892) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 7010591501604692099110) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1613957) (lf 3211559) (lf 1071971067906097212) (lf 1613957)) (node (lf 101716168335497) (lf 1008919579315667022) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 7527091331768779194412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187973) (lf 3318163) (lf 1187973) (lf 1187973)) (node (lf 61026049777679) (lf 6863008529720864587792) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 123157516910646) (lf 13758980293) (lf 13758980293)) (node (lf 13429720636300764741676) (lf 130853024677926) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268876933) (lf 878296495538143256) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 113259898847256) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 7600959383852160712768) (lf 132506252353737) (lf 132506252353737)) (node (lf 1108019665060905138) (lf 17181868148) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 104464276209814) (lf 123156241842222) (lf 104464276209814) (lf 104464276209814)) (node (lf 1423172670715281452) (lf 131951999451166) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711885001) (lf 950373882530496562) (lf 16711885001) (lf 16711885001)) (node (lf 16510730430) (lf 882798990016872490) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 8264825971336519286800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 12482723886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 130851414065166) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3260781) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695672361) (lf 9150485859658302554128) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967751) (lf 131954281152576) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 11811651632) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 1080953530968047640) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8855274908481676066840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 8855365009061525962828) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 1153018272636338212) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348923200854310916) (lf 13691805772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575611) (lf 7600977379558972555294) (lf 12953575611) (lf 12953575611)) (node (lf 14094516378) (lf 93467615510536) (lf 14094516378) (lf 14094516378)) (node (lf 17248821441) (lf 1153051258388316202) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92918464454791) (lf 3293509) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 7527028265980833103888) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 864793387331960878) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 7674701296663068655630) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 9150296712871999160344) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843434569) (lf 136353267253326) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 104465953177656) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 918823944785068062) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297257) (lf 9150512885654113337368) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 14161412144) (lf 581655) (lf 581655)) (node (lf 113643491687329514818043960) (lf 8707800041680603316260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1035927981128999074) (lf 864791194952532022) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 116559507521576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17181712592) (lf 738665109706276872) (lf 17181712592) (lf 17181712592)) (node (lf 3326217) (lf 8781587024572645507120) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p30217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470e0538024a383156c2aa8146a37f01f405b9164a37b14c4277416f80e205ba8ddc597230f0f7484048c990d221c448988cb104a23248c381b4905f21d441751b98a7617ea42dc90510b546de0b891b5918a2076482881ca3671d943b08622a36321a443889131196209446481b50b9a17ca8d7c6e309d146b61f287b8a35705341ea91a6a2f3179c0cb85f11182244c0a583d722f146a61f29070a2f745ec41251a78b52179c0cb918d0369469627086e88e7f156439f51738bce14242f8482d905a45cc1ff51a387d61efa8d0c5550ae5467e219856ea33b054c454519b9dfe0fe4770519980d205d28cbc16320e146560988170a32715542b75191919623228c7c1290639463684a8170a317052c45440a188a2166204fc09f001202828c4c3650801461e2bd85f2a30b19a41b0879ea3070b5c20051818f921d8c3a587510f6e45fe36f86e10c4545f62e18188a2f7244c4605179904a06d21f0c3e102c606fa8aac5c322a943060b090c0834b069407281bca2ef41cc1fe9175919245ce4658870a2e316fc345879e8fc716ec3f1516f8d961eaa8b6c131035d45ae0d39081076a05740b18320a2d305040d7516787ce058c8405165827e04ec01248a98bd60f2c0cb81b48fc71f8c2fe488b9152244444551638aa616742b29161a15241ca8afc8a91222206a8aec7630f9a0f7c3dc515b91522444413514d8b7645328acc1570311455e32c87b6a2ab056c0c4515381b204328a8c74b0ea2188a8a7c8cb105945363eb85fca29723244658908a29320944898868a28f056c3b7835883b700c40ed51458b6615c28a1c4330ae145061b985af02e920f605490e08ff301e441e890d0ff1199e33386650b31449e3b787b8a22707443339112a16f074485b834d0b32199c89350b783a207fc1c68765216d44fe30e861100b20802410c9091196208289ec6390d2944ee31d8694a27318e436951378d5a02a414e827a91f702cc2ef483591f620d289ac5bf0b3144ce3568276a203075488051318d4e0af4051826ca25f197c11e9106a25b01742cc486591ca21920fbc32b03ed44ae3b391298b7e1a443ce512780ca0802892c0af04f1448e0ea873b064121fe45f887e83bf071c0ef46038982177a25fc44f092509ae25f85de84d30a5c054827483ef0ad41cd826b04d2180c00281f6a2331bb488c512188a2009288fc4190abe10c288ec1d5002a0c8288dc1c70c6a076288cc6a10d750efe41a88fd10c60efa88bc5b30b3144560e3862b03bd444e0328202a16f199c2cc47a1808642da3ccc7990b121e82831c1ab03520092177c3f905dd1f9e3f380068fd31fa400348fb91fa218a47bc8f7121e2352220c41f09921102429c1cf20c5208e48688528fef05d43f8c7f7104504e63a381390fe223ea0f3c1cf0c7e079a888c645221f073c0f3510d80c21662885c41f08814426032859891f3239447c510780be0802882c1fd03fe004c308827ca20719240f1c1cf03c5440609490eca1ff243441e4841839e011432581e68fdb1fb442044e788420184273866108a943f635585de909f20f4486884ea1e708c40e790fd03ca181c30490f2a1fb002400582010c2209e287dc811027143e63568278a1ef06841da41e9839e07a240bc41f008a192c21e47f18fe2205a87ac1cf0c7e078a423c90d108d215641f890f10a943ce100801304f143c600a8451028e170424950ef8b6615ca43dc8fd10f543b639d8322a1d709140f0c1cf03c143a60e780450c96079246ec8dd21cf23f441a50e58c6200b40ef50e38d6602d413d50e18d6209e286fc5b10bf543760e5804f056e07ca86cc80521ab244c41240fb8c861e9a07cc0f9002603ea56ccad921b2435428584f515d12b6686e90d515ba13e456c50dda1ba353c27d8d54a1bb144c2838d4896970dac1ba8b4aa1b707540ce81a10645436628c850d0a02357a86bcabd168e01c467650d595c22b9427f8ad6a1a7012c32981f297d32fa43398c4ea1a31614867c19f219b02d42ef50cb8162177a864c4011206241443650c785060e84610488f91e2223a862c5b90a8217ea861cbb5178219bc5df50c181d242e234ec7270d371a74303869aa17f0bb416a8b30a17b08541048e02a17716ec3f085fca173066c0de502b8d621ba27f4cfe90dfe1bf48154fe99fce1be47f44495834a0092247c4950b0e123a85bc41f0ada191c22050b5839e192c0f450b38d5e177a858c4a70bbd42be2e0818aa15b06740cf8024a15717040c650a99186429e48888a8a14b126425a48a1839e074412f47f58fea2282850c5b90a4e42843da85f8a1471134250851f09d54286293909f889a13ba84ec5330bf1426e358827ca133184c30c86e90f7d425e0ba9095904a244c40c5093870242462e1818ca11f09d413c818f83421acc2ef4185831e162c0c2508d8c9e1a9c36e41a382ba068c0e2508b8c761a4a844c6110c0e421e062908581861b4a841c6c70d9e188a840c1a7037d41fe04b8490a0fb27e44fb8622a0f71d544e389c50c4541e62d7836d0ef941de1e7906ca0eb061c0c48091071941ce2f3859d0bc217ca838c19b037d41be5a38ce106ca330a836c153036941ae2f18511096941a62f3851b0b5217da833c5e30bce1444055c5a90bdd029e05380ab0bbd419630e860920c701040f4506182520c8282fc1c703b5) (ReplayFast.packedGroup 6 0x452c2fb52478afa119a911c66f0f05487e46285f6a36343548bcc8c10bed458e44688b50cde119c2be8780a2671b8c3db5119a4e61eda882c49909a543c62c9879c8ff7009c09980790fd31fa43fd50e5889a122a869c36924f942f601a80390ae142d602d859882bf057c01250998966134c44c8892a11f17a4942507ba48e494a464c5e7236107de2f388c88397072c0fb4b4b801243c2489c73d213124463a7907a921f074c847490d8b82499a482c5a922f1240e2f0916291fb00f485a48f18a52488a473c2db243d076e31b81da91cb074c88248e38c4a446246dc1d3226523661b88b4a91a3084c85e48cf8436434a465c1c721c906de2f581b683e307240f845f78bce17da18ac1cd06290c4e0e6831283e707240f9426d839609b2137c1cb04dd10be20c842e8863106421841d9838e076226ac5e909a915962a985648ac3154c2b045f58bce17d20ddc5eb037506ce2f581b2837317ac0dc44d98bd21362269c5e909a5135e2f484d683bb071c0ee41d7838e075a441c8cb11052036465880c9123232c44847eb91fa1faa45bc90f116d1fa648787e890f3243c43c4813921e204a419c90f106522fe48788da912f23c444b480b91e2202a444c905111122d64828902912b244445a4867922222522ecc9130bb1217e489885e9093244c42447f390ce1fca45ec86711cd22ee43388d89103219c4404887917e221a401c8bf10051ff645f87fc902b239440a444b921a112a3f3c90d0fcd22e648688e28c0b234430248b7919e18122ecc8bb0bb122d645e85d88b0722d42c148b39172160a444c8b30b05220e45b85828897220c2254887910e112a442c88508951fce444844a800f1fcc00347eb8fd6001a94bc65303eb07240fa45ef8bce17ba94ac153036b17ac0da52938b5217c62f385f0a33f16cc8cf41bf8336055c0df50798eb641e283bc5eb20ed49562e19254a39f1f6c8e75155870245528c7c1d5231d45162aa9144a263072c898512583a64492895c37f2255441e0e89106907b074c41e50ed83aa43b2948c6632055426e0e9909a8873107c21c443f883e10fa097c55b025d07960e781e484070744101420583a2081213ac1d304e908060e8820083ff07440ff41fd83a207f22bac5550ae915c62aa8570895b108c256443b883e10ea21ec41f08791156210845484fb074c13e427783a609da13dc1d304f509e60e9827886470754191432583aa0c92190c1d506410c760ea831c863f075418f506183aa4182849c15b2125222e2dc888aa4130f9c904520387c6480a89bc7690e7d44be0e99136a1e7074489750e383a6438a14ac29521e542762dc909ca51f02fc05b928d804a45940aa8186a517113c2cc5289804a4a1e0ae90b8a50b06cc2ea84d4a50711342958492a5031264259527f802a051a93ec14d015716a42f38175236a02aa93dc5a920e61fde3fb88cca34f052c8d352798d161e5a93bc3ed232d49d630986948adf15543aa856ea2af1db48ab52738eaa1d3c8bf5271835e051409e926ca4df1b048f1526d816e0092935c44d0b3111e623c85989b77157c6dd488b8a6617ea074c88b08cd039607280e9004949a60ab91ca8be7179c2f952678a86024c0c3859509250dae1b5875b0ef949962d7837500ea19d40ba88210f01498e29084caa4c317ac0a581b491df21b4437890511e2240c47787810e0a497e3ac86d50f6d497628a8704a4b704c48d052598af64912446c9051119495e3ed85fca4ab1d9c1c0879ea4a71b8c3db87bb0ede0fba928c36b249f1d6c3c0524d8d6e1eaa925c2d103da3ac2924c3ed224d491e37180ed0f6e164c8de45638aa6158a87cc5bd0bf930966128be6904b43e441251fb8bd647ea922c5eb080221a44368913120a209448181b5248716043c052418d52478a91fc6710cea313291ec70712062414476523b904a244c47f8780a47304c42b9c5b50ae548de3a98c34a46b1f04919c7630f3548c63e091fc8fdf001c45f87eea1c3074c870522f829605c2916c2091db948ae0498543024148a61178e06a44f0614912c18702b60e32836c5eb07b241b2911c44d235d48862ca8186915b223c40f4875919622b2407c875101d22664898898a43f0ba41738a92a1f3244c474417783a643e20b6c1770af605b290ec7db23ad486e40e886c8ae715542b9519f8aaa467a8a1c5552285486646688730805485e47888eea42b1b2c3d3456f886a15ba909c7c124231d8c3dc45738ea615ca612c2e9059e3092426c8751099483e4398400a41b0f2c0a583fd229222a21abc5af06ad482e8f8877ca413058c0d381c4a40f12842ef52058e061adc3d6435782e220843be435586aa165c1ab52038ede47fa900c14102b616dc0c451ff8f8e1ee28fec3e9224d47ee0da91f9a29210028fbc4e101f147d604990aaa3e71f948e751f1a14e24028f7c08900fa00928f6c7dd060a1052877c55521dd47ae2a984270ac147a601980ce90b3244c42c51e782c2479605280249163244c4588582a3c71da43b68622a3c31aa432086d2a3bf46a41f285970f7147768ba8400a3b71ea48ecc7410ef9475e29f85f98b7217e2439c87510e547568b68170a3a70e34784489f91e2227a8e8c07102e9473e2a285fea39b1f7c2fe51cb87d642028e4c7c50bf9471e2d591c58cde1e021f0c19b07c117be2d285150bdd)) (q (ReplayFast.packedGroup 6 0x1eac2638ce3167a2acc9cf8bb6a417109c9058560a2bf4ab43ef94150bfe4ecc3d587a9098e1d042d08aad166e331c66480710bca109c966915f0ac150261c29409282b47cc3ef80c3018a504e3d587a9282319043ab940f8c321b4aa06c19d281712b42ef54098816500c5dd87df2766339c2fe859b212e4ff420592ad07062adc6668b41273f01c49cf5097870a341484b94078fa617fa84bc7d3070a0e0c20593fd168e168c9568cd328060d849d9909723e614bca038cfea12f2f045a38aff21ae425c988540787060e1420593fd1a164ecc67692ad19a613cca018bc107aa065c57f8445280e4e5c06f8c6ea72f4e5c0dd54078db631baa02c19d035d4ff61c2837719860ddc9fe8cbca807066c0d753fd86ee4ff4a00c7df27654ff665b87df27fa4ffe3a087a8a7fb17fc27985a10f561adc2638cb9112f179421388969cc30404730518d82a6463494a53fb8cde2d129fcc4991132135a9fbc68f0a86123a9fac0c303d14fce0938166a7e3184c3ab527f801249fa9f7c04127db19240f453d598da33441338c3888174f541c293ed08164da69b591ff0f561ce49b453eda7aa1f1c2094b818b4e2e029f5c14b231a49829f4c04322152bfe0a9814d15fd2e062d085af17014f9e2f28564a7cb120c23a85988cbb197432d8598a7c717842b253e1a7b21eaa9cec63b27394f5601d93d4a7bf0a1c1468fb4906b07641e1c83507854f7616c8702a7b71b2c36680cea7b319149ed53d58706051c1bb93d5231e0e149ec53db854a07a29ecc4070f561ea43208757002a184c10293d7a25e101420383c5279e3b647778efb1d820e841548c5ea7ab0e0c0d0803b028e006c09483b50772101c9de87aaa7a746dc83353d1829a05c29e7cf0b080e3c629e6c4270ac54f2e3be93c9a29617c29e3c5af116a20743c0858102e11cf687b87b90e7a41829e2c73b20c14f0e3d593bd07714f060a58bcaa77f14b42ff53bd853a05da9ddc2730c454ee601d8146a76f05341ab53b58a7217fa9d9c5b90bf94ec62318f24a75f11342948492a75b146c2fa53ab879e054c46483fca753025c1be815b21554e9e21b814522894e968bd9384a7471b2c26553a18b7e1a2c245539fa59a4254988524187be49043d440079102001a9cec6390f5d4e6e1f29212a7330b640865397a5ce13629cac0a904f14e4e190801b001a033a9c8d36b0f8e1eac32081a107be1eec1db91ff0d52074c2c791e3271f108c2ef538da6ee17ca9c5c3c5081d4e268a59072a70f01cc08653858bc217c29c1d0d5262230aa9c0d17b20e54dfe038866f25b14df61ec937b81ae06e29bcd07326ef0f540cb88c121aa4a529bac5df076e4dce35980b504f14dc61eb81b6a6df00f40f446898d0a1a24311536da6d61f1c920c7ab0c8247fc92087baa6d71f1c3d453698c821d5a919c7cd24654d9e037837501554c3606c930d09ad4d9606c81b2a1a701bc8695363910220ea9b0c6e70dca188a9afc64308794d663db87b90daa0f149ac84d8a6bb11542cc535b8db61c0a44bc561112e12ea9a6c8b5111a22243c0846b02920d849a65359914620bc0db5357910624229aac0d71ce54d4e4849351a32217ca9a7c6cb0d9210f29a6c06903194d2e22684e8a693020c0ac8186a68f024c0c2526f8d9249ba9a2c4990bb14d0e2c48597030d4d06365853d0e654cfe01f843aa67b1114882533b8b861a341c4879ea67317842ce8509084e4b0299bc0eb00494cd633a9250a66742b40d7508f888a423a998c3e90f7d4cbe3b1879ea65b1adc383532ba2f617c2994c091030906960ab81a521824592993c7c1264b1d8c3db532386321cfa990c5870b2a062a343c6870c454c7e325910aa58b1094962531d9e4e3ae41078ea4a637165c0c65319913e231a98bc15703194c5627b9104a6271094248531187aa4c3e0cb9294a51b0564946530d8baa06ca985c44d0a994c2635486d2a60f1f1492450e588664392982d20b0ac94c0e01f843ca603207496a52ff81e242e297ec0a5019d4bee2dc85faa5ef111406c92f725a94be60b190b8a5ef223423552f58e821582979c57f02e94bc63b783ed0f7d4bbe0d092e4a5db015404d508f81b2423a975c0db1ce54ba63dc87b7078a1b540dc84d725cf227c41540a180ba0282972c7ab0f52177c32086ab0da54b8e2c0877ca5c319a424852df814e033a96ec08f086e123296dc5b10c0122fe45f88d4a5b34b34410924e806b00d404d52d7815e438296ac829113a423a969d2cd104241e2968c033019e004c04d525b8e82496a272d0b309ca12b2927c36d249d4b3e22684eaa59b05341b68174916f22dc46a52cb807210ea0afc16502bd4b262dd87e10c014b1e86a88c10be54b162b190a7118617ca44bc89711554b0e0f5825ca513430408a80b7017e4a22960c563214e230c2f840e98bca109c0748562a57f134c38087f58fea23ca95ec15d00494aee2d485f6a1e316fc34890f109214ae6334879ca56f191c21e51f1a3e2158295ac4a109d14ace2dd85faa563175426a52af8c56417a956c1a1035d42a62f890a90ac94aae3318204a55342cc37452a7874a1762952d0e703ad4a8e3f78604a543221c302529f8f8a449a94ec7c523f94a6e31e843ca533491c3bc52858cde11b293ec74120f1458e45a9163244610943a08574a4cf05d440e921ea4a7) (ReplayFast.packedGroup 6 0x18142d985a91052435440e88c102e24a4c09885e3228633da8f3c1b123cd4dfe9d385b30866450c05e813d004a021c228848ca5bb13cc288851b0a2e141467b8d0b19da33fc872c68f0b6643928f2d1e51181479e55e8bc1168e33b486b85ad02ea20648f2d0d50c0943ee0ea81d30766272279ec82b113e20a42f58f3c915b16bc337807102ea22b42364f3d81b2111444485d109a93c7e2d781709d47102c6c5c5b12399361ea0f9071033605140b091e5038127ae2d7937e889716bc22590788fe71094236444ba4b605c20f7c75b276d01460288c6a811f420c3d5405187062d0c1bb8cbf029a0e14684875b0b5e102c1b080511572023c3f98ce90b6627ac16c8d070d1e112c40c817102ea04c403481ef275e33ea0f7c0db078a3cf46c3885d06760abc75188a3105e07ba6c3d14f03dd27ae0478405287d1fce047805115720e0c5a18377197e05341c28d090b5e01c49668819089743540f7d37d2881023e0288ab907062d0c1bb8cbf029a0e14684875b0b5e1fcc6c38d8b011e33a403892cd1bd22064128823f04ae22c47708eb71e3a111415782ad08b633ec78f8e5709c23c6a047c7f300a22ae41c18b4306ee32fc1c28d090eb616bc4f689e908160d840f7941f011e41c49d391e6811f125472b81c3086e023c6828de904a6040477041ef88ae362c6c38ab9029a27ac2ae8bbd01ae4df472b882901f2207442d8889099a05c40ba833b066e014c092806d03de112c87d51db8a9e220c2a651bb89520092751c4d909ae111424c8ea29e7b13ec2808ea399e633a4441c5b322851fce1bb8cbf07a6333c1ec8bbd034e014455c838316860e1468485af13da27a42059417283e461c8dd81c10fa2162c2ca816123460ed41db916b1a0e02bc489937f004a138496e8ce880a30ddc65f89ed13d202fc8ed805107b203945de4051a3b63cf405f82ff07062d0c1bb8cbf029a0e14684875b0b5e27ac4f689e906c2081c0728ee11b0e362c5de943306763adc42e8233048208fc8a788831d463c746f481b900a200a431581dd0ca2117406f87f3107550ce15782ad1e3e395c0dc84e1105633ec44f9437093250ca8edc38316860ddc65f83851a121d6c2d78361080e0f945de83df199e4c4441488b523b53cf6a238f3d28830f945de4f3da88e510405f82ff070a34241bb8383168627b44f4840b1e7a048403f94309e7b0f1465f814d0eb60d8406881b91052216c19d82af05523cf2a25c6ab09593cf6052840707be3b6484d8f3ca88f02fc1bb8cbf13da27a40728bbd07b251041c18b4306ee32fc0a683851a121d6c2d78361288e05c440c90d510b206e4156833aa88f0d841c18b4306ee32fc1c28d090b5e1d6c17f9441288e512609892aca88f053466793111052207442d8175067601a415782a902423c7c7659445814a426aa21c5b30925510605f8377197e27b44f49441078a0f641e98bbd199e05748c391e70929510617f8ee1287f101c777543d88b622c2a1dc2ad1d7d50e63088692a86f13cc679853d0a6e341c67486db0cde111426c89d5113950d601d803f0ae150ce27984d709aa1b6c2228d070a8633a2072d41f01c9446693791188b07135444f8582a86342b493840e581ca1256a0f81c30382058424a541787a6505c667542fa0e2507c0cd858b02c207042b880a5007e00929ecc03d27b14de605280f68c0b4df4637449b89e60e1424d8ced09fa142467f8cf70dc6128427485930f6d126e27982ff070a4fdc347849b0e6633fc27b84c919ed14a616c8eee893714a43718730809b174424c849b116218140268886977716a42f94b81812a0482215c677117620ea205c38308562e041bb8b351686102c9568b3728062bcc9bc8b40970310ac205838506ee2eec9568b81035e067418e942f018a030c3e3936b28221eaaa17cd07199e2ae43e394210f561014635912f05b250b676d8edf27c30e847614b8186ee10ac5dd8cbf0816500c5de92ad199e34043ee93e1170217948b78cf2a7c3209c9884b8186c20e14205842b17760ddc65f83831a122e043ad92ad199e500c5de83010fba1ea43a083d51a02429c2b093e122de33cc2138ce90d1e4b0c4149310a71304842628543267d4e060d381c09a0b162c2ca84909777102c1c283771776330c68292ad2806334c9bc8bc0a52b4e0494a4bbb88160ddc9c48cbd26d61d04a168bbb20f223fc86a92ad26223332a16c40b28054e269c494298e824daa9c4d429271241e2a15cbb709ee2ee2961c14d103a216c0ba833b00d24b0aa14c40b070a0ddc956940319662ebc0cb9421078a4e04930542785fe104aa12c6190ead4fde04a93f6a8471f748b754218f8e4da29f0c03d27c149b605f926c82bb05748c3541f82ba41c2a0ec6d10f55506e33b941980f21ff446b5417a3761ee2a0ac4e10a99502624c84d6a7fb1b343d553c182a64df458f539f829a052c5d75357829a4f0295ec16125794a8629785fea35b1f4c2fe85892359457e9ab8780a12f16e42a0860093ab22d43c0453b8a7617fa4e8c069091910ae205838507060d84a0193fd212e1d6ca0485a122be4e7c2f285530fbe17fc9d984f30f561ea435b86410e82225c3ab8bb513aa274439a85eb02a60f5498888271052219c42d8889097612e419d80530cae10ac24c849b25414e7e8af85a128061f7ca0a85ff2766))) (q (q (ReplayFast.packedGroup 6 0x3a8c028849b08160e141bb836101ca07bc53480c509360e140728bc11d4601442d4803506c20ddc20581ef14d21cb446288b5249e19a44618867084a2edc2f1808b176a4e3404a9283177250ac852408b9d460144072849b176e178c1c28bc10b5200d40a6836106ee102c0f78a690e5a231445a924f0cd220744618867118221648d584250bce115c28490c3011604c40b9845d1162174425a408b902e0bfc1bb8385093646ac1b092ad17621f446e7833b03d60974045843d0c8604743994dcf87a62e7a396c49b1d46014420580c5176e1cb42f1917327191cb65db85e30be21424287942b176a1cb45df45698d1e4eba072c14d081600d420f8ea300a216a41c28361033603944fb9271157a4b742fb88c5103a4752072c40b006a15a40a6841f1d4601442d48361089623142f980e50bc6500c098814502e24dfc6e78ab313b6505a6e7d18d0ad703145584569833615a40d740e59d46014493e8035081641a483380e519d6338c3ee86cb280615b43d740e5881600d41b0918d19ea500c3ee856d0f5100d675180510936102c1c2837706c2039401a81ef978249045d7403588163a8c02880e5070a0ddc1b0819b1b9e07bc01a858b002a41c48c390b9080e0c7402f81af27ae15ac3d74dcf88163a8c02880e50b520ddc1b090e50bee231440e91a90b1605248ca8570806b066c2058ea300a2039407f85a9070a0e0c1b0814d03de162c2d99071080e10140d78eef026200d40b88df5103a041c90f41ef829a16a42b8919302621d040b881ef103a4b7490f40e58936102c2aa8dcf0ae2051409e80e514d2248449191a902c2470a072c40b1b9e464c3a08571028a3a8c02885a9093615541c2838306ee0bfc9db942701ca2ebc9f9907900fe01744848121232203142798bb727ff178c2f840e5833602dc06283e5038203b49c780e50c3a502a9dbc3770816126c9db8dcf23261d042b881451d4601442d48385284e41e4484919123524ffc5da80c527ee2edc5df94338bc6143c2f8542793f227dc5e09417a18250c26e7c49b08160e146e789f913ee2f049388abc9b9f0ddc205849b0b164edc6e791a914d1373e20585b30b163a8c02885a90936179c1c28361271a46a49ff88c5116a41e49278741218615d43e881311b9d4ffe0628bb70bc645ca6e7c75b029a22d440e924f02e6118c22e8dcf11114ede4e389c5175e49c4555538d8b662ed44e989d724e3066c8609270a6ff1d6c0a685a90bce206440e87f1118a242c2f985f7249e171ca1e535781e203bc01252c38202398a949c0d1029206f2872c4f30a36144428b8505198232e465b90e51975490693e9241176949f62d4851700e217dc8da92cca48305342d9918d08962edc4629066910f106c328888711ae19da003c007086122de45b8676a3cb07440e7825ca3b301042ba51ab97821d6c5d751438c2a186c3744d7b8c121ba23bfc08b007a0972396c68f012a4eba24dd1430f8e3a8c028849b0b4e1cb42f18d7b0be61dfc4625119a4e644643974d7b9d4601442f191430f8e126c2d38383128a2524920938d166d1cb620591430f8e126c751805107060d84396894512922cf4920916f166e2d143ad85a7262247144148b3b116a47648cf472da286126c3ad87c71d4601442d3840b06c21cb48e28d7b0efe20a446285f30b9a41b4632918d2722331a6bdd31110521dfe45a927d0f511cb675180510816450c0a9849b0eb61f1c1b0872d13ea27c467a924119a246ac988813110521dfc4418cea8eff169c1b0881d02ea22d44f889f52482179c3d587a90da21b143a0877f08ba4f5413b8d7b11111cb63e3916f0f8e47941808ea300a2102c24d91430eb6169c1b089db13be490466491ab07aa4c440988829116a1cb433493ff0efd1cb696188170e5a15d28f2c30108161a3c8f289db13be494e3d591190f51479629a86cb0e65450e3e3849b03623a8c028840b07060ddc1b08b35273e479465b9253228632e2396d11924e61cb2929c5e3138a271c9208cb30f521eac62e9119120a143c66051e7920a31728f2cea300a20e0c1bb8b3503624e7c3e3849b0b4e479465c91e7105223142f985f70b9a145c0da8aab078a509a8f3c38306ee2cd475180510b4e0d8440e817500e2031455551e59d4601441c18377166a06c49cf87c70936169c1b085e30a1217cc05588c1118a01c486a881d15563c7c0989427078a49840c881aea28716cc4e289c70b4e450c0988f1f103a23149bf84f30bed112e45a881d089547162d3851524a647128c6c5b3233e450c3a0813103dd0ce60e481cd0671181690b870289370e1424d86050fba342a302cea300a20e141c18b4706ee06c49ab8cc30c0a2af48f290688c0b3a8c028838507062d1c2d4837703624d5c661840b06c218142fb88c1118a435440e931102e25124669460589e6140c28a850f19fe33b467b844d0b660254219848c89373a8c028838507062d1c1bb8cc308160d8430291e7231a04c494983c524c24354460941709364edc685449ba52618147518051070a0e0c5a391e7078a498486a88c10936505e2d485f10bc6031467b5293a5263c829dbc5150a1e33b44418cf6a5270e141bb9293198546362d4918d25270f6463751e78c0a0e140cb8cd307be509a302cea300a20e141c18b4706ee06c49ab8cc308160d8455e92dd23ce) (ReplayFast.packedGroup 6 0x4fd27fbc76f1fed0bc610a82f09fd33fa48135421a4265082969c5af25a54b662d792d881d3167c07452238b4a488a9bec385294535566a48d5489ff140c27f4e1d844a3872854c5e1215149063159240a59b054c9be524f8b5e493a442c5af2599106e20d88848757191c1d54f758cb23dd25dbc037176d076e0578274838f071c0ed426983a609a214cc29911b54b062ce85e12581461e0ab91868ae316c42b854cd8b7a47322b7c5b30add532e41681b6a37713bc2768453237553262f78515118e485c38351178aaa445aa63c4fd088a134a272c5df01621392a62c05b08e6115284cc4992131530e0d385dea983069c0de539980e24e62a5fc499284d52f62ab84210b861d8c2cc49b387920f1c4d9519ba3360fcc1fa8edca97747b47cc94b98f8e1eaaa56c41f0842185430685b3295952de3e38414a92347b420f93690c36187c306936b0eae1f64a4887aaa96b279c4ef89ed2672275aa59c6150c1a1a645dc8694a4c7107c2119262a96316c48c954af883e108430a860d0b721504a56c48b091a025434a54ab870e1d8c3e683348a6f14dca4c5087870e170c919507da0aa3fec3789056a063183430f861b0c2a41f27ccc61b0c1a421a7b5d1430f6d3d262f190309c1b3dac5254bb98a865262468cbb91f3223447a4821f1c1952a620f84210b821242a53cd05215552962ab84210f221e1c2cc54a386021a3413054a185f210521d8c3b10bbd41fe2e0841f08421a3c83f548d8ede5232a4fc4230aae4e860d085de9467148c9d14a2589e64e849d18a3309ee14245124a33946613f451153a3883e108c9d153698b6e4da2a4ec4230aae526e0cd85dea933107c21080930b821232a4bc531292b108c21091ae9f332ee47108f5d041a3e629d0c41f08424e82a49c24921e95246062841505f21b4aa47c5c30aae10843b3948d82b61662488c9110369522e0b1835ca9134ef41dc45d786e63c7a2b6c7c926490eae2b6843e87530eac2eb83a88d0f1a0c3434c238b7a4722542ca851846035c5484a8581be036454254878012004c0674441807e190c220548583aa074c1dc53bd81524ef2a41c0a90771233e0e488cea9032324200547f83a609ec30d8024a8fb18240f2547b815209d290cd21920e551e62688b7ca8ef197c0ff54758cbe0d140ff5473832e4982411c243104501e603c87fd107151c630886d2a8df197ca36c71b227951ae243809c9047197c189c0590405048e0918823062551a633181fea8cf017c0fe4c939926036454e546580b20802a31c05903f9518602c945f8cbe0802953c3a3254d517611d805928b7198c10042bb8576028c1365459809607d2a2bc0ff01f1515637a94538c9e19daa28c04f057e51423f6c7ed03e5514632a81f2a89f013c32981f2a88f17d42fb85c9288d51364609384a88f15dc26a53858b3a4e12a20c677287f22ec422543d87ae065ca1543358b861e7a199c3350b020cca70ec221044e3872a1bc02920bd469646e86bc909f1aa4331870d23490bc60278653055a0bc442781f2a37316f48dc542b81b214148d881b6a84f111427e84d4946b28dc51a80249aab35546a784fd1abd04b60968351064135262878d4889ff13e427f8d4c9a93140c28a8d489aab13dc2848d54a81716d43a99192912f167c44b53f38c7219043cb53d78b4a17da9e4c5770afe17c48bd81b4a76f16dc0448143030d4ebe0a085b70ae2468432380bf018a02dc21e8093251a061a9d2c0a904f94e3601c863d090210f2813d0271fca1bec812537f8ce219bc60a536d9e723bac37d8f32a6d305042b846058b4e18142fb52dda42e231a302c605118d48fe18284129c13190c32387ae9bef300c3378bf897732ee41108215045a37da5dccbb9044e083c7044bb9977237ea7d9cfb31f863dbc1408ff09f673ecc141828d1ea13ece7ae82871f652fa65f3923f17d2316a920c20f03b147fe089811f09d540c62d3850f27953fde4fd89fd23c53fae8228fdb050e3e127bac70922793dae526866f14553d667ac8feb1eea0a447b54feb851a0a3c8184f599eb23fdc1498feaa3bf28fc8ea8a2d0a1e288a8eac5150a1228ea51fca4b145613fc51f50a98b3a42a27d4c80f119924462ce93a48a4b1f1c3dd87ab0d521ea490993690a4a47fc3b685892406477c8ea936d1222266c87d896f0d9a0f5420989f113ee074417989ad227a26340f686711f51475620f857102823e8c2084525a3fe1db42c985890f8e1eec909827f26d21eac07d86a923aa104c38786d30dd21494250811309d547568ff87c70f76163c3d5858924264da407d86a90ba247548d5521f8a4218028eac7c70f56484c9b491ff0b1e16242648603035a15c28d5c27f25bd46569ce8694a31b00f40f0517388160e427d1c0350721373e1ea8dce9e873d0c9ec8fa281f71d5407d9192a1cb099c76c50c3a7921e027a0cc6b04ce333a751c6b104ed2ee610d8f40976f091c0f04a5d98ba0db458f48538c8a214a396c64503c51746007801123c5126e2d885fc86ef0ddc288851b16ed0dde530850f14b907be2d385f2806b0e0c01a849b15e60f941c18035129225149b6417387ca104a072c6c90eaa1e9a045c4d70b9217c2028c131110500d675180510b52126c205837706c200d420f808b138a2ebc938819b155643942fb88c5103a46a40a491d48117)) (q (ReplayFast.packedGroup 6 0x6841db553181ae0b64085552f8d5a09f2961cdf525863bbaa96c451010e1242a95c0d909a954a602a8098aa3719c46fb512787c6449aa6ccab905d6300252bca571685252e4a58b42a907096ca6c8262a727142c9c9435382964d921a8c35306a21662a0bcb5d06da34429c9c51315b54d9e32086430ae9355e1b683751815252e1b68cbe902716842d58d568e7b1144249436b86d6257c409873d12be0dac4099367272604c4a0b894aa84313dc9ff53938ee60c9c9c9473d864e1cf2a0bc1532a320db48da8f1ea6cf4d9c5a1473d8fa20f7c39e536790260dac098836d02a61d6ca148356a33319140f4481386d6257c409936723314f0689193c2a47f1f441ef923ea66f02a406740e781ce4cda9b3d39126cd4e2e13883b6a6cf169c0989519118a2074917837506c2230486a920319662fcc3ee947306024e2a9a9c607221d2966324910e94af0dd4600436b94ae0dac52c895ea3e33f1c7da828d1ea529665a1836d064e1dcc7d187dd1e11295e1b58813a40632fa32bcd290cea3032216c8d11801103e286844529fd103633a85e5084e47c21b5c95f081a0dac57983270ee64e4c0a6836d0eb6178c534851120ce4d9c3ee88c1118a2e2c42c88b5103a0c0401a951b081e07ac1e2833a86d71034193895f0ee6195c9c9836b0b4e178c21688130be10dae19385a70bc6296418280c314ae4d4c1b553939f4647b252bc7730e8243bc52b436b8eb61df41b5877906c22c0c33493f7012a23f413151e784c64f643994a598b4e178c2f98813918243549e08a548caf546446288b5285241e2216c5090a22296a20dc5e30be5014e2a993e70ac222c4092842d00a6195c09b88130835252e2d385e30be6230486a894b262229624a5d2cd26222c8a206c94b081a46669018b3496930f5ca39440d92be480c20692ad0bc632dc659850923cd1036206894ba4062eba206d2031296150c59a83050b4e06bc0c8840c94af45cc8f6494ba406252c59a90ef274e178c2d385f311824354a0b84af03421f743a787ab0d9a4f6c9c994829297169c8cc8a57129625343ee93911692065ca109053078a50ac5a851998bc6169c2f988c121aa4664a0bccb328e60f1429251998ee645cca0b440d8296546446088c521aa207493081b3078a0344206812106c24662a0bc7d107be10429bdc2831db1414e37187b724de1eaa813c3c528e62f0c5a48c711587052c9bd495f9586257c66f8a4182ae46a24afcac319be290468389f520a654aca018d0307c2545c09885a7282e257c6b29026a82f414ca018d03028a0f9452250538aba500c098905294832904683502793e200eca0b8aba9acb05349e94a41a8522902522c19b2a5a41c2520c5a707c2066c3b995292a2e500ca95875b0efa24248c893ff09e6144427b8abb218200ec05b8a45295a50c452080ed07ca0702522ca45148e359481380ed217154b60e080a5204d54ae1f08cc0aa53066c2ae9527a7720f94a0f530b89224c2c247535981b24d62561cac319bd54962c487b8aa4713b4278844d0aa1548686683b6982f2a0c0388c16a9b3016410250539a064ce46754259816e17048fa80930b2a056494694e520a607440e7811f04b1344e2848adc9587480c5618bbe98f716dca6c4ac39a0e178c2d385f31182231486a88b527221f1c9b585250e820f145618c7b0efa16043ad81b5032e344a63dc7ab06c21054a50829927aa3b62561cac302a64c440dc8c8b01ae2b2a561cd1318f62b0c0cb951f81ae06daa8ec45129c9546e2d781750f0201a43348260875b099c1d655198bc62eea830d0612246182c30c86d30f59545e5a2836d198154568da8bbaaa271adca88c7410f59543e85e8186aa1b0dcc59d4b0d85ae0b8c586550b85c61002a84c0d70a260b5c1e8840110de202c08555078db654143fa8702aa0b1b6ca04550381ae0f448fc81b8a4bf21b443788b5242e1df492f8702a4b3065c1e5925929f5540647382e117cd53fe24c80d9036653f697384d4a47b48f43c052d385d20b8c5f3490b879e052c1b992d320f223fc48590d510e606e40808400a41b0ef490654fb832e0f2c8fd413d827a051401250958796052ca3990952281532e0cb83cb077a532aa7cc7c50f714ee69dc81aea9ef10842ab8598a81b006c2ad940ca9eb1ae438154f38c1e185c34991e4a9e3155405351f18b4247c2a38d13d0c7251c2a77d3690b6e4adca6c528d8b164a3283ac5890b2e1dbc83a54ed82aa04baa75c5850b220622a74c15900cd48962e08093244a4d1a829d4b30b82024c05f928f0c1e185c88586951a0940ce213867520a540be0ea81d106b53a5e74b902f0abe40ca910c5872441539e2288066a967024ca5994a8a9cb124c246863d2215536e2db94daa9c70154019809ca9c317040c38189012e0e32809cfd720260e8482052578a26143c27c8ae68ef7495c2a585fa8af31dec2bc8782a9bf17942d0866f084e47c68f88782a76f4da4a6c93b7256d25d60ad809106fa06324b9c97312ea0092a6ec159010a061aa6dd36929b21d5498154d982824682a12c60928494b3e29592cea9af0ef417183faa9ab1dbc3b48320a9a716e429385faa9a3161c2fd4b818a862e02a67c2e129470ef41fd452f8a5e17ec2c3858b09d617740de53f58bca4f32813c161024e00923bfc68f012a4fdc12e877f0c96) (ReplayFast.packedGroup 6 0x52da923d1cf19a122b62078373029616bc45494fb105220ac45a889f115a0bb416b9247218a16e43e287a90c021d0427985270efa15e42be86f5220a2a8a923c14b06e653ec16b82ed115220a440e8f1f0262223445a920d152e0dcc2d784af018602fc2b88c2f186a19bc28591c7084e491a456c40f115a431490e83730296483492d9253a02a31b2456c40f06e6425490688ad24a6496e5438d231575494e0a5901500e2318a456d1cf018630e2207ccc5115a0db40cb814b196a1f143b787b718c2494c36a925b155e51cc4159217081e337c926851327b9103e90e940f19aa103c66c525ba39e4a8466f8c9f19b122b63e2814b03621dcc380925b26fe2abc28988ad0b7218042938cd909320364974876f071e03e473b48ad8a26052c66a88ad19b54dfe66f921d155e065c0a5953b081e335292dc7010f8a4b6c92d953b26fe149c66c537f8f8a4b6c279814b155e4dfc66a553b99be503c66c525b8f8a4b6c27985b10e02065c92d8aae8e031f142d790c5239e4a842fe85ff0b1213cc3db86d519be493466c84990e0219bc66a48ad884e22b292dc14b0b5e0364a7f81b30afa20a445a881d0efa496c78f553986e6052c3ad83cf1882546e4368400a9d702ec0af482190423202a5bcaad202a317aa58c3d11535504e86c810aa81f1f3c9df53938ede1eda98fd31f19894dfe4568821084a1d04a5848218b5e01c43378175104215e298fd25328e54afe1408f72a4a733141eb8c60a19b4334487522b8eb60d9c3be50e58c721a4a819c2e90ce24962620c373116a207442d924f20f2175c8a0833706761cdc0928c4098af0f2c62b4c41862a215446740eb81d600924a5cb432066252c03a8c4119ba32fc3ad814b18d64394a2485d6a1cb0f3c40c881d21aa216443681b906760ab420050598f86494a819cb431882068403a8cdd06e60fa43b787bf076e052c63590151572030c41e501585aa540a7e7c7550d9e1eb2704c7c323f931066208cce9a5719bc28587049883310403a819719ba2d0c1b9814b241a47ec61b8d231a0e0b5c6354d238f864ff2688c4f901be5412075c15f03f201fc075845300cd32b63d087ac993f13e406f81bb25ce541264bc7ab0f521d3c84149d5a13654f40cf85de91db025424947018e024afc476857d13a9315e1e78d10988301d460bcc1707a20f2c6444c179a460f5c64b48f1802a07e40b290ed06bd09a60af94a080eb01d4a6682688e7f199c10145d18c1a1854349442d803e177c39f84ab0d1109a603a85d102821f1c1f884af0ee610b44af936b0f5619043ab86130c42156430c861f0e72503c3db826901763dd4374916508a6030c0ac85990b824dfc2a8939320b110b603a85d1027e050490187c70ee64dac3d586410d9a07a43ab86130e721edc3878709082a0e0c0bf81ff0859174690187c700ea0fc42578773255a06bc60b819d07061eac18e912f0ba2257c8ca88f10ce23002478d045202a54ec7ed45d18f8e01d40d787a90f5619040cf85dd095e305c0d886cd0d8214942028c410b82537447880fd2456033c019803f0ba248843db870d0919310625780750f8e305c3d587a90c820e0c3b9930326d21d5c30986991a0230048198ce8982f10540c294eb0066046c96f8b0b85461eaa575c60f0c2e1a5256ec0a50ed70154079436b86ba0d543b5832280eb0dac03a8c408873102c17f954684d3102c179841480eb01d43b98269296e1bac8e685b9095e1f7c2ff854b0b121dccaa384390d36546c79b4439895e1bac179936b0f561edc32086e50da50c06022931e84d301d437584af0ee6382417c87df282501d625787731c1201d48e687df0b0a16e421c830117062dbc2138b0b05e62c6c9778b3104d23f3c5af43018fbe327a03ace09095e47343ef85850b7210e41808c57013e327c03a9539182e37d203acaeb15ba01d45414c9f8bfe1c943d54c578fbe12bc3b9830505f2504a180c4af08720c0417992ef04d2315c6958c4d21ca327a62bcf251db2109c69b8cad04ce315a7e7c2671f9d552638687b696172c2c34d9032aa7301bc6fa4075884e01d47204e09aa72551a21cce090871551e3ef8414a32b455c8ca5545880a1492620cc4106d654e63b994b7a40645caa0bc6090c221a526abc6b90e0d31065a194b72a724e441b687c724061eaca0b8d5718f20a641798ed904ce3102a9cd4b72a721492aa1c4870d35550605280f2a6cf15d48779367260554fe3b8876b210550a6307861d0da50daea148d8b06d54b960fe81ff00c6199a2b8c5b123424adc2b8502788fe42f421e4ac1835a177a52bc3b9076a4ef420387aa86d74e441b544bb921e0eda1b5c4bb07e206c41b584af14ae0d8409892030a4a1bac0d892e5168616bc0a5817106ae20643ad90d5204e2b02972c7c7018615540d692e494af12ec52b81b10262480c4a58b430b5e052c0b8835710321d6c86a8ac1204e149252bc3f103620dac25787c714ae1eaaa9ec0b504f952862289116a81f182ca07501b851a3e22808c6ad04f5295e3758773082a528417f94710e5a0a6452b902d1ed23ef480d8671050e2f9a25dd2ad20221dcc9018fa2896f12dc2e484baa02352e43e3920326d6252c3a7831f225e406c7de90112a770e84667553988123c22a92c7d307be54942fe55378dd6546a94dc47d253554d6061890eaa67)))) (q (q (q (ReplayFast.packedGroup 6 0x348c3a087771a0e1eb4289932ca15f056c857806902114b6e92f91f98ef603a463580d705aa47e4667528b85aa31aa85ed0bd0af653ea850c3d12142540a85ec3cb2179497e07d877b24a20dc49d48c00a4a33824074877b1a0e5424635523d85ce1004928886d0af615dc91e525387a231aa928c2e70802432443685810afa48f645a90151c8215e4338923c983b1dec07487c3183a54245f8524789f6144c91eccaf0dc632a2447c141111d48965aa8caaa17b53ec850c58121913a1e3b8928a9c83036424c92529aaf0d9c65f4c0b86e20d9c605490785364cda447c5b729de42f40c547f3920e4da444787f296bf1dbc9984b558b6e0504a7790bd129503a60748ab896a30ba4338837124b122ae2d588aa9297056c1be818a81d303ec03a877301d217040498b5f296627a44a5838d23ea0564947494b81f61dcc257807501d22d7c91280931706170409f890d19f61dec60083710ede030c61b82db16a2252c66781a107d22d525a8cd010bca168409884af10d621bc85392170aca1d045a68b511a0d2d363e18b4d0f6e1c243d34b83828248925afc0fb01d2024c2e0877b095e4ea44f48cbf0eb60d9c1e7815311de34042d085e516be04c409d813f260a24343a08cfb1706341c6ab8ccf0342030c83094890f59355e0cb8c9f18d52e0e3478b4c96bf27b44f480930b8253749474b558f7e20f41db4b518ce213e46ab48efa6d2107c9d740e98ef603ec03a88ef026205044098ce91a02109c2f28563214e24045a88c0106e219d49288781197e15f4074850b09ea341c67d87c31c1241ea5a8c0fb11de050468085e5102604c467484270ac6429c48088a71132154c25794b5027e10ec09d877b0bd602445a88cbf0eb60d9c0a98781238e22c4683845d0f8639025a8cce913d231ac05b80eb19f6126422284f501be1352477c77b01f623bc3b984af036201d407d94db10264ab4061877b19d241d461b8ccf1a02109c5a88891180219d416d894b10da22d444687810afa119c28584f51a0e33ec5a9c7c320f52d4665f8b2b0eb6341c337850b2aa12cae3e18b2a969b150c3e1848f27d21e8436487a696570fbc3dc494b8796528a486c44d0a565392477c36106e24ca460048eba44a1a3c486489d80be0972448c37d26511dee03a8cdc81f701d44a5840f113a491c07d87c511223a1c3bd90bf16be23ac1b38b4d16aa16e428988ee91d742fc3e28b532a9e1ea42d08b828ef723ac1b3877b166923be30087ab0a4e1adc5a880d92a0e2c823bdc3cb032e3a1c3e2876f0f6e1b544778b3b0b7218042938b3f01b21dea477cb6f166216e406b8601036e13cc293882b16fa227ca0448eb9d0e23ac5a282ed23f253ec06b8153164123ae3b790bf29f247e406880d701b22c9c8508b2a912303ec923840f112223ac477836716be2cd273bd1570c452d7e94e8b3691df42fc28685ab0f8a2d7c73b866f11de10041e7954e9cef2d543d48b838eb60f3c3a090c896bf4a745af48eb881e491c07d8891281e39da448d23d06ce2cd491e83670a1a497c85f83cb032e1f143b787b70daa2d1469588e911d623cc86a90a7112222a40db857f01ae2e0c596525f8f8a03fc0d8940f166a1dbc58f80f90f6e0b5406b8e850e3239ca91ed23d23f2035c58f523d85aa2c7a743d21d16752e0e2d585e5084e15843bb84668d2719bc92c40fba48e103c07d869316762cfc90e80d9168a1dec59b929d2a760d9c59a477b832e0f2c0db882b113e344458f469381f6103c3e292db0a4e2cea07dc40f248e12bc07f84570b621dec28685ab08ae16c45c187c525b603ec74382ed0cde1a4c4778401078a53e43d587590d6e48f2349c7c50ee60d9c59a876f0d262c7a743cb4517071f6c29692da8d271edc06b86e709c21a4c743489d80ea252c20794b714aa103c86291cf0f8a472424d85ff0b12166c27987b70daa227459d4b41a39e030c92f489d970619bc59f8499088a134c44e888d1682119a5c1cb7d1706126422285e5084e134c84c889b0d6e429c97a87a6a9eb0b8ca7a54b7aaa652da5a0c4271681554e3e292a0aaa31ae4171923ca3f3065c1e591f9036d4a662dc85270c01494e0dc92e724a522ae2b088ab214e223c4809298a19343243be554f96aa54245904b5f96be5424591554daa420edcaa5c6b30959551e16a810aaa772d14a848b1ea96f103c52a54b181aa1f9a5a9cb2d16a64f7616a836702a6540a73bc7cf01fe06c43b98b37167e47f406c80f9071e2cd41b38e76a6ff22d4971525389f61352923c40f16711c061b9814b24a5103e20792470e01497e3e287a90f56190436992ef0d52496e2c787b6a48f1f1494e83730ee60e3c7845121876e0a5c7f1434186821662842c42122413fde1e882c9080137061b68cb49217144c16c9506915b539401f848c8e03103c380836d253a32d2380c40f034252142578773253a527c38087c5071e1ea43d58dc10c82177c35591e30f6e139473b8aaf01ae3182410d0cd077115c62d894350ae1103e2d7840f06e622b49238821218a16e43e286010f521eac27987410c821adc4858ff724be52c42004ff785ae2a6a485c6b70f8a0dcc2d782ed1216497c20083c529f21eec3548ff69043491c3e287a90f561d043209085155a0dcc0a590151041421637584af0bfa16243db86a92109491e92383730296) (ReplayFast.packedGroup 6 0xd2419e83470f6e3bec5b986df13aa3b641d087f307fa1d040fb92150bc2178c6a54b738b6e03149db4b6da5ba1c125b3c05316cd014602890c50bda014c9894b3fa3921624a7c405180a212ea530c6f71e0112ee0298269818a33ca04ac74f264501465b68051012a169c3b992ad0342030ca4f80c5016e52145308269167e0d9c59a83e91b1212ea59fc77f167d09a643888c92322054c83985f30bc62d3c5b9876f04d129860d083c514c20fde1db876f107a1efa1f9c3f307ee3b7a59fc401161a2cc47fb8b1a94c30f3c5304953a1aa22a204acb6d00a22cdc2d3895306c20dc458f8b0312ae2d1416b80950be6178c0628b3c812b02541e581971182233486a8873036e0ffc06880df077a2cfc587852b05ea04824abc0950a861f0c181868f23cd254e1e581970b4e1dcc3bf933110d221b443888c903ee435445a9191029216045aa85e10bc606dc2fb87810e8203444ab9335071e0e5404a9305018a02dc5b98953267b04f4877533589e603447848eff0f6a3c1c84f86f328f14cc61e58401168a0b5c58f4b8186062e02996cf2f259f1ed478d495781a2108c4a092cf01be255a982c1f929cd34de33882e90e09326e8cd8f0a80a3169c5b6837319360142692c1d503a60eca64dd2ad034204c4917881d118a2eec2e693eb078a0edc1da812927722fc62aa80b72a6901461b9814b00a2483445490d5118203140619519186101461b9814b0b4e1dcc3bf8c9b1776546483985cd1a4a0f445f893eb1a62014469b4d25993654640628c8299370dcc46688730186317c7fb8d27188d1dfe3e18f09071e0e543b783030efe0d143dc4b6d99d22cec5b68d252a1a4c149568131018a48bc40e886d118a54646a78d2719354c1698290d511825464989c0c519c54c160a588a9198d349e1e891829a4b2db46928d2700a603146a64d27a0e6230446290d5103a543459d814b245e22a409892ad198d34965b68ce919ce543459d8d251a4e13cc2fb88c5119a2074439922f0262030c9568c451fee3202692cd271a4a4ab40d08131018a5214917881d118a546451190589a4b03146924d27a41a348c6174d259a4a1f0c83d8f2f09ee349a97ac7c324292db62d385af16d94a460348131030949461b0878087771dbc1f487bf06be4a441dd4c1799aa2fdc9288cb4905f1b6c60b41b3914620bc0d952e39a223182648c0df19214b6e0298d44a2bf16bc1b6875b22bd23b62c985890d1e23b295ac51519e94a2e2848cd4a4bf1b6c16152539182435498f512d80c244b2928c5ab2669491e1e7815323f548f601e80a9053651f413c48f78e8e23dc33b5225a1b20432907d413036d215618a885503e5482e16a810ca3f3145c0874c5798ae0fbc790514782624f1a408c811026d239e473950125a62a0a892c2e107fd42fe0dc840101a20b1c09050bd8c6e077a857c0a7095920b641681b4964313d499e4a6187a22c82529d0bf14a60b5c53050a1834245a272bc43326d1355e29094d1256934d65fc8ab12a1a16dc4ba4d299562030c6174c9d85ae0b5455d4269a74e09a409e485d8eb6054c19b885d2322453c64e47f387fa21b43f988c891ff48ac47f890921aa464464ed0770b9a17ca60ec5a72795305e38287f509b12fc61e882d723f51f3e3e793b496ab15ec9714b2387a2317a455c49709710bc63ad8367079e054c19d878108020bc40dc488f81ae395a43aceef1bea087c756484b88864c4a3f9c57b26fd01ce28580728f070f44591477b86ce32f232bc36706e62cd2206c37105ce10021aec5a706ce4eaa0fdc6e316bd03ee1e583cf196503a61b88bfe80eb109c480405380a6308c07d40738bca109c33788aa80a703a43bd8d5700a601cc03a8ce90a1a1ddc3a08ccf18d6065c1e580d705aa532c0db8c3710561eb469192170d6e1c1c6834075a3f201ce0298d570ef603a407d84af00e60d841b8836719d2143465f81a10e8203fc0ad876f07d21efc81789ed180231ac1ae91471c12035c1e881fb06321eb41db85511cfe420c354912480e703a43bd925f24a232fa029cd5701d21dec07d8169095e01cc02994db1a01014e1e783670eb616842f2920b00a501ce65f8d5701f612bc0ad807306c2223c6808d57109603a403a8c17199e31ac674819701ae109c0db915b120101ce42580fb1aae03a43bd84af00e62d544258d5701d21dec03a928b217a34a42138901182e483c45740739aae03a43bd80fb040e0b9c85e8d290cae14342d5840d00e61e0c3f98d3490971dbc07d815b1aae1dec07484af07d21efc36a8bf106c2223c1ae8ce918d634040f5842701ae0b541e882c5120221d44254bf187d203ec3b78d570ef603a425790af183a2d565aa82d5244a2fc25aacc9d16aa204c8508caa993b30545f885ab214130768fe8d570ef603a460e8c9d05aa0bb43e18cae983b1dbc07d83e9215e47f41be8c1c993b16843b783e90f7e03fc2578e090aa248f41e88c9d29be32ba91ed0c9203a160480a9246a15f1efc074877b24a648f26abc77b215e355c96d49018b4217942b0405382a61d6c2f585a10bca1df447f890121aa216485381b906760cdc06c8052a5b742bc074877b197e497e0a9901518d542be07d80e90ef6497c96d836118d6035c16a83d1199e065ca6581b7104e20ac853880b242e42bc09881411a0230dc2d085e50aca)) (q (ReplayFast.packedGroup 6 0x330433482c70e820df413186d9a7b21eb2033c1f900cd1a4ea8c805289cf0ef417183fe84d301fc13492ad018600ec06282f507d211648e084e688b304a483042f5a55a00ec0d090f7076e04a45f8814684d3022402885ab01fe09a41b98b45166e19bc17a805316860fe459e42f58796065c4a18947040e14549eb88c1118a435444688a9036e15fc0a8814f08d6119c58f802b01ba01de3f4807684d302240288269058e0bd43c180530fe6116434986d88fe7014c0a594fb018a33223c1c7830b02052c8e28b448f0716aca7d87830cde2c8c61247839916311c1e888c91fed09a63c180530fe63bbc3e282688fe7014c3f982d7018a31923f9cd070f8a14ec67a478380a21fcc2d588bd27f649643c18c24917b030c5868b3105922c6a422c87123224f5a3f9c08900a216ac3b987f3071e3b7442285c5026206bc0c880c524c2435446085f72a324ad2422c3f51df91fce3b78845078a0f2c1e887bf19161b54337851527ae2db406187f2908b052c2d584570ee6171409881af0322067c0ce80c5017e498441490d5103a23048a085f700d235548ea94f301d51fce1e583d118420b8c64546d9970e0fe45bb445996ba2d6c1fcc7c50a750eae28a85f680ff0224181807f0f863bbc1fc8f1880ff0eac22c807e8daf4ce465c44598f86382495681a10f5204ec05b93c087570eac044807f239e06c43e18f0906fa315a1d5c07f0112024402884570ee617ac0d887c31b323c246fa837d165616243ac907508b23c9402183ab269e1e9a22cc5ab08c2118c22c93d7269a23122e2d3eb245e1734a8a44e78342030c410443f8782219446f40e5917a211203fc7730f863c241c7808906061f0c7778f09239e01442d58773036238243b7907b0f6e1ee437083c5067a0d141a38ec1087e4d0479b807f01ca096203fcd9b0606115c2e2859908aa139c03f9389276237d2072c7c31df6039436b8d231d463b6415490c68daf0ff43f988c90e82052c89b8945129245fa21fc7c30f6e366c18191cf08ae095c38987090242029427380fd0b32005c00c85c522321e9a074c66f24b902260288089169a03a421f88eb132110fe4758773071a2dca074cb4d170234a45c08b4d17060144044899106c2115c3b9869b0b5610fc90093d71182231486a88b5111a2fd40cb83cb115206dc2bf858102a2053c601866f1e6e1de478e846708d61ed420c8633005603a44c58beb1e661d0c36c80dd0dae4a8a5c1c089169a2e040288b831a5330048dc805317f52e0e21f93d718062e0c1e58bf497072334439840101864b4a21fc515180502265a68089087e26461b38bf2887f02243b98990811338245c0815b239e2d3402887730f861dbc83d87b70daa1b845c18f371a520d843bb902f1e7e0224797853d17fa2fec600844527ae230444c931481131f0c22b846508be37d47928089083e191c939843e9a53056c7848d291e5e1c343d54d299b36119422f8df51e4a060ca6285989707115c5c141b59182231486a88b5248606d2612d245216e10025ffd35110e12fe602081e097071f0c5c14b4d86e2014433a84570ee62fe45a6869b1e0623ac1c64bf986e2014433a84570ee62fe45ff903324b20b3c6364bff80a219d422b877317f21a6c61282e917fd3096028867508ae1dcc34d8c8b059e2ffe77380c306112fe63e18f371707455c34c86c90c761e9a5c0c8ed0ee60e540288f090f862e025b9c4570ee61a6c5b94b8188ae1dcc34d88ed072a2dce781866f0cea300a476c37106e62c0a0bdd519079645eca39405180a205ec86291b90bda014c67143bb877623b25a6ce0913231f0c8e9495382a60f3c0dc48ed8a861f0c9fb868f0606110439943bb8a8615542e08093170223b42b480a129e203f20bdc0c502f609660298cf282f701440bd89910ee6254c08ad2ad0282031409f85c10342521405b813b210a539408a8543121a030ca4f825922ca4a34a7383bb20c20e341dc8241277a32b4a9643bb867e0eea4c8c1a1290a4ab4a4f91be92a701440bd81a1290a0314956949f237e23ac671895306ce32da4a9c5a701fe178c2f988c11186233486a886710e632dc0a983cf275641dc85f84011a5217542798291097123ae06183f783420fa41fb417b89762dcc028817b06c20d9c8fa93470292056c0a0877b1966254c839417b83621dcc0288991079605ec4758b4d27520f2c0cb8b830bc241cc0fb88c121aa4c4462e8d2719812e0e65e8d0318d20b5c9234b4d969a0f2c0cb85e103ee10041fe83bd018630924a9c95311812d365ff90331a0523ae2d38773170623bc63d93a90e8223fc4e2417b8b82024c3e188eb1b363c24790814102f60fbc1a485991a6a183c3108757242a2d324c8c1b10ee601445fc89911a9542de43885cd26a1352e62f8ccd19a241cc8ba8d269323150c3e18f0913224ea44768b2a932323ac0bd80930f8637d46cd85c1071a42dc3b78ec10b3234d40e78991041a3ab269ac45117721704049928e97f327244774b7380a203fc5b9836706e233a44eb89d318c6331c5fc8cb707a2065c4488d3519ce41cc46090d5036e037c672813f027602dc0754b73998e33a41e5819700a22dcc67591e7262607dc2f085e3018a352a989cd2718c5479e2d383cb18f6030c3a087f3077a30ba5b9c5a70796065c02881b10f863c846cd8f0907de) (ReplayFast.packedGroup 6 0xf440dc48bd87ae3432178c1a1076e433441e858f0f7d0b6e17882da9123178c963830290bb0d9c1e7840090970ef4425485b8aae4e3a42ac14b06e653ea425c2c907fd1fb617681148ca3146c2fb44558f861edc37186e10aaa16dc9398599002e11522e3c7212a9114d6306861f0ead116e365853509950d7683c8b3885e30d9c2d38153079e2324200835d0eb6349c17482e305e217cc2fb85cd0dfe48ec83b42f18eb6054c46088c521aa216445a931103720cec3c083c1009e194c3f6886285b7169c47f8367079e217439b8153119210043ad85eb05b617cc83985f70b9a171c83b8829116a216c44487810676116c3138651042a23da16dc367079e10043ad81531182231486a8859116a4c4483b81b905e20cec3c08193009e0ab416d865310a920860a585d68fe717842b043258ab6156419247e9877a44923d3c2e105ce2f9a3bfc5b309151dee347848a8daf0f5c1ea8c5c8d27145c03892668cfb169c33783ab0a2a23148a391628b7b131c26084e889431b443d6445d88ba1282291c677085e21e446a44a18a0a4c32233c0d9261a11762bf84d88607065c181442d80e20432045c7b70f721b541e2808b036e17342ea85f12632135a214c899284d022e41590d5113e230404543bb8942148c8d7430381ae4dc217ac7a91a460bd42ac873b10410bd63d587a90d921d5a0dac67d091d045633794c88123031404840eb8b2205648e14091812203ac0288c2319b9024617a81b50bda045422b85a701d601442f58cd719b632d428485e30aa64ce421381530eb617c409888c1118a22c445a8445182e3364048932906c2471c3c08cdf08ba14c499f8e3c85eb06d42f6811501d601442d38cd719b614242f19339084e17c409888c5112222d44468bf70cea119c17a846c836b17b408a80eb08ae536a08ac051036a014407581150126335208ac05119ae03ac02883bb06061a4c3bd8cd501d617042f185a700a21dcc2f584290a1e17c446088c3118a429c45a86d7026232d40a9875b19b64f9c3bf89cd139e1d043348115027e04ec3c0831d06c216f40c6859102b24a34856842c8eff154c2b1884b11611b5e2d385e30a1e17c446288b51186219c07580510ee64ca4a708361196a1d6c3c086691a0a109407585c10b4e1d6c3c086692506014406186d718591dee02880eb07760c0c34980eb028203ac2db8051265246841b0874108523d243ad89ff11dd1a4e9d48cd486070eec028869319aa014421485a70bc6143c2f888c111321dcc07585c1244e014409f890d06050eee075805103621dec1dd8cd48ef71f0c2d380eb00a21dcc3bf8327071a06142de87b70daa1b8c3bd85c10a8647d42ca8493091a3dd43d087a68eff014465a87c300a21dbc70487b716a61b543bf85e30b4e13dc2f88c611182037c9fc477f80a233623bdc5e3191e34fc06f84f728124c642f8469381d61dcc2db8141244d16f62c4931a85eb01a42be92510309053e3e1916e81d703ac06280510b7a014459c8051036a053c17a84f30a56169c2fb80511182226466b8303a5c6336217ac0510606370466b82f50d251b5e66b8cd90bc61ae49404693a4a61a4a181c0510ee6335c28786931e0223041c790d50605053e02881b50b4e01440a785f71182435436b85a700a2053c2fb88c5103a230486a922f02624ab498f46d79b820c0e98f82f587d20bd20a7c5150a1e34f2075c14f01d603140288429036a2ce43e1830300a21dcc777877b0dae255c1b0877e8ef7169c3e187730bee230486a877b1e12370466b91fd0bc633144828c608ef7052c3e1838f0ede47f43dc83c5068a06e4a398ec1055a31fa36bd28b19ad16f62f690c50f8a472459f8b4100a617fc9508589078a34845b18d3d09e635043db81970296111436a8c91272d12ee321910a8853257c6a243758f86525c83d905305fb0684a42414f829e031402882690ee60e540288bf70dd601443b986711e06030c61694711e0a1ae466b426996720dd45fb415185123b220a7c051029e05443b983931e121f0c66f415191b22c141b68c06829f01440a8814f19bd06d60298d4282a3337c3e18f18829f1dbc3e18e090f6e05440a78eee82a30bf4751870f185a3b641458f3a829f1b7c3e18d9b27fa27549bd8c2c81d701442f691cf0f8a14ec96d40dd9d5a082476040898c62076203fd15700ef439484587a680a3022413481b506ce014402980c519e632e42de897480a309a404481b506c24ca40a0813106ce014403b88eb018a1b5c3bd407784d202240da807f00a20d849948141026205a410385ab01fe12ec33785150756230446290d5111a03ac0628cc913ba27646788197079622a463285e1258206dc9e48151029e10a406e807708d503ae2d583ab119a21cc46190a7118222641b09329027604fc0a081310bc64f343bd8ccd13ce27941e58c6909ce344461a8cf9017603aa25dcd0326721e0a0dac269184612ec134807f00a216ac0da866f238a14541d585810afa1d6c46088c5119a435445a888d10e622a491184671a4e1d0463d87e9084e352c47580c519711fa664388eb197906d603f81b50f07031467a41b584d2022403f80510b56115c25785090bc64f5c46190a7036a4ab4a6d8131279a340a0dac50927ae16ac4668873118a22d446090d5012233440cb83cb11524c440da840116aa))) (q (q (ReplayFast.packedGroup 6 0x12b298dc81d2a3547be522942ea2fb04ec09f85c122ca421497380850a9a539203ec5c3016e02fc7ea807d23de45940aa917c9fab4a340c64fc98b7e124a79ec6291e791a9e0d383eb076d001632a86a7057200127d5cfd5056e3eaa740ce831bb2118c7404e179f92118c70b4f7788c63dda98ccec31dbe0a1c74e53158d9a1f543d5531387d6484a986c3210bbd4c2e04b90aaa18f0b4486352ff85a61b6c16252e782b24bfa425c3c910954b8e87186ad11f609ea96dc3c9183d4b4e00b801d01ed129625280f6981f054ca7d45598ab20c8a5d0c157217120be06d882e94fb2abc16c8c6091cf327463642df85c224e216ec8e7185a0b7460782e514f90b7616e82df15a52b3e5378053159d02c605880f681f703ec9608bc307922e82960c3c7079a2e8a857c0a72582177a63fc159216919ce3398cec874f42bc2ef40ad815a066c07a432d98fe2e941ea8c72856b0e9c15a832d18e14b1e0ad815707dd03ae0aa80eaa58342cc26d84aca56b1cac18652b1880204040ba52a38fc243e289ac6970d2a1d9c89a528b8e2a15b2872c5b702824da48b48185031200e48725285804a418c9c55283888a140406c9396a5033c7431d908688cf141c23352738e2615b2933c19b23921f142c285890b161edc27290b8948b00ec522525d8a1e17d292cd26f0e1e1eda5ffcbff07fd49568ba8fcea2530e24894513fa12645541c0815b0b861d8c3e09235264a49543a5875122021964311835b048644fa929d1810f51490e0d09242a4a3170c0c6917d010602f48b2524582b2021485552438c061eaa8cdc14d06da05c2824d0491ee60a247e34daf9b5e1ed46de458f8f6e1eec2c7876f29360fba819c6390f31326e27b93ff206623021f9cc9b23360fcc77e47bd8ec61ef291dc65f220d0aee35282baa44f12c4230842ea44709fc36951f5867e07fa28ec6ef09a214726c4cd890b31479e7658f0b07320e9c7644ecb87320e84765426f8d4a09ba8eac65f2226080c0318598a3a71c7c89e48dd91ba077a157c2af1dd650ec72f42af855e0acc15f8eb0855f393c1578e4aa3a3004c00580988f2b060c244809e84db1e54241869a83bb18d401681dc800b07cc002826ca38b0d949e851c38b5a47428e0c5c1210a0094042848ca37f1f949df4ef187ca1492746ce8d231e3bc26f5c4af0aba109c99f8deaa373037c1e881b7279253f28bfd17f261615428dbce3508c640e28d8c01f0022033a8d7c647260545fe2df85bb0aa145e625384f085d30ba417382eb19310ba655382e9153945ce00a801b01ed430e2d390c2a2df2104887863f09214256830908b9f52042a3bcd08b212917be2d3866f0bde452c3bc4f9d997e31ac7c6c1ed18013d0e7ce8f8d05160a1c7a14df7aa6e37dc33a8cea828716dc0a1950e8e771cec18f516b9dd61ed477751638f8649226c3c1bf0336500ca0f8d86907f18a4467842f10f220fa8a7cea105023b228a3c0af04f911ae2bd857f08d545066c785dea24b0684a4451198b4e17da872c19d01d543360cd92fd0379431e0f682c4a17f1b8c2b650b78b76180284dc03703cd425674e8e9f04563a9a847c19b0381422e8458221043a3c0a845cee7044a3b72333c66726b941ee3e287a8a0eb0fc432b906ea0c3178c28885f489a723a44798899232217d42fb85c90aee134a819c5e90bc64d12817c519273110b628b842c9fef0fc40484fcf879a460a7d1c51126564b3279fcfa3071d05760cd83dd02ba4ab46c3cd8727712eee3b787be8a5f03b429745958b2a06f25c0c50508ce23045c08bba9e7b118c21743af875e426a799c05d00c216640c0927f0b6a0e3a78ec387066938f63b187c9267538261e581970b4e4254930885521aa041c8bc4dc1832e0f2c0db4d4582b61d9c6a24d4b87de484a6a2c381205d35068c092f49a7f0f2c6944467913243542334d3d85ce4e1a5ddc5f50bee17245dd4d358a0a34a60dc88c11699348600b801d01e534368d894729a0b45cc1c74cbd89f25412648c59d27c51fce2ce87f29027169c4094c8f8b3e4fd2645c11129c51ace2e094dc8b9f1acca9e404d8b9e0132225c36d0895321e2808f3c98af02fca184c478a02423a612cd2522d5305e3a9919e81a7034ca584c0786c210025f8c50516b651325a6c0d90a0a2d342fb85cd0b9215dc0db92e72a552eee2bd81b2970705042b94b818b9a17d20d9c0d90366135a5bbc5031569117606c8505169a17d41e288c10f7e435444c86d508b92dce3dc83c501b21414045857b0aee4ba42ea939696c70bb49aa4b5b8a0a06e25a9c51727ad2d3628285f5037223025a1c0df01152d068db85f696631d943cf4b23a59a45ec2fa4b0d804600440a34b05a36e41a24ffd3ef10a61eb2190c55b0ab20c82372c6e50dce45424eecd0b246233024ecc3630801236606f88d8931716a41b293aa9033206440e90d5118a262a4bac06f12e926468c8914f13172eec2e692608d171a2c247497586d205d24abc019003e108407984ea8373226486a80d9037206dc2bf92b0928f052c0dc49078a36241a4a1c3d101ae0b5416142f583425214a4f87c320b20bd204ac1a10aaa177ca42949f07d21dbc5af83b72a42553404a93611f9e243a486cdc11671241e8ba85f69203178467844b39202544c25948ff81ae551a47bc4272509237e01e890691b3) (ReplayFast.packedGroup 6 0x33ec4f689e9034a2ae4161850707510b0e1608c23065e33a4a0189ed13d2069455c8157217204fc63581411a0215a467d81bf078a49a493b8ccf197e0d8c16184290b921794679833110d2533c0668c368663034444c84d70db6338c68342c382ae308c160832f19d242e40df83c50ad2500c4f689e9034a2ae463582d5058615f493b8cbf06c649a4667857f19f6034445388af10922164439833706620fec68383a124bd10a60ab8c2305820cbc67481bf078a15a4a018131028234044f689e9034a2ae463582d50b820b0c22185770afa49dc65f836324d2463c2bf8cfb0336158c2b284250e8244dc214885906763e7404b8a7d21561234347868904a6153468384a30bbe36bc36d8db88853308c1608569280627b44f481a5157231ac16a8cfb11d20cc468386db24090d8e1b083632156025c60042c38582308ca0189ed13d2069455c8157217231ac16a856919f603440df83c524d210a426c88a3109a0b0c1608c2313da500c4f48f41186e0cbc67481a5028202ec066833122f910a661182c10ad233ec63586db07530cc4683432fa4d20b046119403028234040988157217203442b48cfb13da27a41f88445034a2ae4280832f1136429c6478cf31146213463582d5037e0f1493b8cbf0662341c36d882f218e19bc6008d0907124942198cc230582500c4f689e9034a055c85c813f19c50cbe63584d909aa1b5436d84971a0e1f0c2c742c1a80605040ab90b901a210a44f08a41293a0b0466a8c6313a6339c2b581a50bc235e455842c1a93a49a452089e1280605040ab90b901a206fc1e282c118d2318462f89ad034a2a5c2829385119a21cc5fe87e911ce348c60f42c1a93a49dc9348a4113c2179ca0181410ad2055c85c80d1037e0f1435789cd13ca4b4c4e489c50aa6167499880c313360b2413383bd07f621a443688711092217c8c882c105860ea49c284cf06620cbc44446af94822784a01814102ae42e406881bf078a06943578cdb156e0b542828bfd11462334a2346afa806069493b9269148227840988157217203440df83c50b3a17844228cbb155a2aac35784f30a0613dc55d8ab3180e10942b188a7115e212442c8873169633e453d4b4ba80617040a080970d1e124c5a58d3c8d5f49dca0181a5108a2aac9348aad148232ec0988157217203440df83c5270a230c8538c910e821abc3b18da9225229ea6d4c8cd10e6230442c884919f30b3c0f6836307f60b041d083328d5f1674a0181310bc24e1446190a70ac6109493b81a5108a2aac5208cbb02ae42e455e875b06ce430c3348a7d14f60e34a3381ed248a36a43574a7d8b82025c8a048458bc21674a0181a5148227840988157217203440df83c50a0a4e1446188cd214e158c2128cf9108a0b4453e8bf719be025c71e91c0908b49dc5208157037e0f1485c80d113c214149c288cd19f232d42ce94030262178446190a70ac610940d28569108a470402a9378908b230c8538c910e821d8c422912917ed2116460884903da4bfc4228cdea383055c855836124ee290465a85c1280633841c6875b218619a48a0d52d092234f62c686ae99f30b545fe4cbba80627344e781a5155d2ff64078873080204341b08069215527862b4940313c627840d28ab5028233e42f0859d085233940988bfd09e6144467792c5180f04ec09f80bd23812ff62b489e302ae42e4a0189e118ce069455a81bf07ca336416a814119f210a467280d1078a4e144668873101e482c0348c07215510a6a0181410ad2055c85c80d1037e0f1421489e313c233e40d28c67156a145c1f2927719b232ec16a9385268a233467f880f0b86482c69e806917fa0e240c64d7985aa4c7a214c4fd088a500c0a0813102ae42e406881bf07ca10a466d8c61270a4ce446088c319ae226485384d919221b6c3a092f519bd10a6a4e927724d213f4a01814102ae42e406881bf078a10a40d280c3135a27144e489e513364e141de82c904ce2304466884910be21cc16083a906520fea214c5691846055c85c80d1033635e43e184fd0b4a17dc6cd88c10852177a6bcc4fd0b4a115c2a785f722822304214c4970851338e691814f25f921164608849058a1b542b6456b89ee14142b58ce28ad3290493b8569108a17040ab90b9293a03bc97389cd22ca35e22b4c8450b82055c85c949d01de4b9c61183f10ad227a48b292771af3061ca70808d0ec600942ad926a8ad30fc4422844d0b82055c85c949d01de4b9c0df819b0ad245948ac8187011a00942ad94ed0b320cf43b194e08ad30fc442285c102ae42e40768921135a49dc4e29331268e4d340c3814113ca17846bc856913e249549d64d79938a07446bc838ca69b27140e885c102fe025ca708d79931a1d8c0f68d7924d54d1e0e885c1031a3acc04b81ed13194cc62e0836106c6063404b898c908b055c85c80ed293a308c06881bf078a4cc44f489d3124226b41f292770a2e27344e282d5268a27dc2e193d7108a23341b0880f031a01a4905533182ae4cc485c48e785da239a9a2c367108b2114200533b833645a299ad0b90032007c07b5331a5ce03bc8b29402a65704c4a015329810249b2992c37316aa175a0b6d21b02d93f263488fc883530ecc1db81a922454c8e32e8696a63f422c2fa51f987a2547a865c07123f11abe0ab90b90336432c8b244ad8d5e)) (q (ReplayFast.packedGroup 6 0x503c9da8a91151e17a422284990b0507060e093b524cd01fe0a6807e8383307c16a83f1038113662778c2884631364436407f80e216b41b2931b02e901de2778161229a115c11891cf00ee33e48a687c500fe3cda03bc07707f245340b0845718a61c3c61687df09363164213933f1e491c3e611914d0f8a126c45b4077a39e45340b085ed01221f7ca66849b0bfe14ec38781530fb62c6c33780771e6d1f6e3ad836d24ca3c242058be68e1f014c61f4231984613bc118870f15de2c4443b87c50bda453458e8053162e1d6c0b085ab0bfe366c290924316322c4c64393108e1f08c40b08457229a16b4038870f173a2e4c0a6888525b21d6c3f88cf90fb6503c6ce8d990ffe2e62387c7c50e1e503c07c8a851cc51c3e3e285fd0b12058422b85ff093645343db8a8d0e1d08c68a685ed14ca29441188a8916962e563e285fe9697052c2f5914d152a058429c852115262a44337844522be1f146cc4a8d80fe1edc60f8f3723ee33e45f48e630816035c7848a9514a20db454448b79a0a41d4784470f985a307c8fb830d1cc63bbc06b82d7152513be3e29249240630b445b8c1f0e1e473c29d92a102c201445cb8b9b09de2e62387c7c5272649249018c2d253a22dc60f8a8d281e2d2c38787aa969703e45a58a6517320b549754b4b950a39cc16a8a86951b308c6168c1f061a2a3458d8a9317362c561b98888951b308c3e28c1f05ae2a3458a85b90c0247dc2938b4b1ce52c565ca8b1510aa3112546c77308ae19bc03f9006916f453461d4889829640523fac373187513be22284f505ae1b6c69587f52209129699084ee84632a3c0298a9482c3308c0b041c1861a3bba0b0c8b702c207046274161916e058462687cf189217b465d41c1916e058485d8c4c82c322dc58a8161172a052c4448c2d1af22a34176914d189e0dcca818c1e82c322dc0e08c4b02c21b6c60f41c1916e34f462485211aae17fc2fd87b50b1641c20b0c8b7111230b469e8c491af22a3417686eb099a05846228c1f061a0f241184161834e472c1f5859102c2177c25281c09af322dc69e83f9189134f625788b70bda45346278cbb80a6499c5ca48b78b7247223a2c0d1078a423a3a1c7450e8622da444d401185d174e64388890ba64d92453c5d3111105be2d6816e80eb22c445380748e270364280844502964c048e141bb8296035c65d81ba80ef455c2fe93b30b121edc38980769a0316b403892f699f32e6c5ce866f1729199e884866686b70d6c12194608cf71d9433d879e99cf339c7f28fa104123d92673cce71eb608447a34ce7841608747cb47718c261dc4671c32306b132ee86c902e9883114ca744c078bc63e8a3b4c769063d2fe60158f3c85eb494c17a4bb78032008c0b394f696972a1453280db173129f674c82211d75290610f8e9893c307b44bacf8b1f2a0e847c948fd8ab615542ed93b891af0d14a344043808610ea459c5a9029a25d2440c7530f511db60ff94690eda1eda43cc1ff28ce07f430a8009092921de588815315dd20fe0cd90cd007606ba401c51121a51ffe22288b28ffb126c20540e1856e013c86e80e11006210a0a8c6a90e1e1b4a020c15100821adc42246b98c7a4c0a020c07b00820a2c13f88fd1e1919e62cc834d0e7d18fe3298677287e4372135c03f04d64b7a118d16b1dc101ee3178041050a0a2c0a886b704fe211476f803d0c7e081c1228247049208c477e8de71e223ad401584630096194c35c82b71caa029408980cf095e3cf443b887f110243fc46b87ff28b219e41b6807a8d73194c231802b0c5e20fc46786b9288118fe35b815113b221121fdc27f03c101060a8827f1d3601047638ec9007a0a448758ec280831ff41fd81511d3609fc1b0887903c2078c02080370c7e3a246ef94a71da208bc0b58b0293b309fc8c6487982a23a6c42681511d363b241488ec304923b441188eaf0ca61ff476682471bbe00ac1fd848f040e0d8431784570d6e3b5c87887770cf21ebc46a872b10f2342c35c8f3c91cf00bc88f47fd82a23a6c3ccc27f11f90fee0a88e9b04fe0fec47e8ecc87f7054474d88e713b20fec103824504923b4431282311d5e194c6ef84630056012c763884d1dae1ddc67686790f32234c46b87d921fe1ff466a929706ca01ea1fdc9d902a23a6c13f83fb29263b421fdc1511d3609fc5fc88e71bbe054474d827f21d23b342318e8903c2440c76b855f07f507d60258653043607d21fdc3fb19cd239e47389d99d860a4476448e782a23a6c13f8bb6915f015c0be80989137047c186484d84fe1926324936e908b3a6c754828b1d4120be01f843d21de442a3cbc79702a30a4c0a847979da60a1c78946af8e3e44e2344c03926bd164e2c987968ad715ac2c7c58f26320a0c8a746879afe0a046bb458f8ad63b0c74d857d851a3b222b5d3d90ad315a42b58ed305063c4a2b5c291050a3b222b4cec31dd20a2c76f41398abe00bc092c1250e6e04e22b2c1a52805158e17389d889b31d6c620446b80e20dcc28c866f080221b4446881d08d6470a26bd0c124d9112e0a6844a875b0ef41d644cf8f824cba221d4ef087510a631b843126c6071a1fdc04523b10ea63ee93fc86c74af42cc43318ec648d499387c10e961e7c3d586a90d0d0cbe0a085b703150b0e0ab8c2305820b0c8d48cdc8587308c16094030ad2) (q (ReplayFast.packedGroup 6 0x105c2fb88c1118a233486a8859116a2074439931124561e041fe86270ba2053444291c506720cec19b80270ca60e941d181250e86154c2f0849d0bb11746a4e893c881b14fc1b3841f0022108400c8393013210342d9848d09221c9c784453f86ce1d6c2d3841f0022008c210801f003203142a1853f10da21c445a91910f0241cca1086690efe28d229fc543018a169c29f942113bd14fe1e3836707fa0ef43ad841f118a22d440e87810cd2123c03488851a4624fa1d5c07b00a2273c4f1841f26d241fc5dc83ab081b1034438919120e644642828ab6881b0f1c20689930ac62ada206c367078e1004056840d293a2462206cd230f4d0eae20f93690022008c00f8019140a263c49385e10a0a0b9c2fa88cd10e60eac20683cb12e514de20f8011084200642dc85370a7e25022a3c06925c114e62e0948c8757066c0ab81bf037a0f140688bfc815b0f1c4f3407b813640c2028c9cf0136278c03d853900a2151c0568a4d1462169454689650756230486a918b293a2622056c051151a273c03d853900a2174405646db930a014c51c45d193c6026c2a385a70a0617dc4f1809b0a8e230486a894906e6462c33e8549a93a25f22a3ca2d149e292c2d584fd151a25842fb88c121aa462c265d49d130d014603d89f50a7201ec02891df0a8e273c3bd809b0ba2278c26586db1372107c337904d1376109c4de44cb8136477c2a385d1099619bc8a190568997477c2a38a2b1452288c9c288c11132278ca0483970c36007c30a801904fa26e437483c91a223eac825897d07da0812028c9e3139e14e403d877b1026132ca4e8a4313060f2c0cb942b00a22ada265c9cf00f614e43bd89e3099628aca4e854912f9132e29c89cf00f61dec05685e1293a273c03d85390ef6278c05684fd102617c44668873083e108c062854f09961adc36887ed0796065ca1589b309ce246a3f6c9870fda2462056c539013601ec2e889cf1c1a52744c2885b00a228fc4f18019126a02b42a780d91d051dee04d89e3149a293c5248503270a230486a949d1312370406f89c28a7301ec3e2877b0bf901ee008801f00f6473c29c8d23019d01ee03d89d68a93169c1e5819728560144496407b93da21dc4f185a52842230444c94bf01a243542f1849909fa273c04d854900f6239c50583c7293a4c3c4c448e791ce4be44c448e7832e46e44e1407ba93a1694a1088c310ce126427e85e3072e107c30d801f00a21f0c6918f2504f625ac03d84b88a9327b443b89e3095e152427e87c31e5d21de4ef89ed12b2278c27e85a5139e033447387e98bee2334439884b123e1fa41e5887712d9239e4f184fd0b4a026c4d4891b132e0f24a1e82d5268a239c4b54959818a277a1d6c3c90759250604c848c8ef716247b54537883e10842dc853f0ef505e6269870481371d8c523817912b214dc4f19213264e0f1436a809b143e2574901939b141226145db814d032e16fc9418a2a81374c9c36a87c10ec6291c07f81790a6e278c008861500322a442f18a9324064e6c8a18205176e166c2df809b26fa2c444a689411f4624f2588c5e30022008c00f801916e625cc40189669527141499386d512a2419c46088992812036c4db4a9193c64c9c36a87c10ec62a445b9885b033625ea548c9e30a0a1f04993876324064e6c8a18bb70b36053c4c08b4313752a3e7858ecb1de90d4e0cb8352948f248c523817900460064901936b297652740b394a4948f14dc4e74a379182508241fcf190f7b3b641d08efa8f0b055c99a41798f7a278c4ac883f146e421c54783870b861e343c28411078a05e498b8a4682f305e4a7b4a8f870e170c8ac90870f1a10441e28a4793da248c69a8970946f52ac3de4a018fb210424d9c939149634a44c347bd8f7a20fc4ac853713c624ac4d98a8912f526ce50f850507aa34a23dec5370f7a523c50047bd907e170c4ac855708421ef4a4689b2944b025c34894a893670f144f180110046007c00c8a09124e141451247bd93c625641cb883f1366282449380110046007c00c87bc93670e1c30f802302b61d9c67147bd93662e0436a87cd0f79289669489b3a73625ca41fc537107e273a4acc5370fc6273a29bd14d13da2a3c4b883cb13c62a3c4ac85c307e20e5c20f855708421d8ca5e948d029222a441590d5113e23045a690730a6e17d4a058b2b148d14de20f85c90bc64da455b8a37264e14dc36a94c7145125664d98a8f127a278c20f8a25281625642ce87630f822d0c4a04a8f93662a244a44a8d883e4da2512c9e30a0628944b04a8982ae52f2542c1632669291e2818a4694cb0f244b649e7832e4a524d9c41f281645344f689e7293a41cc46090d5231625c24d0c3ed2425239e93b89a0916f107c21184ca90ef49dc4d945398a724e8a127c24f213521163cb8844907f0e1ca4847ffa11617c23f8c14b1a011f6e313846311cd092e1258a588e1f377c6f183a11bcd07be0a6836d1e3e46d40f745839e7e3c22277c41f281513666ff82131e8905861b28fce80ef30dc03b816103831f1429d926682c31f1403b84d902c230b48e6858b107e17fc29091cd0b16126c87c9403217249fc9bc4161a1f245340e08a51152a17f40a6875b0b5e058424d85ff0b162adc85c855301a213bc549866f24ce148454885e9088a457a277c49b156e154c2ff84f302c2) (ReplayFast.packedGroup 6 0x9c09245598ab6156235ec63111ba1af2465c631234a232a4b3c47f25952596308910692c3121c34e495d869e4aaa4acc63503bd255e11a946492ab09340f3494d807212ea33bc62b041e194c33b494188ae027a49fc34528c524c635486e88dbb1c842a846558b0a177a28ec10309621472072c65528a2039436e491f86de301248dc5170a36353a485c5550bbd241e00c801f01e5167e2cf91ea91ef23dc289850f15b523de56b851b1a99138e2c684e30bbd22964448ca090f74e4c1f747fd8c761d5a0ebc02903ad14763fe846110f6229428e431fa2560c7a476c1a70769239e9b093268a5b14b496448e388c6390a45fc8bf144226dc16c892a917f22fc4e082d5127122fe16b82ed123d0f0e1e181de90ef189432788e3117e19da42dc7192829204e3e19258865b03ec19645a18a161682349c5ad0d251f562d7919a8c671f5444041398c6604e2401c5e3100510a601884288d1b1a346a047fd8c5e489a3fdc3cf25811fb63b19280880f101c3fe47e982222b723cac2570f29090612094748f4f1f0c899456d884615b210bc165042d092e01b824a8f0b0a7ca49477f854a1cb205ac0b52a951deea4a80508e9b525c0284743a4c60142346ca3300a112ce16a82cb185910762f284b2809b1074026435da4560d7233dc6b113a916862d088f68c2b16a49e945d98f86414a2e8c5a91ac9171627c95068b4b13eca7f45898b5217122bdc0db121515b64ab80508a8f16a4917426991da09a210bc087260905e63b194ab0f9a0e1c2e1857b07c6151c6118c6b02f231b4346867b22e249cc2b6928b0dc607fc5f58c6318ce13f46738f971fca093c10b8dec82f31f343b187b7295615ec3b183e318ba151c8ae8c5f27362e7c0cb89ad13620f142e18387246619a43e6928102f24d843a6929518d105e636a8c670a0605e22bdc7cd2421151e16387cd070e105219ac7650cbe0cd229fc51121290ffe176882d07fe15ec483442b85da491c20085cd10e246449d6402d8c5600b421581d6893f00fc22084c928864d7a24ac4f715d10dde1bb8a5f170e144c5ba40af83a6002c00f80af09291276318943688934db422486f10dea3cc2224cee90dda3b9a1b5c16306d5105e3059274881b472c2cb91a287b71f0c3dd437ba83e0c7477a40758b42154c2f4844500e90d4e2c487b6864716a40b0917528650ae61bd83db14010abe11582251bf503f62d28b21113228da03dc3cd23110146a4f89cb00a201ea04dce4b1c9a0ae472f4051813603f4028420584ce393207ec7dd07520e5c30d861f0046007c13d8323107d026e206809b067206c402889e30c36007c30a801906a62584901852519821ba407e89c1040a0db406f82af080a394a1a9c41712ba014c224835310524dac90188b50e8241e45044417832e140c88c88c121aa4c4429283c524c2480c4a6440d80a2186c30a87df239a162420b409b883e4da404d80510757187c306875726d50e967e08fb1051a3d3a19cd49d12e1014619c83a500f601444e7840d075627b4445805314760bb4611885512a90eae20680ff07562a144b844178dd21eda206c3ab06720e9403d80510136105c206927713091036a578a8512310eae19c83a500f601444e7809b13c60eac206841780a6105c224c935018a28e220bd4af111624c2206c9f501b2065c1e5850705da483a1d5c449074a27d404d89cf00a201ec1d2833907560f1c1b383a310da22d440e949d083e10844c285b9184624f4927854711090eaea4e8985295e24621d1c2ed08010ce61d2807b00a2273c04d89e30022008c00f80190b4e0eac20b849d06721e142fb88c1119a21cc1d1840d130e25cc48c845b85da0d9c20043a3a1aa0f2c9888b5b124d0ce624e85a70bee230486a833923164c444a643398b4e17dc466887308ae0ce42e8837308920f1c2b1840105da0e8a224c0110046007c00c8448882f0eac03d85a7139e0e94028809b13c603fc04880c508b60ce488c94210a0628ea19cc457083e231445a881d067214dc2d99145232604c43a0907516aa175c2e84339882e0044011801f0032174419c8449a93a25ca19cc3730bc2154c4668873118a207445a88c110b2169c2f4875b078e493c0a68885238a22c48bb840106720cdc1168449254e127c3fd4537a93a260a22dc2c312e110360088023003e00641e283c7037e25ca1d5c051081a273c1d289e30756127422d85d11a7e245222dc07b0b4e273c4f183a5093a17dc46090d506e6462c22d449d8a0a140c49c445b874a132c03d85a7139e116c4f143ab80f602442e889e3139e01ec1b980910b4e0e941d5845b8a0617dc466887324ee25b41e49182875749dc4c343a580a2155c21083a50a72278c4e7805100f60e941d5845b093a24542828d3f0ba112761d29163139e01ec1d589e300a20e9422d849d06e638249068d23123512761d589cf00f6278c02883a508b6169c48c85051a461fa44b5445b883e03145dc93f724ee024449e89810b4e508453288cd10e6230486a8373231610044b382cf12d90eae02883ab074a0144206c557084214e21d2c07b00a2273c1d283ab243a41fc5dc8a091816265449a82e70f0a303c4c243ab93da431429b43a580f601444e7809b13c60eac4e386eb08ae107c211853f081a081c1d1850509ee116c49843a3878e0d9c3ad85a70bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc6a9850b1ab929be5b38b7094cb299464980d701be2b42532ca6f17ae036c5d24a5f80a62b8a416c197105923ee35685cf11f609f2527c3c914cd292e5ba8afb00a62e22020c0411e25291e13f830c94874f3c77e45a18b42323a51fcb8f05ae2e6a51dca6705ae29da0fcc1f904b928d687392408d9b1b343d648db946a236a518c3670a790ba63ad836721910b3e16782e8932b16c420f80510e86464c3d2921e90ef4eec1db444b86e6112a42dc6ed10ed0bd63e182f487bb35141ee415da30e057228eca31155d13a627491ba805700ac28e41198232216a1bac30506e910e66c5843886a71f141a947ed80522652370c7cd0fd91b7e99386df0dc242fc02891509473115c6f5440f83424dd2070c169081d028e05180e088d70bb423547f18a021fc251bc37315e5195e3b983f1071e195c77e44d1a10a124a072c4d1057e039251ac3c7079a2a6a519cba901b62f7a518c3671555112e225886d1f9d204e0d3920909ca2d7a3bdc8130e4a1dea2a2c42108461512416c3cb105928b6239809c88570d941e7842a834745cc0d14a2b8a0633ba514c4eb00a1288e2138ecc9413282416a82e1184d282655482c915292816321848e94031dbc1f6948a93c73a3c786855f1e2d27563db86c723c527067588ee70436378248fc1e7054d1d36211874c8ccf4f9433346198c26186246dcabf07922a62449d36101f10b1606882c490473e3465f44fd89fa2dba30cc6190dd11c1616b850f0e0920368e2921b1f9d1e7e1b38fce8f3720344844731a65a3caa253c4a70d691cbe3a092b8831b05640c6470985a6401a371c6fb1e4d1b4630b861d0dd11b26a91854c8d3319643cf435b82b60de42e190930ece45543ec8f1d0f3644041ad46758f9a449a29ec5a70a7918fe9bb86508c77146c59145958da252e22bed3bd0cfd151627880508a7b19448ba83a289c745d483443dd8f8247f489f415d82ba0f7469240b180c216342ef84e3016114c618e83212985079e01e81e68a131b8c076853109da46f42ee859484d309a45a3891f19c10c163ee8111060a27549de91ed06f20e0c1c385450d9a1cb429e8361299a19fc5f38c3b186e30c46178c290a12178c33a875b21850e961d2857d050e1c222bec8231ed914f608891ed070e0e0c2a283050fba14f49a086cb0e5e1a6431d92148a8b508c08883050fba030c91f8bb90a86104c05f840b138e19fc4cd4413817e024c2e0928f11de5472088c3a90fba044401e840ba3324fb43d74111881604441828e9c8817102c46d81111d35102e3ee840b240628044f1811105063a82088c40b11b61f749018a0113c60444140857c8223102c18288db0fba480c50089e31f6618ac4c086c90d6e4d0437580ff1412044450280290e6213cc2a285430a621c34981841508260d841e289c108c618fc44949c19fda0a1c7d74893982a304c5838c11181212642f1814d0972224c42c833b0eb21eda398c30511b61f74901840b1402278c0888a0500523ecc504862b13021b249a086eb01fe1cc4511863f28d22702511c45708ca118c9818ff88c7f012c329941a82231f7490188db060a3ecc50489810d924d04375811d02221054209873111ae2704761862b050e39bc384863f08ae117c9818fec94130c1410782271382518c502ce1f050e38424f1c30517ce28145049007041e089c7cd89e31c4528261828221043e082472389e31f5928161828f851ebe08b410a8e071e96278e08e805925561cc24ebc6650cc61eda205c7dd060a102c4f184148817102c8f64823874a0a0c7ad47099f820a047f7440b860a236c3ee840b0cff47c433f92bf1fe919fe9ef82831ebd102e4eb94b90e121b043ee9203060a102c5f380dd104621d2205c4e90fba4e74205867f1386266c31144e98842108c274805094030c143ee80350829278e12690f493af1c744eac7dd0f55271e89787aa91b71f749de87aa8b27161c2c9459f8bca167a399c8db0f551cbe39786590e65270e3a787a8938327047c782811f29270614682871f15037606e8eee82f305e458f498fa3661e6a25bc50b084e12da4c0c041131e2604774498f80823b4a4c0c2811d5121e632a91cc8be3169c2f840b3a1c609dc13a94250166242a3b8c2f917cd06de1eb81b686a70d4c2fe43d38a36422c83442f985f2102458542f985f20dae0d08297076d0bee17d8a830a1e29fa17dc51b0a22306a17cc7712a8a0be417d82f306d50dee54791e713020e6c762436b980629ec5f5898d17ea0f4c1b58bf313822e2c43c8eff131e0dea1b5c3d317ea2fac601836b171627063e987cd1802301428d81b687a72fd45f583d307ae2fcc1b58b8a836f035c0cb81b722f644623b8d54508210daea0f816303860dac3b89106937b26f411182291eb926f67f3821f1ecd26ee076908e936746044d949b98f821eaa2d0d2910b4122f637786f71dd10cb613c937304ee06ac2ef40fb81f60cb445e83d307b22f3245ec8bd178926de27281c487fb065c1e581f707f926ce2df87630f9249e2234c5ad111a2074979846891db0fac4764997932e04140838dd4932f37840818e4e932b18ac113905e8b6b16d42cc4347868e16624c9c5031e5d1b5e6e786d7175d263e1948eb6930b2c7c5f5836918b926068f38ef28e9b1084028874d120e1b8c278496d993a2a5c1768c6c91bb) (ReplayFast.packedGroup 6 0x480c29287c70b2a52e420280bb0d8e09f420383850fc60c743b682d105a60ddc5d78bbd171614a4401924b175114a65788afd11ba27821bbcb8d17862bd2169ca6b14da298c53b82d314cd0b46203876324061c249b58791176e1f1c1c2876d27220c743a587530fc602eca5c86c704fa1b3c2928405078a165429482d106ee33043be876b1fe91df654c82d917d91dae9f08eda86ef0ddc600876b12ea07b4635437782a6065c988882921aa2074460837705f62444584906719e10dde0a9924b11662cb41bb891085a34c9c3e387630efa0b44606477d8daa2dcc5b64529956e2ab4555819702a61ef44888abb0a1e2aca169c2d313c1101e05d939129721b1c13e936b0e82149420283c50b2a1f1c901870906c20fc41c88d05063a101c4e1877d0a511ef63678aed14ea24d44998ae3154a065c0a989d5193e4d84573477d8f7a290a294c6cf0a521df469d8a15159234bc50b8c8913aa144c16c93610a9a3b923bec77d17aa2b345b48b608a53330455f852918e11df63ad87fd0b4e2d743be914b0ca11c26691870884b32ef412c8d089047297c53a47fd95962b347a48ac68e1302ec9c88379063a53341c183870a4a1f1c2ca936b0eda4654a5c84050d8e09f460487091a0e31ac41194d912e91c26202837907060e1c3fe8cc117e631743848cc28ffb10141bc8383070e1ff44728c051716169c5e948e5880a23923fecabb152e1ff453d4c098a4a10143e3838306f21db49c88aad17ea317c9258cb297a72fac4488bfa96d316a45b44bc397a62f0c4018bd08d6705049d386b285a30b4464447fd85a61ff23fbc5a900de1fdc834495f92be33d25aec95f1a611ace35990ac863b463ca02831c96333c3c37f8f108ffb07b43fe48e5840e3bbc76080dd04262c646fa42d1840e2d745e982d115911ff67cd88e528d2519c7da900d057a39ca20bc4170ff92b5656a8c091bb608b4753476b981e2a941758cae85a301bc16880d71bc21dac72745ab81b216aa607c2d105a62bb23b5d1d10ed5184e0ff81fd0c2644725bec01f16f9302e10a8ddc96fb004c005801b16f9302656a8221043e37ba54cc2d305d62a625ffc063294119ce6fb8c050ce6342a5c9cf271d7208547724b7d9a4a4a125b6c9c926c2332a5b4cc8d1a66301c68a4b6791ce33f25adcb6d0be51c26338870888f31e2423c4b2b8dda3ffa4e3c9c70cfd14562aa920689fb145428184fc8a2b2df428a8b6896031f043d44a9b9f52432a46ec2d911b9259e2068b930d4d11de3e18b2a850308fc23b400185020002209c0c508251fc6813896689eb13d43f8490da0ea243227fc4ff16cd23de07f88f68c4b156c5ad41658c4a2a6a033c16500cd0bd6a4f82f4951f13245474231829a08c2209d499082523761758b0087b71f0c1ed45cb9e3e221483988dc875b17342e583ac97fb07b41338f9097d30fb40df4be78b9a172c42f83ac97bf0b845ff4bd786da3ef25e6c22b04223aea43dc58521a2243a1edc87b07b52f1630393f08fe3109c2f287f09773109c27a8f2280eb1d6c03a4ba5841e383a3f8c4452131174e8b38cc08b5711142d585eb02a61d6c2e992d48e271c4c8c287f08eeb14842ff45e9888a14042f485af0296036438987f125aa1dd42e9472f8ece1cba5cec0d71c9d2e662839152921b24348374b4d969a33825cbc60928712b566f08ee7044e3a72567cacf15a92e4e96b938091b3349c8a488d886930b5c550434786920d1a416c14b10592e266f08ee308c63b9a5a6cbb300a6335a585cb0b169912161a58484970f12545764b81898e15425b7c29d16952d9e6aa8d5b1ac213d46b34b5b833a177a4c7d151131d2d3681d8e2d08c640d227fcd4909fd28a6210842314512d2e05491e8919f0aa44674b43801e00840a34b2ba4de1eda591c641206519ee05e91652665136633d84d91f29275636789d4962f2c5ca3b48d591aa3d5c70f82271fe12c5e32f945f00ca2c5a24ec27f04f101e624e804b00f12c860388de681eb03d476f4b1b88ae154202bc05721692c6601b8a588cf7136433d8f56962f018c89a48f78a3223da184c30901860c3a589c3970e752c467b882891f892c2e585903708ca38aa585c45f08c238ba57dcafb20852c1e6ff8e310512384a574cae920792bee7b782891f8516d62aa85b495d33f041448f6c8cf7083470f4649818619221d8c3b10cf52aa695e90b8838b4af40e2425b84b6198ca4140f59552395202ec0f500ba443216fc2df1441161e2c384f0813b027404f85c318fd2b7635080e480bb017407a4adb820e3c3a568cdc91b86157c6ba4005908e0012554c1011bcd11de02c8033023a11da46ac8d51bfe08b47b748d58442087c71744d989b2087c1048e0a8f2b133422b854a887b115c21e478b8f2a1e2a3b8c2530ee20c3a469c6b1115f0a5c9ca478b890e2aa4aa1809f0f1631fa3edc05904862aa233bc47d102d000611082a90c56194c33b88d311aa43fc41981f30002417a33cc70325ba50ca0eec1dd26c61f6a242c34d0b3111de457809d08ee121433c4aa980660474a354a919522246e288891a892b12545724a9b8dda514a54ac20722212a4e13f919895232a442878d1295232b9428a8ad6951f190c9814a8d840e48ea167c3f1059d28de51b8bc0950b54346764a6f94de2bda541c27f019d29fe8db904489ff)) (q (ReplayFast.packedGroup 6 0x248c2d486511182435420f940b293e2874509918b0a6d0736028861b0c3e108430681cd0da6131c2de8a29293a11e20e6c4ef063a01dc0e680cf00a246c43a188b70a3e527c19d83bb077a253c50b8a111252284c54d9072877724ac4a88a21143e286c54d90688677004400c8023003e527ca3f804100ed0cce1498f5e863b00848d8831d098e52742b6431d8fb21eaa16fd0171ec60a1c7db41cd85be0b94171892a82e30b4c2fa40cf80320144a4780110846108400f860d019e05c43e583bb0f9a2a24079856d09e2428c5c087b5019a527c03b81e9061a03ec7ac417182e2033c21080510776072400c801f151203cc4d8892326aa25c20e4c9b1117e008403b82cb059a24e20b8c0cf151215b40288019003e03cc85184210776170c90f8b81019a52e418640cf803226c4008801f019e00846118a890e9a03cc2b68551144a0c243e08923139e27d45b18970826b1f049938763018a26e43d493f30dbe4c22056c6e12956421c3e689b9264e1d2c3548e7680ef02b409a817105fa01dc528939105ea1c2457780c50122073458e4077826a2a1c0e4813502e22a1c03b9391012101de0b892ad034245a461a80770262240c3a087a90f8230ea0e6c7c1264e26e48f087a882e304d4543807702e2073461a90731182435418e899f18564c4461483dd24061db218ec0ad161e07260e4831d058625a218ec565172109ae21285610e8211043d641cd933623ba09ac135058605c209ac13507ee073209ac13504d6310c5c881cd015a2c740d0807722d230d483988c121aa0c72135cb91039a09ac9c88c2c84d730a49ee8c1e83e70f1c22d41cd972204d40e68c2b187601dc2d3899f1852266c31f83d513ce30e482c8c34839b30ac09a807703e6146c0e68c3a83e701dc9018c2d079634d461c876f0f4e30ca0e6c1b7183d04d60568b0f172201dc07f813503e607341358c3520e6230486a8c29063b4b3460f426b8aaa4da461581a104d507360e683cb00ee279c61441f3826a01dc616915d0f9a05c41c38411078a266c4cf8b91185230ac87289e7186905c60568b0e826b02b409a8381161d04d63e0932713722c8c3548b0f1a8a523c2e182b9131d02b609a80ad02d20fa447e840e826b02b409a9203185904d60b88c2b026a07cc05681c9063a233443983331872458c5c8433385da10045c889a10fe90c7605680770b5241cc2fb906920c230d4282831d17363154628819b0a290c768b1896920b10c563e0888083e701dc0a588a91c12435461d88c120e607320e4d49d12d505c66158171015a01dc0e4814b1152435446090730fea073691b8b0082e330ac09a80ad02e2072693b8b9082e30fc403b814b234e22a409890d5118241cc61a85730eda2a1a09ad2db185502b618e80ad185204d40b88077185a1fec1f78f210f821f0c1868ee10ed6282451f8e0905b505c60d0839702e201dc18e8135185a30a41b285a905ea4ab41788131078a47142c4881d147e2e3c436807a826b066c18e8c29015a072409a8c1e83930c746168c2906ca053405680770b5205a44368871116a20748c891c502ea41cc0988c350aaa15cc13591450aea1d0483c90d6826b30b403d84b3150d04ce439807a815b02b461440e3839207341994049809204cc01388590aa6053409a87ef1002215c07182ad0f0e0cea071c84300922164071831511620cec22381f2862b215c421875d0ebe0c5419981f3842607ca0b8c1d503a60ee44d140ad80ee0c7461681710b5241cc462881d238a04c4a018b9100ee16a46169073118a20748e2813306ca053493d8027118243544c580ad20ee254c1e0819500921e444304171863a30b41b2814d00ee16a461a80c50efa066c0d7813102e2207446285f30bc652744d292708efb2e443be8c348f2326644ce87e68f0f0ccc3ae83148efb01dc18e8c2d06ca0f3c2c48131012203142b989a71352314c82c8c5b0646309a18ed3910efa30f43e38733063a20fa3bec77d06da1dcc0b487c70b051df63be878713362e444cf83e523dd1e1e3be81691722066ca93477da72230a43be8c350e7a30ea3bec07720e64e0c460476d812230ea3b5ca8b0966308239ec7d911011cee1e88d348e130fac4b346f990d221c444c9191288d152e163854b0b291ace82486b31f120a2c7a946b3850e0a4c7ef406580ca121234cce47041a3eb2341c6831ff6400c37790048d071a0c37c86f320111a0e5958ffc8b2b41f437b86fd20b9152e37a86ff20b514a60ad81428a1b143414682931dd1143674e82911d510ea6a3d898086b725bc4b88024835706ac13883b8866b14aca5642f98e761ea2179c3a915222ae215cc7650d310a86a0393b30a9507fe19a81fe82bb0ae41ad40b1a93e0572010c7c72406008420a82f30eda0be4a5c82a101610ea648d83a888f334844838892880f48944a343a991ee356c2868d6087230324a754135826a04cc3f543858d6645a217cc02105f210521bbc68316610c6e043873c84fb418c01283b5063621da0c6c083031908667c2902d0446391a0b9c479264502c67608ead04163c2201ac2191d610086061803504fa1f6405d80c9070e23f401087af054605ca010c3870336500c3a987910f0e4ee45868021155202c41b14035806a09f41f08391058609f61d4827c85a7178c48042d180a62b9213ec7092722) (ReplayFast.packedGroup 6 0x3a341de8edd074201dc14b8ec68187008c68380c303822efa061c07b1a16024429280231a0e1f4c84b8ceb1b16340c29d8cf5084e008403d8d0b07be0f8c9ea8c230bfa4cfc79f951710f63ee2056c01118da008c68389f111122c541b0836f1a16300c2dd833080f7008c8a68d06804705d466f8023177e066c0618b4501b625b455d807b19fa07fc681855518da02b4668920719ea204c8308cc102662332056c17519be008c5df819b01862d1406d896d157601ec67e81ff1a06155463683c9240e33d483088cd039a21cc36a831508024bc4486402381862d140ba8cdf01b625b455d8c6d00462c5405640c38022036c55d807b19fa07fc681855513e2030c2db8cc1291a114c29490ad22d1036e0ba81ff1a06036c5df80910391036e00881ff1a0627c4938407b82ea337c636830d002207fc68189f101b62aec03d93af168901ee06d8abb03463304636817519be16a403d8871232250843c140db83463304636817519be036c28280c30df201ec5a241a3802207fc6818c6d02ea337c4f881a3168a0b0c5df93af07a234d455d41a3802207fc68189f1034609d49388bbe84eb05d466f8023012202b666880ad1a15068e2d484cd18da05d466f8abb01b614142fb88cd101e10b40868ceb00de300c0d1873b177d068e0ff8d030b6605d466f855518da066c0b183ed1d0e068c954827516be0f2466841ff98da05d466f9073119a21cc0ff82c3168a0b1466883c9063a25b403d8cc107da2eec36a81cc863b31b40ba8cdf20e6233443982c519a2212c02442c582ea337c63682c5061b25b41648048858b05d466f81ff05862d1483988cd10e631b403d85d283ff41cc46090d518da2efc0118cd1060607fc55d427598da05d466f88cd10e60b0c5a2807b19820fb43b78163080207341b083730daa0d646858b5f122643b418f41ff98da05d44f88bbf004602446688d0b169204d45a241cd919a21cc460884900f61004660836102c60fb450081c303d60b120bcc6071af505d60108ef1177e008c3e393d50e663b620aec3e51b0d030e1618bbf004633440cb83d526224a5486a8d03118241845a9815c804717b40ba8abb0046337c062895f22ba342a011c02302f22d12024c0c300ed008e0e68d0313de27cc1cb8175004601220e6c3f102ea2aec0488d0b039a0f3c1b292390b1107360ba804995760fc404889dc80470d941e785a90296179c8398023119210042c492951182065486a804912a505e60ba8abb13e23fdc09a8d0a82eb4e440bc81751a0505e666f817903930c546854179834245a43808b4482eb337c0bc8d0b20e64ab44628131103a240c410874102ea1eb466083e916be54cc14e883c82f300443b98cdf13e227743e083cf0f522fc43a5875116cd05d65a281752722337a0bac01113e20b0c0d08bbf079e45a46818bf119fa05d468587c1264e1b943d44175a7ba31b20aecceb1cae33d2056c011029627c48c594fb21aa0d841b788c1062a300c681833120e616ec6834051804202b40ae8379017e0e0c0f08175016e09d40bc8305004203149b5942900a105e6010884500ed05d61828021255a0684062845914ad057605b80ad017e05740bc87c7016e105417f87ab004205dc0ba4179802217040498fd482eb00848cc830500ee1a6c3398fea82bb02b43e3830513e227dc0e981cf0c2e07540108077082a1acc89282ff23a627244c689ad04ce19c47ed40ad8022008403b81690fb20e1c0ae915d082a0bfc0ff8733015a05e44e489c517fa263203ec01100f904d62e180c30269033e1618bbc80a323bca0840238b52052c1e78365103205d200fc14b079e0d949588952803305341b685ca802318340088019004207a4a4f8077293a186c3e38525039a52e44e384050da652ec263856c8033273c00c830d039252744f6899512e2014c4ef40198392107c9b4894907e20c3402880110046007c00c831d0122033c284835a863b0c7449140cf861a0dcc1f88091019e072418685490cfa132a18ed49f13960c3418e8e0906710c760e4841f26d22522067c1c9019e0cd4028430d819e27e20e4c31d293a07240088023003e00641ad80cf012227e20e4c40f0f86155c21185df03225274a4f833b063a0c340e480cd075507260288423084210444d881c90ada241c27984f1088e1b5446088c721aa485c836845b07ba28348fc892887bb033c2ab842106062d2449d893907ba03a429c892c88b7033c5058927036e27f2223c0cf22324e14524441192f6261c4c1897920e623344638873242e008c00c801f00222464067898903e625cc17680510846155c21089b1120e0f2427883a30daa0dcc074893d0a7225f2186c31d081e1f0c18680770032008ca4f801f002251fc2b5440f819e14d43d443f7a7261b54926860487bb25448fc891487770f143dc876f01f50eae06786db14990cee067853520f50c7606783aa839b3bc43a640cf8846033c210805123fe073213cc6b71371073613c80cf039a3e6213cc0cf0186186c00f82790ad201da067c0cf039b42fc02840cf839a033c4a441cda29a27d40e6831d019a22fc49189ed0676168c32888cd101e146c087892313da146c19d85a30bc20f7436a8b5b0cd21944466880f083e01a48bf83bb14510f7649189ed0676168c32888cd101e146c2a283bb81a2042a19dc9ed063a))) (q (q (ReplayFast.packedGroup 6 0xc485e468783a21a1a17ac2fd05e91b4e24e80208d9f04743c546cd80e228e2363c7cf24cd0a166be828505060a2c6db42859b5a0a146e346c388be119470a82871c011ace1468d9f1b4a0a446d0428d8d660a341498db68d67371c1478dac8d5f265c7728e59020237b234bc2d5173912c67728ee909623b8a346cddd1bc208246ed4687814a017c01244ad89b612b2251c4a305891a0e5cc880521aa2264623409b81360adc15f8ed48cf708747104613867e184a327c9bd0c9e089c7aa4679827e0ce463f83de8ce70014418464f845a26f20fbc1970796212c4348be703ed117622e8cd8881f16a468640fd8ec6003c99387a70d1a103c36a8cd919ae03f466a412f825e0092030c1450aaa04f4210806106c518a68cb8c5c8c470b341718c608b6b012453c45958e0e4b742fb41bd87aa06f22a5c6830a961bec2ca44a38946177a208c4110b69188678c937b1ddd148e314845f0c9e148a30fd1610fe5186e3b08765061a1eb223bc7d7110109fe13f847684ef09fc13b445984fe11620e4c27f113506ae13f81c880ef06ac03b436b86d601da1d4c27f07510e461c88076888f111c03b460f84fe1c2213ec27d00ed18365be80768043008403b460384fe4bf22ffc27f290d17d613f8b4a83c709fc0f145d98d9a01da20fc41f00ed05de13f81768ba7247c03b440b84fe102a2e5c27f0e650cb613f832c816709fc05945bd84fe4b8a2c3c27f28f50b7613f82dc8aeb09fc808457384fe1aba2b6c27f2611054613f81508acb4c5403b455984fe524a2abc27f26dd152613f92b48a8b09fc4ff453984fe4fb2178c27f05e114de89080768a6b09fc429452984fe4cda1c3c38700ed147e13f90f48a2b09fc751450d84fe43820edc27f03b5142613f93ee8a0b09fc96844fb84fe43a2186c30d00ed13be363807689d309fc83242a5854a01da0f4c27f03d10a6e14d8076853f0a7c03b42a3854601da14ec29d00ed03260648076852f0a5c03b427384e601da0f2c27f03c90c1e13f8306861709fc18544d78d8601da17bc2f700ed09ee13f827a899b1b3c03b44cb84fe243a05cc0b900ed0306060807684e309c403b44a1894201da25bc1631d0d023e047807681cf039c27440c7818e01da0c4c0eb0311108e065842288070b841de84028967068495683b7076a4ef49e287ac892b10443ce44798d0e35f223bc03b035a180c96f445b8042440c010872d0f59001687f800488b302a448744558a1a3c4c750828f1dbd004600884d688970044938438580220e121c8c0110721111e0088c96811f0044047427d802209f221cc01126ad10b600884768847004433d436380220d8a210c0111551071600881c4883f00444ea4411802246ca207c0111365101600888e687c7004482c433180220cc21efc0111fa9039e00880e687bb004499443d580224af21d6c011267903ae00880ea875700446c3438f802217621c3c0112a7d0e0e0088a4486f30044946413d802204f20afc01102bd0db60088c5686d3004494441a5802206921adc01126650d66008926e867700449b043398022459219ac01122a10c7e00891e2863b0044856430d8022420a162c0110c4500960088024854f219c25b41e1a3e600841fc87df239a16149778439280e01dc05f811f03c2271a150c2a11f020a1c7ec42a185260a2c7a8421984320a8411282271c510a869148f6884eb115c34b42058dee03920ffcdb11b7635ca03cc029041a01e20e6cf191d5a0a1c76c41c98ab24b7a0a4c1c90292073427d85051ac107365c381c9a4ae0724281850715c5072692b8ae10a3635720a4cd67092a14446af40178bfa161c150400f801e005c4e640db83a6075406d40239a4601da00bc01705fa27240118d2300ee212c4d6401785fa272400b896f0796052200bc871232221a442f82fd1392008c00b82c3128a16a42f98d2300ee0eb44d641498022005c438919120e6279443490d505fa27240118197132222a48ce81f7128a05244e285e318f64da43b789db08661152066c0cd00ed008e03d81ed039a0724011801703fe25bc0ae82c3138a251483a867d13a616cc22589ac83ff005c2d3800f01220f2c490853d1c1218fc1b08945240227120e6c1cd03db0bf44e441cd839201ec0e6896f05862d0ca0141cd801e005c04889210a3606dc4d641c993ee008e00886210c3a185c30793270dd2133401182fd16d9008e4d693270daa1f040e983150f561adc0d18077283a005c01189e513b60b5c2ce850f0cf1068e13383bd1f8d05d60ae89fa802f005c4f4415d8ede07440ea83ed02c60d7a00bc7c5002e41ea099d41d00ed036e0d383b8818719542fd401d854e260403b40178c42183c8a6849b0ead003e2928017001e008403b81d3039e00744c080c52851007690189c5135a005c0288945004201dc0e981d105fe10144c681ed06d23d0a00bc9ad1de224844b780d7002e0074079802100ee074c9c882051391003e182802100ee074c0e7800f003a4f6c42240bb80220572056c0bb00ed01ee0118d07015a337c3e9802101b62efc0618abb00f6342c61185fd1b164ecc2ff9525168a340c67585e919fa148443d93d519ea4cfc51140ad81b62efc0618abb0046341c61180ad1689036e00880c300f6008c68389f1235a337c611940324ee04c45229075071e0fac77e896d19a2) (ReplayFast.packedGroup 6 0xbd41ba85cb0f56331466c83590b8e099c27b8fd6803f003c00f8a9700862c7c0288c6105862e7c7fb813518dd010e0698c6b003e2a5c02181e118c1010e0698c6b003e2a5c00790c507f2318c63280e90896500c297836918d2010c5dc8c6681d3007c54b8b9f1fee31bc069914d18d5034e00f8a9701a61f0c03d80c50092119c63240d386e2007c54b87a90e82034c6378091173e49dc1ab8c5c81a71ea43d58641003e2a5c00793270dbe1d2c3549089058902ee36f87a8803f03a463580bb0042033463280d320ce230486a85a90a22178c05680c918c2003c00f8c5f23162e7c21080d10ffe02ec0108c6101fe158a00fc0e918d602ec01080cd18ca034c83388c5103a16a463080ff255a0bc4098896d238a14fc62e80d124122e7c00f882118dd03a62f680e918ca042408a828d173d04560748c650176008463080ff001e1b1c1619403019202b403d896d163e0e0c2108513078a0344085880b10de10041b9914d18dd042605d802118c2003c87c8b1f02122e7c36394030bfa01ec1c193b30b760f14631846b18dd042605d8109004601ea084d0f9163e052c0748c650bda144c0298c6f0212319c24c80d90ec64ba2084c0bb004243e458f929918c601c42d680e918ca17b4630805318de16ec28982ed021215c4634810f0bca109c403880908d2429c446836106ca1584236872f18b9042687c8b1f2532318c0748c650bda014c637814b026205bc40d90a7191e11dc63440e9819a02ee0848b9f0c1e317c074811501fe003c3639403017601ec1c1803b05ca0f940d58a47285902ee0748109173e183c62f80ff001e0b0c06580bd163e108444580bb25da318c63083bd16410426074810918c21f7c198807b05ca03a41f3909d21f2318c58f807102961a0c3ba8c6687cf03a407f8c6521f24ecc24d8b1f18c614143668c688663042463080e90fca43e49d987e3237e2c7c6318c6f0bd2319a084c2e107e203a408a80ff0212317c17a87c520f6291c426867e82130ef44168c23163d03a6635837118c204245cf80e918be065c1de83cb07fe0f6c03d410998d60dc463082e10c1e0b0c58f833118ca14540848c690e82467c6318a9b16a50cc61b882c3163e16a4630860f18be0ef42f18bdf078a0f1c314428d8fae014c63741158b0e0a3463583310c1e04545cf428d866203fc2c387cf00f60b94a9287cf148e4ef4054849d0996182414685571b3d0cc607f8587034206bc01d852881d30dc419840d386e22c7c1618c61173e418406988c121aa254c07442f18aca1764637874109cd04261b88c6105e2318c0848c6f09ce317c7048b9f06ae145462e84a318d10bc607f837118c2145c5a980711182233486a8873101e03341708405021a0bc45cf80d118ba100c9048c5e821303340848c1718d104261b88c6105c241cc46188cd214e21cc05e87f305e2109462e837101963184170800f20e6230446690d5101e10145cf851524120f9c27390f701a231bc18b810b021216fc84284f313a1128e066837118c2467c44187410262128c45a881d264a1d4c63744a3a33e16cc2aa800f105210145cf819b096e1d543a784a28ac7008c4b64515a0e623344398c5f018a0334201ca9706e231841618b1f05c2100c178837318ba2684637411586e20cc406640d3963e034c08a85d520c2230c43385110bc6145421284b48a2b175483088c310ce14442f1936918d242a4a8984b881a741844618867135e26ac08a85d50326034c017906a822b0dc463090611182435483b80e998ba0dc4630811501d1034e0698810803f2e7c1b88c61066203346329519119a21cc462881d118243542d4801f022a3172273c3710a2a2e7c19884e68a2b14541abc37118c20dcc0a6875b26560d5a273c37118c20dcc2738b9f019a052c0488c65152e4ab4098861489cf139c28ad16718b9139e1b885a902d20d7448480492322033454b91190a223192233c37118c216a4a1988cd10e6230486a862305e231742028b9f232e0f141f384e718bd10161b88c610662462c62f42f198c20d9420083c5078e0bc462f4371801e0dc405d8b9e86e30dc4059c0b3001e1b7c9b54371880a317c0cb837118de06c433a8c5d0dae4a5418a8c68880b0dc48ae8c6e86e30dc49c88c5e86e301ec2d3920318ba0dc431f8a9686e31dcc02892030f8e29742c140b38fa20084007939126d61eac059877b0ad50cc663081b106622a5c0488c6f018a31941ed807b03d6231c90b86e50daa4c9a198cc6106e231bc08a8c5d079e0b8400784050ac610045f5836106ca2c7c2e18330880b054c63083cf10e223244c8859d163e4284634437198c20b842d3837118ba0f3c0a988c910b90dc61f482f0822b1d9c00793270f8226e436a87a90c822dcc3a5840518cd03a64668873118243540d883db00f6146c17680e908ce0f2c20783031152100458f8c6f0b020d841b88beb24024ea46348c630bc20454a8985ee88cf2334407851b2a62317a074c8c7242e230442481b107b601ec28d82ed001e06845af83e921ee54cc36a831706320994233894318de319c69b80e906762fac631856f27524ee21edc00f07e20bd401187c30f560f6c28a877b0c411b9628794f483d7178c92e416d82da100204dc1eb0135148e3798522892b003c24a45ab8fae1ea2280c5010b551b869d2801c8db7)) (q (ReplayFast.packedGroup 6 0xba617480cd001a0314523845a85d3116c174841288b7163c0664413839a0332058c7c501620d4a1eec33929d90c4e38b941485eb147c14d42df818a46ba0f2c037062608d430381e4816314ec3d491cf01620dc216ac47904fd085e3d285090af9005e27786c50166005c3608a470d5a15ac27740b38d5a13bc073811f0165030e0d680c281cf039c354835281cf1b1435584ef0d521ab4360860901ce4d2c2ab82d509de18242ab86ad0b1e13bc36286ab01ce18242ab861d08ba06741ee82f5017e0c740d0819b016e116c20980170d5a044c2338fc904a6085c486802307de0b7a233c6c10d8a005c184445d81ce187420988fd21f9039e9ec86c50c3a1b0435486ab09de1ab431281ab01ce02fc17940e789fe039c179445b8c4a42120f4c33902fe3102084c03d03d21824084856a86f315549a192210b6e0de42cc44598b6e50d407544058c9e1012228c3d52981015601980a500a910b625e84ac860f1f5c1bf837685e30f9c5bb8ab8827b02b409e838e85433ddc6f640d38bea12bc054806b05e20c1c286824704a2095415084c9098e10b46ca8d911b0636346bb80d31b1d10b689784c127410a86054806b05e20c1c12382a085e34ef422c842d1afd0a0e3a787550589078e30481e280d70bc405482e9004201ac22a803d05061b4a216cd9305223612141c60903d107fe6be8ad1050607fa213d0db035e04a49dc44258b522d0220ace5b1cbe1bb472e44098b522c120a1c15b0aaa05049b492010b6e23bca46814306fa061c02d8a2c880b389c70e8dfc83eb0944183404b80961fe40fa4403863e1efa1ffc7bf17761da21f8c2d707cf003403d419f833e12ac48543778b760ddc2d5874b011d03ee1e28bbb01f50f9671d885b1c710f86a1287ac862708d418943db8d520c7a0a2c009028a0e3a1c2cc7b26d20e148d743d98f561aa419a438f835e50d418e43758f8a126a1b8c7c50f550da601e860281f32c1c07c8293050e386a055cb1101550d66288810f1016231c830421b9f0a3d2c10d8e0686af0ba42a44179801a05e2167c2cf05ae0bb42da43318dc21ac4354801c860b240c55b405580aa009217fc3730b4e0f3400c42fb8f320bea0a3c1470f32051c17dc555019a0c02142c55508820a12177c22b05dd09360568024828f0bec01e85550ab616342c88585028e0bfc04b930b049a124217fc5550ab600f40a381cf0b1a16144ec916f015a021419c42fb8bb606ba0a8c4f919e5005e00b954502a10bd62478441093e11441b642679c060a1c70c4151a77a05420f0c33f0625054601080b3a7b2163a00bd36b0f4a1054320802105f602cc0d785dd0bb6500c3d293bd0c8200840a886c103c217fc8d59541007a005c36482670355078636080b3035e06740cf85dd001e4ef4320802102a20bfc08d811f022602fc0f0845b09da0bd43608611060a16cc2df8441282e123a182d08509a2539439e91d281671e949de86410042054401d81ad0a121e8405986ab0d8243f443c86550b1a372c6be8287060a046c08f91ff091a13fc6d143058c06099c3648da281670084284803b0f4a4ef43209223060a46ac0598dca85f7003491142f589fe06aa164c2c9059a2b4a157c22f055d0bc6174856b00410ba6204852485ab05240d542a18996364c6bb82931b09063619c85c303190a367228e2f05163862057d081015e0f52133c4f30292427c17941fb85f601ec60c8513150106ae7678f0f050e3a920b7cf7d0526415209acea51e520a4c787409d890e550c3c4809c81fb2ba407e828b05263d3a07ecfd3050e3dfa07ccdf905163812069c031044a148a059cd7d050e35da058c6410ad902ae7ee9047050e3e1a03ac2a115f50036059800c80d71ab43694023803e1b5c5d883d9196500360698023001a03f466e40438ab610e2006c0d30f9e335c01185bb0fc2003407f86c70a5a42dc9518bb314ca475c66c84f3167217ac66a814b088a16b438992d50b4a1d64453402381a6008c66e86c701a6008c66e87cf1699008e0698ce1004632d402192771765010e06985a70086007c00680d30bc62244662876f03f61172011c0d319c2169c00f800d00462ecc6038043829e335a011c0d319c21d6c19385a70bce003437582c3167224340a6927d19aa053c66b85110bc6418440185d12186307405588c1118604c4313874100d6219c8778cdb0aa6157c45890a5110d003603a800d01a6008c8e78cdc8047034c03a802317660034007809100863382011c075001a034c06282c30046335a03ac305001b01d453480d3155e0084058800d250e508c30140b181a62abc03a8a69004202c42c380d3155e008403a8a69003e02c4556826703360b0c3ee93b901a62abc03a8a6905860f845558a550c662af479f8bd680eb034c5578021001e06c43ee9391029e007c5568ab304ce01d455c87ab071e172c2168ab501f21c3427b80df1cd901d60698aaf24062aac0a9800f07c62adc0a78ab3229a4874a07907b157a2ac455a874100e904561138da68033053420082e910d221b44388859116a20748c883370f02189c00c41119e323cec1498eac821302a424e40b5816a512c00e407d870201f2074c0bb0801034e1ed82c30336003c0a787c30f560f8c360838f281a4ee205dc2d5003d01461b291dc80871f2405d4023803e003c08880230f86) (q (ReplayFast.packedGroup 6 0x335a236c0211a85112e0108ad2885700845b2440f80422fda1fcc02119890e56010839487ef008455743e38042336a1ecc02116710f2e0108c948727008464c4381804231ca19ac02115390a660108b24838300845ec41bf80422eca0d2c0210725068e0108d4682c300344b640f382121152049c093003102c62478018812f0cd43d4408b812e0062041ca7f0e422c2a03ec00f07c500661f381c1034600640588083037e01f4674808b0c1a06940798299153d03ce27681bf00fa33a42d480f30162068c191816110e2464432884fe811713b40df807d19d203cc1b280190162020c04583c507d610042718a70837f00640d283eb037e2cea058c01901161bac0588bb48033006466342df815a0a6606483d304ef034423441c180320bf450741a383460b0c0d241a38032068c0d29313198d068e0d284ed05c60064079860f1a5a2d640618ce905fe320200cc01919d201f606181a48033068c041807d09da06940d180f3078e0b0c00c8a310a362dc4028c051257500662768a5515be0d942d4875b003101f62f681a3072e01f4375845d13721f040418ce50a9e0be42819013053240020d2c08b1769068e0458bb5001e031427680f3078e112c0d18365038233a416985a90be6233443994d70091068e0d28b3a81630fac47689bb12263092045c07d011632da048c4d308d9022e04584ed01220b6c67681b1016201f437589b907fa1f0499382fd0f5242241ec40b181162ac2048cce9229a308c2768153011606c40d183650122236467280b115be014c27c8ad6834733a41fc8a5a8123022c674914d004232840488a9e811713b404580f3034633a4611914d16e24f7459341a389da03cc1e78d3519ca28c422e8cec81e701f465b408b89da01f40458ce920d2230486a842b18ea02961e88ac2811713b4176807d229a022c0528d2d1a2e065c1b29246814b13b4176807d10aa2c54a9c8d0e811713b403e839701160dcc58a80a5074608c463a40a589da022c58a807d079e31d2045d14d09da01f468b83651149020e28284ec80fb13b40458ce924ee029403e8169010603cc56f8bdd0a36052c0fb8d2d150a068a0fbc3cb081d03ce22e87c109a1020e03e80a5011649dc67484ed01060dcc0798a7109462f3a079c4ed00fa020c052808b19d203cc0fb8e09153d07de04180a500fa03cc640408380fa0294276808b19d22d7c0d083e9076e142495688d302620fcc1b0814b08122ac203ec0a50116020c03e41a3a8921022052c02124ee12dc052923119d9029693b84bd0346484c045927709da33a45ee8ca11a5a0f4405241a3811649dc2768ce9078a12f40d186d5264e07da0d1c3c503461f04045927709da33a40fbcbdd194234b4052c1f7014a2dc4207850f018e35420d1c08b24ee13b467481a305be09dc16b8ba7194232040e6840f164d09de3d586b7011633a438188f309a6464467292bb04ee02945b842df89da143c2818ce504ee2f746508d2d1aa207dc09941a38042022c93b84ed19d202445d38bcf05ae0fdc2878bdb0266161c0d1408ba60e4a7c94e87c5078a4e4c36a80b106e21adc8a68c2309da022c5388af717ba0bb41b983a310de485c38185130a0e2f6c27c8ce48117453467684ed011603cc54f8c8105da2152079c4ed06e60b5c44488551589022e8a68c230bda1bac2768a6f14aa2c9c5ac8a5309ee035ca6540838a12318c06b8ab080fb008493b876f19d21bac03e808315ee022c93b8af719d21bac52d851b1cc635c472c87c10a9e15445b89207164e06840db8b58810703cc2768ce91562008437582ed0a36393c72c854f0aa20a44211830f08a6020c03340f3804249dc5da8091014b0734676407d804249dc3b78ce90dd60e0403e8af714b6022e0488b710a420c543e08ce509fa2dac2ce808a80fb01f425e8ab080fb13b4674807d20e6230486a81cd09ce2b7c6e088eb1a5901f63b7807d0aaa16dc9b48c7b01e6029416f805c80fb2adc6ac8a2700f903ce2aa948d014a114c00788ef01e50e06674851b0702228c46690730ca24eb488c85770b92135467285150a4311745b84515839a35645178142870333a428d84ed05da203c08541cd87021f040e64509a4ee2ed2251c4a30a790fe61fc8a6e8a0b0bb455844ff819a2b5a27cc521172913de3e2813281870dc4061926689db008466a44e797ba069456f44d18dd633a4672854f132503be5d092e7280603bc19c44c18a12115225ec021096f02445da44ad81920932255c021148d128e1e48ba6893f0084670448782a616a41b2948088ef1f14300446d85ae4d6a235c71b0e3a11aa101c33f223a080a235d0391c6a1184820446983360712097c31d025d119e0108cdc834b500c00781a488bb1f0413b40b181620122205c02119690ff60108d4a871700841c54165a83205921f7c15922110ae61de83fc8523073c0e982e8851f496c3db90fd063d09de99387ab0f5219043a5800f0675073600787a9264e170c15c83d8822300841f7406b8afa0a3a010c06b004209dc088802104ee4ef40e6428f88160a441478f7285230a4480d440b9fea0a44805430b801a0c2a199c77f0ad10a3e1478f1284ef01ac010803d0815078e0f1827685230a44199445ba0763f441438f7c85ff1d6c17f40c3a806131c26080c28827104c7e682871ef5104e149828b1e99) (ReplayFast.packedGroup 6 0xcc31c805528da2bac075865c80ab322c2e08173001e055402a40e786160a8a065c7d7170102f632184c90092039c91140b59d42088478840a39e1e3c3422f8f10810711ac0414091891e2c2c00c405b8a960f9a008c00f016e02fc210811301da00440cd80c5009218940d7940d09d202d2025c3e51c6d010e05a85de8027004c17e8043229a0b22021c0130096010c3d6829d2a660fa400981a1035e0244051805b03023cfa02dc091157a012c00982fd034206bc02187ad053a0ee409484ad0bb2033402d9245096e15441798f008147004c02580430f5a0a74a9987a901221ecc17e81a1035e0ee409484ad015a033405180bd00b7016c1fb40bd834206bc17e83210cf1016e009804b0086016c0668abd10461eb414e9533078a0a8c2ec81a1035e04c452a83730b1228ec76e40a3a61a0c8479f944b097a0fbc0f4409180862c0202dc04b00260bf40d081af00861eb414e83b9025212b405680cd0076459c22880f1289614c2021c04b015a004c0d0805b27861f040258013034203340d787a10e8204c455e80910146208c4818ab726d2010c52a40a380b623b400940918e82024202dc741002606840d793c50122004c0d081af278a028c1fb833d05fa012c1c88129095a02b406687530aca4ee42e1807b031a4244922830f059e016c2a882f31b660d42051c013034206bc9e28741009654cc1b5829d0f5602441fb878f07e5024600991670096033455e8823034206bc09880950609012e00684ab0026068402581af042e1302025c013034206bc01d87a90f5a012c36587230a5214d416a404b80261eb40d081af04fe155455b8091017a05dc255804a8123004c00b81a1035e00ec91185290c8a12ac16a404b88f20a1429a81fe8043118c00c4013804229540519403001e004c02582f101222af455683f714d22ae41f38ab3070a2d440f58ab705a229ec46188c506fa4c2c853888d0b420062051c013004229541788091157a2ab40988141156e0fdc1618a6915720f9c559933916a2006416893a914f5004e048802114aa004c05183f680270a4421182db019a004c00480cb05d22a4c29c87ac819715d41f0827a81470a440108a5508460024066814f155a0fec18582dd077a0ba41d48dad0b79012e178802114aa055c0ad81590b16024455e8aad001e12dc0758423028a208c16980c907ee0ae4534402180420582021c1db07ed0086021804b0042066c17881330f862ab41f6816325f24bc44db94450626051c179817a8087012c01082f102661f0c051815d008612ac0b081630192032a0b0c2f107ee012c0ed40cb83360fb497c92f10872156c4db40438042032c00e804302c20fb40b48091157a195c1fb416185e204cc3d2815d009600840cd83f707064d9c55b84411d2e2b4446d8163136e4bc2021c0cb003a005c0ae80a3009600840cd83f7155a0ef405680c9099a08e4122804303890576025802105e204cc3e183f702ba0582122c3d5063e26dc3df423985e20fdc025802107da076e5598ab915560f9c191801e8147032c025802103360bc409987c3155a05242a680a3003a0e9427783a71afa37140bd83a107da0c946df40a385e204cc3e1804b0a9a05240658021033606c40488abd07ee0dcc255830f040e076c7e08f6d20321dc41288239207638b47d387ed0ca6028c4188e7b000a40fc6e284e483b70bc409987c3058e012c0a48091157a0fdc1b981db089a2ae20edc2f102661f0c025854d0292032c0488abd07ee16bc55683c9073a0e7c1cd8aa1154a2a8c6d58c9a82f735f46e6839b1b89032e06580210336173c4858091225e1eb4a1286e081970bc409987c309560a5a025c0cd052200840cd81af019602f421081db0a8a0ba2010c091157a0bc409987c307ee0dcc556817b00f60d2453a80cd077a0b8c77e92191dbe2adc18580210472094c122867d040e0cd46f38eb51e223a84193802900950d2690680cc82f7024455e82f102661f0c1fb8aad10460d2453b817b15c90d265568091157a0fdc27b8a730692215227bc2f101222af441183f7155a143c0fb8a4f05e2024455e8133104607ac46688730f860fdc556850f03ee0dcc51d840085e3024455e85ed01860b2448b829100a624ba0b0c933124a24dc48e8323125d04ce0488abd07ee1eac35b8aad001e3c641de8ab907ce04cc20f8ab30daa143c0b0860481230fdc8a689b90d6e4c9c36a845d15720f9c55a82f10122007a164c2c907b5134ea698018889b477495d444b889a006219ac00f0cae0b6e0a085b726920e3a168c2db15550b362dc801880c3500c2aa85b109361ecc05380608593030c164800d089613e42f68335059a13dc26942c989f2030c0068a3b09f22af42f6800d09fa2a9c16484f705a113f62f682d705c6014c27b8aa089f30fdc1e283e71846295455e83730b5e13b61b886b720f61d043e290c908021d64436886f0f6e22d490b86d50af21c0c33784f30bf2006221fc62d087e1aea1edc37120f619043e294f907b61eea273c03726a6255a0fac11b0039008601081f481f7008407d42c980420b22271c021169909a6010826885bb008416e41c9804207221ddc02107751356010890c89a70084567430980420c22268c021258d12f60108f3286bb00841ae40e18042038225bc0210a390e36010838c861f008418744a38042))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2041c02d0f5901d61a18340805b1a24239847f0072253403a938d013a1e943d08753005a020c26a8f08805b1e9400084ef001e0a0c326875308ae0e5410382511d5a3a44094802d1e6d0276055800f000202741c39117015a057a04ec5b32342003c00084cd09de3cfc1c58087013a1042055c0830166004c1f38001099a16cc27780ab09aa02dc17680bd05463f9205ec5130a3611dc67940b78002127c2518513204a3d9480c90290c4e19c441a40b38102003c1b64083801e00041c385b30aaa015c041407580020a9403a40ab8ea61252041c001027901d640b87ad1082021c3d083010b66073c1c7400180ea0004073808300ea0004359801d031e01d4000801d0d660cb2041c07500020ea403a8001225e163a03ac001021100ae26184ba8003000406280f28003000408f80830f5a21340158134800301d405480830f5602ac000802b1506237c01f80b301a61ca425540b381060d5c3d540ab823617d2041c075015205da03ac02b017e03cc006811b018a01d400b857301d602f432280b280eb03cc062811b017e00ac07e80750156020a059c00108b6123c00c8e17050e0a82055c1b50032205c06580008123131488540839fa24154145903a80eb1e1407e402b801a12ac01580750d5a02dc24e407580ea00ac0598019010618e4321811b0002024405584611ef20a1c7e540ab84ce0002048c6c30001020e0068083005501d69ec802b818a02cc00c802b00ea205c2ac811b012101d600c81f5000203e4230846500ea1ae420940918002024414680ab08c20a2c7e5402b805621343d6402b818a02cc00c811b022602a446980010f5a46bc015800d0f561e3409340b381e60314279818d0026003408d8151016605ca0a8c4f3031a004c08d81b5022602dc8628151213e143442241b58f0a1e642474173a44615cc5024151836a0f9c0b98150836b05cc67d418d81fe03ca010c48f00410606293801882e70f9c2878a2a82df3a746ed81011c9105866f98e611dd905769de8146829f170400c4133847e24fa094ceef1e5e1bfc79b40ed95b205242dc80ec820f101415789bd0cf6380a078cf291e561bc477240e583420ee2065ce170516032a069c48f003205bc06582930541032e471904e805700ac232845f1c020a4c71f402b81560a4c7bc8f831c0600ac73340ab9c8a1184828409188ca117c71f828b1c290106154801e80173b7c6f3822d1e210006005800100821e140654041800202ac46980910e2a010431c810681230004055800b0122047c38c84aa8157000400580ab0197024405fc11f01e502ae00080ab019612aa055c0010226047c05580bf040e08f49de8f1301ca034c71986ef1c5903960558001023e02fc457869f277a3c4c11e82070226002c78a80f1206a39e47d286ef01c902fe05f8f1881e33c4c089811f1e1e00ac72a40ab815603c400081290956002c048863901e2020a094c0ab01e2072400040ab9d42000478980ab05123f1c094811f06ad04a678982890002002c07c8fc701223f043948133022612aa083c2e90ad903c600580010e4a1c7c048400b801603c2079c00d0955002e01f800b01e60314082d10b0c8e1eb2079c55500161e6405b8ea109961e5a078c00d09560002005c4c90c8600340a7400181e6002c2648643029e2a3c22085b30aaa003c9ec857d0e36000439087a50636029c1d6406b89220062005c0f3001601ac041864501cf4ef42c74083818a03aa035c00b01e6020c00c8543036a1a2c09493f7012251b4035400b820e004c07984c7021204147f680f101e605747f88f571c3e23542638017244619047f9800b150600ec0ee8e92801703cc6d6800b01cd057626386390e3a053e00b922281e31c84078410780263c3c6f381071dbd04a604893f70a3d049e5cb849c820b0b9416582e1001a0e4a078c0131fea38d4035810106d239f2073c4c72355034e7058e331c5a2b746eb40cb8e523c6205ac3e701430bac05040a39bce377c3878def1be637c435286fb087d0286176840e813f0cec278405597e626141f3840f17f62c0c1918c00800302fc073877f00263b7c750800101ea04a46f38adb0052131c39082dd053a3b2402a8f110c564abc418883b21fe22e445d88cf1d6a213c78a86f5055651543ca908c80ab02fc0738edf002600046f38adb0e420b7414e8ec90192131c09480f50efe3a8494d8f0d038e20c402a8457090611d4214809f1eea51bc78a80051d69027e6c2878d0f12278c00780a10b32027609384ac80ab1c84065869c800302fc0738edf1b0a004c01980010e36015472a8105013a3c3a02ac71b00660154a944001816a02fc0008019013e028c61184c70db902d605f80011e1a1dfc7508f110c56039c76f80b508ae034c06680ad0852071c41d88bb28aa3c5407887a513c503c63858d85017e03c42168ac081e33c3c97d81fa81a7039c069814680033c44019877f1d42039c76f801309922a3c4a68b6f08ae11fc7648f0f163200040828eb51caa07441c29528817f03c40248147017e4ef422a40bf809202fc1fd41478666163a0a2c58b02be4752099cfbf005639aa094c77f09b22354a378793025204cc70f82231ead04ce114821d1bfd04a67128f61043e3f82078c0b700920c246c2872309960102076c88b21be22b2075c0490166488a02acc8b0b82) (ReplayFast.packedGroup 6 0xdfc003809d099d01860308cb282934534003406787ce019c0308007008a32ca033c3f90072333c176807106b1018600383f9229a0522003c03907f20184003806682eb004406480ad04ee4c7a030c06100cf019c659406187ce01841fc8039029206a417689eb059a2ec41b994030bf604c427987d5103e2074405886d02161d14200406180ce0fe401c8a191a2a05241b2817517aa500c03083e7026234e464685a3101905d61fc80671a2a00e4003c3e7035205242f680070071019e66983e700720fe41b985af0386019c2f6929f078a05d402984ed05ae320a0bac067253e0f141fc803906e616bc0ba8ba305ae13b2033c03907f216bc66781c302ea019c5e8841b118e485c462881d116a143c4bb800106e61dbc5d182d7089a0f1407d86d50c0a34dc35b8b8d0f5a1d044789325026206bc0ce84ac80cf00e41fc8ccf00020dcc0e1814b0092032417688890d261fdc20483d3190626d45f7813101a203641ac81af190a01a418e844b00cd070e00080cc832b16a40ca40fd81fa00b400c41958ca20f9a0bac32702ea0fb41d54047859a011a0c8c3c509da0f9a01ccb370072308c66741678222515c0118e7e80732cdc0b380390322003c0a18ccc8073003c01c9073119a203c03483f902da06bc019831d010a145c05d810e807304c401c811b19920ce499c808482cf2cdc0b380010329059e0b39073119a203c1fc816d0a22070c47f801e83870b0c5d841678236003c66685b7286a059a0dac72b024106560668cc8832317b41fc8cb3029305240b6c001009105260a48ccf000206440b68bb103120334169416d82da334c1e78ccf032728c41f3419182da0524193810282db05b40a482c1199d06265d080d107ce146c176931e82db0c9c1fe403992061d0401c414982922cda081c00f028216dc16d9435071a062206ac6ed07cd01fe437880b021d001e1b2814d202a32241e782ed06ca100443490d5128e035442c80e310da20744358867029a40541189247032a064c2ea85cd032201fc000916d245e05b42d1806d0206001c06681b4800f12e425a862f0832001a0dad14d1a6506a61b283e703520f3c0a481b5026206bc024819105c6491a0dac1b5245e2074436950b009106d62cd85ad008f011c2fd41498292333a0d4c011176105260cf83e7064e007c16b82ff002205241fe8bc0833f00041f382ed0a3601443fd83e70a360bb402883c7079a0f144da82de831f000416f406180c20eaa07fc0ff1635026607f809882ef03fc2a640f781fe03da0b9c0ff1281048607f830e8027048400940e581ca004a040c0810025024e0498012818f031c00940498092004a08ec11d002502e605c8012818303040094117822e004a008c0110025059e0a0837882cb00041bb4151846a139a058ce81016105261e78486825f06741ee40af83a602ba096c001088d04ae000841e812300fc04841298466184a093c1e3053501160008044823f0004186411b800202b203bc00100ed044e00084cc8213115c21d410588ae1a6a00cc493003103f6245801881f3123400c40f3886e0062076c47d003103ae23f801881cf10cc00c40e58a560062069c46f0031032e3428018818b10d400c40bf8d02006205ec489003102de2408018816711ec00c408181020062042c085003102360468018815716cc00c40a7889e006204ec5bf0031023e2ae826a810f095c3674083801e0f7a03ec001011d01ee000841f0f55017e10d8699044e2e9202ec8750e4e2b52025c6910031011e00c85410025011600783068073000425040278a66006200ac301062a00540008301008a21044aa88170b66073c013831b0279009e40b846f002a000401c8f3f0602073c3b78391222d005601c8301102e16cc32582fb039e00b4000807b002a19dc23886d910821d3c3a9868f0d0a08dc18682c5088e0a6c0138599008e17743d886b4808f00b40e78817002a1b64420868f046e1a1400083010e9e0c3432582c50ea6111c14d803900f619dc23880270b660bec2cc80472166129c02583ff00020a6c1aa84d50f8a0174324814880bb0d547d08fbb201e0ad480e404b8602205c2d9847105f61ecc2cc404783421ecc1db402785f6192c053829b039e0b14103804502be009c0d4812d01c9009e17d80a7008a073c0af84d507aa165c34f8301102e16cc01390b3094e011c324805c808f04440118fe32046407473a82051f3d009e02281cf02be0f542cb8301102e16cc17d85dd0256059c896864909d603b478040158602073c0008015088e01ec016884113ae098200ac1cf0602011440b85b300f60bec01686d910821e9400a84bf050616cc18d805b063a42ca00ac02d00f61b64420826106021e840e7864b008a205c01c846f002a073c2d98bff071d005613085b308ae199414187a50106021c0cf86650b2e00043d887b30ede135400a827d07fe04ba00ac76f00fa165c1038001002a011c02f94d522f2070c87b91db004603fc0259023203e408474a802702c9021e3d28370810700043a9861b0f3901ee000829e807300b41808817007216cc0e78459030d00e60a08300805b00b401c80010886021403d813b001e093203dc02d0072110c042800f06b500b60168039020a00b49c680390106191c95b87530ace1fc4043839504d2003403d83091fd1021e000800f010e)) (q (ReplayFast.packedGroup 6 0x2477281d7007a00fc2208837087a157443288f901963cbc3d283c11e5a002c31a874703aa1cd408f4003802601040d58ea51e4e18ac00180091dca007401e84410c86132401f843d03b220dc47c802d23ca3cbc055855d00823a94793862b002e1e9407e8f2d014e1d1c39a82c48007004c02081ab05463ca41f38f270dda3cac79792cf002601040d58ea51d9e3c3c1cd83c110c621848738847222a000c137404f83560332020c001053e0102010cf271bda008479140419dca015c1528f29007a004c767804f046e0102027cee500b60f9a020c0411d7100de10682271d7243cc793403380f23ae2009c03300ae03241f380331dca015c14e8f2905363a94318800900263c3c01b94451e5e0e5c3da932d015e0fd43f48ded077e50da009c0130067234c7958297277a3ca409a878501aa3c9a009c033015239640048ee5002600f402b829b053a3a947948089106220cc87f885100b23ae40279451289e07c47958f2704ae3c04194832b1dee0ebc78d40599e1e08fc1218f011e4e016c1774033815239640e993bd1e5201840048ee5002600f402b82ad05660ac4019829b1d723cac78d8ea502660164121895d0662096c04480251dee0e5c1938123106101869de829711a604d47958295057e3ae202ec00d0241016e37e86e280af015c9de856a80af15a405483e70a1a00da01ec3e7014205b201ac2cd0bf5002e76783a11ded00260048207006a051c2e9800b00b6081c3bf403781e222f477586fd1e71002e00480350016007412780a28017018400482070efe00f400581050f260172005c2070efe00f401b80a30016002402e879300ad00f601e800b00ca3aca02bc3e705d6024c08e82071eea0e5405b4037840e1dfc01e80a30066002431c8061006a051c6bf8edd010e3b9405c80bd1dde1e4c34a865b0cba00dc02b817d013100de0498081017a185c05f865d006e069205cc3e7040e00d40a38519009102de05b82111d7e1bdc75c40b794c23c1a051cde107ce0bac05b4061840e002c00480a303ce0182051c207006a051c00480a30e36174a05bc035040e051c02440b596be001a051c00b01ba093c004403580160024103803505ea0186346805b80b608341098e9c80b7002c5208eb0806b00d40008009040e016c03080650f2625840518e9d016a041405b8ee3006218dc36d883910fe10bc14e84b0816b081c00487931d3a2584375871b0e223ba477586a1016a12bc9c684b0816b002410386bd119600c47458ee302fe4e3405b8173018d028e103800900c200d402d80650f2625841048ea507ce1bdc37e8eab1eea3aa2032c03d245a3a7a030c03500bb002c06e405b806a002c06e8035007a002c7598009040e1e4c02d89611d71016e0048035007a002c75987931d62081c02d8f7507ce1bdc75f405b80163ac475e86fd07cd00f6005803d1d62087474c403d8422082c74e40358012081c17a400b840e00240f380090cbe081c0058e9d006a3b7411194651bc100de019815b02be026405c4035801635fc004865f040e48eca3b94650402004c032805d04d9002e004865f040e002c01a9465002500d6546800880170024005801d0c72081c0a3865f03a21f6c38e83e7227a09d417580e5013a02e406088750f121e4c01a81450ccd00d66b582291b05004e35780128017081c005815d08a9002e0058207001248ec32f804928ca05bc10f821d1bc9002e10380090cbe47d4004824121ee002c0048241040e48ec8978455009205bc07a821f006e37a2005c20728c2002610380350012002c56a803d14fa0184019805903a2007405480250ab6516c02d4061a77a0182037c03300b2074402484ad063a02640bf94ed030605f419f873e80c3002c56a8009007a29f401a81330016002401e8a7d0202019a01ec21504123a9a01bc00707320182005c2070efe00dc05a8035040e01bc005844911ae0a6c033400b80de00dc05a803500160a6c0998066801701bc05a80090016081c01e829b14b2028c1168f311e6a3be40948ed080df081c4ec4037801200dc093820700dd04a61d086a5087d00de0938037152902d60048035040e184c09380372222081c01a8009007a443c30380b50252049e093822d181504a630586070405049e75d82131bdd02d60048035040e0784037c0b507ce04745c986fd0dfe3cc2004c0351dce00244e08eb1041e3a7401b82072222083c74e824b0f5900266bf8035040e0404004834500ce48f456a805928b64ef402dc28100b500260808edf006a081ca3181fd28d22b540048eeb00de1dfc91e8a591dd21124a168eed0d4210fa080c035040e0cfc094946315a901be88981e509f62e24035809d029e069201ac03500de3b9c76e822f02023782037c779040e1dfc0374035806a2f3478182151d6500d677380351db904060a8877880df081c03781010df60f9a080cf03045208446f78ebb00b20804331844907cd01be782822b1e61019e1bd83b3000d01860308965228d01860e8806100b200cc093912f0152009422a812f01320122030ce511db6378c0808127225e1154024404b869a0cfc1a2834b1b1212142ed8d851b020ed41cc8007800e05b201cc50f07cd001e01c8007009601bc5fa404b800e2fd401c83f905ce052466783e720d2146c466880f021d001e00080cd1992001c033804b00c2) (ReplayFast.packedGroup 6 0xf9a08cc66b07cd045e0e18b74822b070c678411183862f8a084c1c316f1041e0e18b3c820b070c4bf410183862d3a07fc1c31a3103f628583e681f7144c1f340f78e060f9a07ac66f07cd03ce0e18af881db070c67940dd83862ca2018c0310133070c67b403187ce0dcc17680350132500c0cd813100620f141d1886d10de207440585d72526042a04cc0dd01da0f9c2d7837305da01dc3e2809909d903b60e18bc7162a31da06ec1c301ce00d40768d191a3603742d485f7178e231440e80f681db0f9c0e180ed0b5e0dcc0b4803501e603d42fb853d118a0f1440e80f701b60f2403a807901f3016c21340f786e638242a3813100dd03d60e18be1162a3292079c1c307ce02f497884e125f103c600780ea81db070c1f382ed006a358c51e85a90bee230486a80ed17c60fb407540ed8386029465340eb831e0f9a073c035000503760e183e705da280c68c8d1b06e614f41e2818e81b7070c5d440d58386329a069c1c3197102fe0e184a280fb1d2c05f807c806b0f9c0e184f30a361464289803519e503360e184450a020f3c0a98e4116f1032e0e080c7838611b402981a2818b017c0f6828e80571bac01540598dd60162019c6eb0065030637580fe817b1bac0bb401b872e067a003c01b000d02e61da8006800b1bac00240b7872e059a059d269000d02be22880068157103400340a9872e03ea051c6eb0da1028629b8006813f12cc003409b8dd6186204cc3970775025606d800681270e5c17c40918c1a001a046c39711f502261cb9444810f4c4c00340858d4e001a040c39709a101e604a800680ef4a740034075a1ee001a037d2ad000d019e1cb910080cb1bac8154063834e001a02fc1a1000d016e18c800680ab0c5c003404b872e0442021c273000d00ae32c8930804f053c04980f8803b09c4003400b80160dc402d80b3001617f40568181004e0054a25802b2a5e0a8c00e402b888215549d0401d803a155402181ad0f4a4682011ca3301ae0364651400da2ce001a005c06f00b6039c0078385001601bc02d80e70aaa017c02480d3016600341f381210142008c01580551db900ae00783910ede1662011c00f07160e540328075068e1d9c1c8835e8017008c03b801500b602cc07580d301da01bc00585551e7e012c12e829700ea0d1c033402380ee016c03780e7018a0dfc01581a1035a066c0888023105e1e3c790402b80de003c00a805b016603ac06980ed009200ac06280e70aaa01e404090b107ce104409e806304ba0a5c857801f082a026c75f82bd1d5d0206006817680f302b403c817701ee0bdc44e40798aaa01e203bc05b00de039c02480eb002a03b413182f702ee228412f80f3018a155406980b300ee17740ce81ad063a1a1c41780630b321ce404f407989ba177a03bc05b00de039c0158cad035d002e03b800f00160cba03bc14112960e24081406f80561eb43238090807f070c3d0402b80b600ac01f806f0882066c06980b30aaa03cc3d2890b2342003c25480310f660d8a037c05b0056130c321805f009203b407580b309e6005404882a30aba155403781310f420504007813d158213740b780f502c218d488d8835003e20dc34b88f9177a2e2c579874903f20dcc9cf842480df00fc32184c30f4a20ba01fc4410546016c079802b07ce130c02f804901da03ac00a829d25861374037803f0d0e0674485403f84ba02847da90071c463d7c7cd900d0ce61fb2015c03f00561554024805b01d6130c0bb87250e424b0ca2b84d703360e9a00ec441003901be02c81190e1a007202fc04900b603b40758015040e017c024805b01da034c07580b3002a01bc00a805b01d603b408382070092034c05983e705d601946da8d9f044e35b202fc8d1036a017a037c20702421cac10c80651ba604546b74065890a4b9202dc049001a016c06680fe80c304b4373807a80b70dd401f80cd02110166270817680af0fac003404f91da001a020c3e9000d00560e18014807b4e840034037801e01f2019c249024100c601881d3070500c61d581d500cd009616c801e8037006c891807680430234042802480271f143db400b82b20554256400584aa0482001cf2f002601040d58d8f000a081c00580211e02000c037931c8007008478080050012010400981ab0f26000c15187ac804300844188847001600140048013008206ac7528ecf044a082c7938eb928ba43cc79591311cb1000e0208ea500063c8c0188021107221fc31b800d000a081c08284310aba105a010c0411d4a000c791801303561b6a005c0050012081c00680411d4a000c7918031002606ac7678ded0042083401b82231d723964780865f0f26474c89d8f291e5a256441888470576090478d400580263b3c787803300163b9439880411d4a000c79180130356071c4188847001a3b3c00291311d72396487980210476048408b4033878a0e6c016d533000d002e005804100263a940018f230c6e00c40d583c31e1d002e020801303560f9c17680488007004c020804f000618f4009804103563a946c7938d1bda002c00e8f29007e10f47978729005a2c5c0908032805b0104009800b003a000c752938d1bda00a40d58f290c62077c418884721fe3b3c787820704a608f47808eb903960014398400b802601040d582a300064e346f6863d002601040d58ea51e1e))) (q (q (ReplayFast.packedGroup 6 0xf1c00440398072004a02bc3c9001101461e88008809f0f34004404d87e2002201fc401001100ce073816c8053004c00480bb01f639c4019804d016100160098009017603ec738818d0026002405d80fb1ce201747328e7b00520f04002823b10c63a0c51a8e688053002400980fb017639ec7388e651bb20f0402e802910c6081c952400980124534009816d01f6002422e805a807b05cc00940278026037c0974009802601ac24f802700da00e42d393ff1186231446690a7116a203c004806f02da1eb40988741007e04f464883cb00f24da41ae83808013004c00086b7093e01b401c85a727fe230c43385e3004e0a9415184b90012125c01e8d851aee366c3d28d970c6a20d2013c06b0362009c02783710195013e028800100ae0122013c0510002012402b80130002012435b805101fa009c03581b1019641ec3e28741112e126c215804f0795015e00985ed00ad01460098001004e127c0358051007201cc03e829880e7004c03580510072178c482801e80a301ac0d8805109a6032a013c013093e01ac61180c70b4e009c007816d02ee22441e540278026127c0358c2300e6031c01c85e30be2230c85385a700a2009c448801e80e70004009806b1846031c01c849f0bc617c44618073010a040c1f140858026127c611806b018e00e42f185f1118601cc0078143079601f60db804880e7004c039951302c101b603581b102f9009e22580e5011e009a035c49f00da06fc0098051001e0034035874101de1354233840b0eb6049a035c00f00d6014407783d880d7119c02887ad02261adc006806b08150036009801101f60224006406b8026004407d85e30be2231440e88b51186219c0cd81ef24fa493c4428131089619a4034817f00d622ac32a406d818606fa031c013093203ec0cb81b30afe4d62028c05106e241ec3e283530226126c04d875680a305b4028801280330064005806a805f01a4038802e80af03f4060800280a303ec02d4013817e00040098048809f065c1eb8140809b091c02e4043802e025a01dc3b1219e10b201bc0bb1db500be017807d0f5100be0358593014e1d2c01b401d803a0b0c1e3801b002602ec061804306ce05bc437802f1016256c011c19b006a046c0d7803b0046042a021c0c31a1100c63d5807b0d6e1b5407b402f8eb621b445a812110d22164071881d10d6429c4338035029a16bc3ea807f249e41e419b813900da046408e8737024a013420e402381a206f200ec01b0176008c04a8001006a021405980c3003a2cbc65880c9053a02bc3d680d10e82042c3cd90788047008c017836505862d1a017c0b3079a018c19380010176015c79f80a080470f341b3814710d221b442c88b50eb60004027808506220cdc5aa829d2a21006e00980bb006a178c00d8023078a0f1c87d800102e9008e0b988cd10e60c9c05d84010586135200dc013017600d400d83c5078e0f3c1e68bad06ce1d6c093874121f6000401687ad00861adc08984030daa048a00dc0130bc6064c5e08145003d004e01a80130062008c00d802f03260262017c3cf079a036a00dc02f078e006c0c9810903124cec0ae402f817600bc1e68051032602cc084402f80ae025407580b301b9008e0178013006a008c193803508ba021c3e089b9160202f45898dd1011a404a018c02f01d9008e22e87c1017a515c0118e84805f453401780130176308c01880c3020a03cc08883db0b5e0642017c013229a308c01883710f8a044c0a980bb29f600ba018c36506ce0422017c6b7017600d406286d501ee23a447a90d510e64b3442e80d4802700c4017809d0152045c009930701e5004e05d80350ede0dc403b80130d6e037436a8303104a03da054cc2301d9027607f8c23020100be01780d280b702f4001402f8062041c017805f001e000405d8035039a02d4020807901721b5408a815d02ce016c02a859d119a231c0ac880f242e19a407b86b70f5a1d043ab861f02f2191c256810f08a601a4231814f00d502260b1819b25e24be41f68151011201640bd402f817600d45f481cd013a31ec3d6811502ce00bc35b859d11822334463817121aa21cc90b80f70daa02a4200877702220c0c06a409d801e1d040bb802f839a2fa40ad80bb006a04540ae81670aa61674481861f11862334463813110e6203c90b802f0daa02a42008361013a053c0c58069021d02762f680bb018200d498f810f01a2008c03484a4805f00bc0008031017600d407b81590c5e02742178bf901ea043408880d701a902762f3887d10fe205447086bf0f461a8c44a8199026d00c607380310302030404e80bd0896034c3b3800f000205a447e83910b3106068a68030805700ac1f3417f838620ba011c1c3004501660e1805907cd00ce01983e6804b00941f340c1838603041f340bd87ce070c05e4005800a0f9a0bec1c309c505de0e183848147028c1f3417383d60f9a0b8c59507cd05be0f983e68137026c1f34167838605c20b0c2a707cd057e0e1825882bb070c169415996b60f9a0aac1c3149505460e189b682931c141f341478f3e0f9a0a2c63b07cd05060dd83e680f3070c03c413daa620f9a039c07307cd04d62bd83e6826734441f3412f8b8a0f9a096c1c3281904a665e83e6824f3d241f341238c0a0f9a090d1c707cd047e9d683e680cb01941f3411d8cda) (ReplayFast.packedGroup 5 0x1384055400d802e0054909800d1a3d005e0278010801b0054909816d177600340738be500b20144447401582da00541f680e7017a11740af4015878a00440b680151a3e11744dc8c79002e347200ac003078a0044503816d004a01b404d805310de2f2440580228023000c0b6802500d600fc434886d10de435445a9217002241e400a80a5000e00745f2400788ba4c9c0518006802b05b465889bf000d00460b68741160200740af400582d2000e002801100062bca008c0c30022018400a4007804a00d400340178d6e025200ad2770022000c00e8b348007001461180cf00e605b408f88cd101e009400181ed00460054039816d023e000c0f688c7242e009401c80310f82006c5d7401582da007c001800100f2017c0f68073023e231c90b80250072308c0e6804100ea00b405a809100aa1b5405080f70cd21adc3d68bc500ca00cc26f84db0182195400c401380ae007a001c07302da047c4668873004a00e4611811b000603040a780130b22165c0ad815701021b5c770803f00ba0d84045800f0cf20612009c16d184600e400180c1029e009400a818700d2004a00ac16d184600e400180c1029e046c039811f119a21cc012813b027e003c010801f0106015c1b0803e800f1f040184005803e011c003803d1182435400a816d0606001200ac033007a23344078039002a04f40724015800203040244007808e009c003845d0362057a003c00100a606c400a89bf196232a42e18b8324264c9c3e089b9039a2c0465586d500861adc00b802b0096001c33080a9025a00660108018802b0004024800500a606c401a80d7060602f441580b7113e07340478d68800b06c40b680d7017a515c00280150051009e02381b102aa009c22e8b7a804f011c597804d0362055413c802680c3039c22e80bc808f00042f68c2300a61f1483d914d06e21d044b18113002e04ac18f804700fa012436a896300c62dfc0308b33170a0c0c8ad809c80fb00040238c230bda014c8a6896320f61d043e2804900ee2ccc5ab92cd0166209c5bf90a700c202745c2404786e21f1461185ed00a645344b1812b0daa005c089831f0362011c269803516fe01f406c92e900c62bfc03b8b56806f013406b8051080d002601b8008803b0074004401b80360022059c0cd0011004e1ac80128163113400440af83ee0022052c0a5001102a627a8012814f28dc00440a180120524009409d8b3e004a04dc0e9001102668c58008812f03840094095826a004a047c1330025014e0298012811b04a40094087a3f60022042c4b9002501f624c801280e7178c009406f86de0022036c373001101ae1b2800880b7)) (q (ReplayFast.packedGroup 4 0x212004c0070f8a001c0018005001200341e28025006a003c025805d008a00c447488f521aa21cc04c80a7007d00260038005000600341e28025006a005474580090026002c7da8093067a0d3c00f8edd1d620adc8a6816b080e029a009c025001e00d4009800c801300940078008802709940094015804a00540ea81d328590056003801500ce41ea00ac025001300d476f800d00120e84009c0070f8a01ec8008dbd00763ed2008c7c50061003659f800680171f1400340018002001c001806f006a4acc2dd87d7001600bc0b28b8b006e007a003c16d006a003400380130112039c05e845d0021004e0038041002d00460028003004a00d40578013014e02c2003c00302da00340ca88cd10e6001c07380bd08ba0044036809b078a1b5c04f40118006006c0038195118243545e580a518f9001e0018005032a231c90b8025006a00441e280b1000e1352008c003004a03c2006c16d002a484c00680190022007463c40118032005490980210022027a010cd1f00a62f22008c05b002100660068015242605b401a8017011232c40298baa801b0054909816d006a003400b808902bd005e002807500f203e2006c003000205b4006805300da005c00a8025006a281c5e480c9015a11a4068810b100a202c44c886f011a026c68e80570066) (q (ReplayFast.packedGroup 2 0x30c003400182da001400481ed0006002c1b08001014d002e00481ed001a0f140128035007e21bc90b8011000d000e0038003001207b400683c5004a00d404b800f007e002c434807f0d6e06e403887ab09a61f5c67f400f800a001c1b0800100ee1352005c0030296009401a803f010e21ac2e685d510ce) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30217 : (runProg 6 (evenMask 217) (s30217,get4 s30217 0) p30217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R Z7677 u64 64),(R u1 Z3 1)⟩,⟨(R Z985 u87 87),Z4476,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5347 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6786,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z174,Z3641,Z174,Z174⟩,⟨Z1096,Z4794,Z1096,Z1096⟩,⟨Z1879,(R Z5533 u87 87),Z1879,Z1879⟩,⟨Z2662,Z7152,Z2662,Z2662⟩⟩,⟨⟨Z359,Z3859,Z359,Z359⟩,⟨Z1245,(R Z4938 u87 87),Z1245,Z1245⟩,⟨Z2056,(R (R Z5638 u26 26) u90 90),Z2056,Z2056⟩,⟨(R Z2861 u64 64),(R (R Z7356 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z607,Z4224,Z607,Z607⟩,⟨Z1449,Z5042,Z1449,Z1449⟩,⟨(R u43 Z2224 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3077 u64 64),Z7479,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,Z7744,(R u65 Z31 65)⟩,⟨Z1002,Z4576,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5420 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z6824,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3686,Z193,Z193⟩,⟨Z1134,(R Z4818 u87 87),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z5556 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z3998 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1304 u90 90),(R Z4967 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,Z5709,Z2077,Z2077⟩,⟨Z2880,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4324,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R Z5223 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2245 43),(R Z6314 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3104,Z7525,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R (R Z7786 u64 64) u94 94),(R u65 Z69 65)⟩,⟨Z1024,Z4658,Z1024,Z1024⟩,⟨Z1782,Z5449,Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6868 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3758,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1169,Z4844,Z1169,Z1169⟩,⟨(R u70 Z1979 70),(R (R Z5594 u26 26) u90 90),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u126 Z2762 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4068 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1389,(R (R Z4985 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2093,Z5761,Z2093,Z2093⟩,⟨Z2946,Z7399,Z2946,Z2946⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4408 u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R Z5244 u26 26) u90 90),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2277 107),(R Z6566 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7599 u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,Z4747,Z1040,Z1040⟩,⟨Z1850,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3816,Z321,Z321⟩,⟨Z1215,Z4876,Z1215,Z1215⟩,⟨Z2032,(R (R Z5614 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u127 Z2818 127),(R (R Z7335 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4108,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z5009,Z1413,Z1413⟩,⟨Z2176,Z5828,Z2176,Z2176⟩,⟨(R u107 Z3028 107),(R Z7444 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4442 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1604,Z5287,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3307,(R Z7643 u94 94),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z7682,(R u65 Z19 65)⟩,⟨Z990,Z4496,Z990,Z990⟩,⟨Z1660,Z5354,Z1660,Z1660⟩,⟨(R u113 Z2507 113),Z6794,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z178,Z3651,Z178,Z178⟩,⟨Z1102,Z4801,Z1102,Z1102⟩,⟨Z1883,(R Z5537 u87 87),Z1883,Z1883⟩,⟨Z2670,(R (R Z7175 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3863,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1249 u87 87),Z4946,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2060,(R (R Z5644 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2867,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z614 u80 80),Z4244,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1459,Z5048,Z1459,Z1459⟩,⟨(R u107 Z2229 107),(R (R Z6262 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3083,(R Z7485 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7757,(R u1 Z38 1)⟩,⟨Z1006,Z4600,Z1006,Z1006⟩,⟨Z1746,(R (R Z5431 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u49 Z2525 49),(R Z6847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3708,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1149,(R Z4823 u87 87),Z1149,Z1149⟩,⟨(R u109 Z1931 109),(R Z5567 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z4971 u87 87),Z1362,Z1362⟩,⟨Z2081,Z5720,Z2081,Z2081⟩,⟨Z2884,(R (R Z7384 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z663 109),Z4360,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1487,(R Z5227 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2249 43),Z6362,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7541,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z7793 u64 64) u94 94),(R u1 Z89 1)⟩,⟨Z1028,Z4684,Z1028,Z1028⟩,⟨(R u43 Z1802 43),Z5473,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3762,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1203,Z4854,Z1203,Z1203⟩,⟨(R u70 Z1988 70),(R (R Z5600 u26 26) u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u126 Z2771 126),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z512,(R (R Z4072 u26 26) u90 90),Z512,Z512⟩,⟨Z1393,Z4991,Z1393,Z1393⟩,⟨Z2097,Z5789,Z2097,Z2097⟩,⟨(R (R Z2972 u26 26) u62 62),Z7406,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4426 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5253,Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R Z6594 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 Z3295 127),Z7612,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1063,(R (R Z4771 u26 26) u90 90),Z1063,Z1063⟩,⟨Z1859,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2628,Z7089,Z2628,Z2628⟩⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,⟨Z1219,Z4885,Z1219,Z1219⟩,⟨(R Z2043 u111 111),(R (R Z5620 u26 26) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2836 u87 87),(R (R Z7339 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z565,Z4194,Z565,Z565⟩,⟨Z1421,Z5022,Z1421,Z1421⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7452 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4450 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u127 Z1611 127),Z5324,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6771 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3319,Z7648,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7696 u64 64),(R u65 Z23 65)⟩,⟨Z994,Z4520,Z994,Z994⟩,⟨(R (R Z1674 u80 80) u94 94),Z5382,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3658,Z184,Z184⟩,⟨Z1110,Z4806,Z1110,Z1110⟩,⟨Z1887,(R Z5543 u87 87),Z1887,Z1887⟩,⟨Z2674,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u70 Z380 70),Z3875,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨Z2064,Z5658,Z2064,Z2064⟩,⟨Z2871,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z618,Z4270,Z618,Z618⟩,⟨(R Z1463 u90 90),(R (R Z5209 u26 26) u90 90),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2234 107),(R (R Z6274 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3094,(R Z7500 u64 64),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7772 u94 94),(R u1 Z45 1)⟩,⟨Z1016,Z4612,Z1016,Z1016⟩,⟨Z1755,(R (R Z5435 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z6852 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1156,(R (R Z4829 u26 26) u90 90),Z1156,Z1156⟩,⟨Z1955,(R Z5578 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨Z1375,(R Z4975 u87 87),Z1375,Z1375⟩,⟨Z2085,Z5728,Z2085,Z2085⟩,⟨Z2891,(R (R Z7388 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z724,(R (R (R Z4372 u26 26) u87 87) u90 90),Z724,Z724⟩,⟨Z1506,(R (R Z5236 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u107 Z2269 107),Z6466,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 Z3242 127),Z7572,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7823,(R u1 Z101 1)⟩,⟨Z1032,Z4736,Z1032,Z1032⟩,⟨(R u107 Z1819 107),Z5484,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R (R Z7057 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨Z1207,Z4861,Z1207,Z1207⟩,⟨Z2006,(R (R Z5604 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u126 Z2780 126),(R (R Z7327 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4084,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1398,Z4995,Z1398,Z1398⟩,⟨Z2101,Z5793,Z2101,Z2101⟩,⟨(R u126 Z2983 126),Z7418,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4433 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5260,Z1580,Z1580⟩,⟨(R u45 Z2306 45),(R Z6670 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3299 127),Z7618,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨Z1076,Z4775,Z1076,Z1076⟩,⟨Z1866,(R Z5521 u87 87),Z1866,Z1866⟩,⟨Z2646,Z7112,Z2646,Z2646⟩⟩,⟨⟨Z344,Z3830,Z344,Z344⟩,⟨Z1224,(R Z4923 u87 87),Z1224,Z1224⟩,⟨(R Z2048 u111 111),(R (R Z5626 u26 26) u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2844,(R (R Z7343 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4204 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1431,Z5026,Z1431,Z1431⟩,⟨(R Z2203 u110 110),(R (R Z6106 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3045 107),(R Z7458 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z957,(R (R Z4454 u26 26) u90 90),Z957,Z957⟩,⟨Z1625,(R Z5335 u87 87),Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R (R Z6775 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3326,(R Z7655 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R Z7735 u94 94),(R u65 Z27 65)⟩,⟨Z998,Z4542,Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5392,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z1125,(R Z4814 u87 87),Z1125,Z1125⟩,⟨(R u45 Z1892 45),(R Z5547 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,(R (R Z7293 u16 16) u80 80),Z2678,Z2678⟩⟩,⟨⟨Z389,Z3984,Z389,Z389⟩,⟨Z1293,Z4959,Z1293,Z1293⟩,⟨Z2068,Z5682,Z2068,Z2068⟩,⟨Z2876,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4317 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1467,Z5215,Z1467,Z1467⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z6289 u16 16) u64 64) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3100,Z7507,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R (R Z7781 u64 64) u94 94),(R u65 Z65 65)⟩,⟨Z1020,Z4632,Z1020,Z1020⟩,⟨Z1778,(R (R Z5439 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z6859,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3724,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1161,(R (R Z4833 u26 26) u90 90),Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R (R Z5590 u26 26) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2750,(R (R Z7314 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4036,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1384,(R (R Z4981 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2089,Z5740,Z2089,Z2089⟩,⟨(R u113 Z2921 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4388 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1517 u94 94) u125 125),(R (R Z5240 u26 26) u90 90),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u107 Z2273 107),Z6482,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7590,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7836 u64 64),(R u65 Z117 65)⟩,⟨Z1036,Z4740,Z1036,Z1036⟩,⟨Z1841,Z5496,Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1211,Z4869,Z1211,Z1211⟩,⟨Z2021,(R (R Z5610 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2794,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u107 Z547 107),Z4100,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,Z5003,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5804,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z7426,Z2999,Z2999⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4437 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1589,Z5272,Z1589,Z1589⟩,⟨(R u45 Z2312 45),Z6742,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3303 126),Z7623,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,⟨(R Z1091 u87 87),(R Z4785 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(R Z5527 u87 87),Z1873,Z1873⟩,⟨Z2652,(R Z7138 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R Z350 u87 87),Z3847,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1241,Z4929,Z1241,Z1241⟩,⟨Z2052,(R (R Z5632 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2852,(R (R Z7348 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z593,Z4212,Z593,Z593⟩,⟨Z1445,Z5033,Z1445,Z1445⟩,⟨(R u43 Z2213 43),(R (R Z6238 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3073 u64 64),Z7469,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4460 u26 26) u90 90),Z970,Z970⟩,⟨Z1636,(R (R Z5343 u26 26) u90 90),Z1636,Z1636⟩,⟨(R (R Z2482 u110 110) u111 111),Z6780,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3351,Z7667,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7678,(R u1 Z4 1)⟩,⟨Z986,Z4482,Z986,Z986⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5348 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨Z1097,Z4795,Z1097,Z1097⟩,⟨Z1880,(R Z5534 u87 87),Z1880,Z1880⟩,⟨Z2663,Z7158,Z2663,Z2663⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨Z1246,(R (R Z4939 u26 26) u90 90),Z1246,Z1246⟩,⟨Z2057,(R (R Z5639 u26 26) u90 90),Z2057,Z2057⟩,⟨(R Z2864 u64 64),(R (R Z7357 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z611,Z4232,Z611,Z611⟩,⟨Z1456,Z5043,Z1456,Z1456⟩,⟨(R u43 Z2225 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3078 u64 64),Z7480,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,Z7745,(R u65 Z32 65)⟩,⟨Z1003,Z4592,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5424 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6828 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1137 70),(R Z4819 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1924 109),(R Z5559 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2687 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z406,(R (R Z4000 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1305 u90 90),(R Z4968 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2078,Z5712,Z2078,Z2078⟩,⟨Z2881,(R (R Z7377 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),Z4326,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1472,(R Z5224 u87 87),Z1472,Z1472⟩,⟨(R u43 Z2246 43),Z6326,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3125 45),Z7527,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z7787 u94 94),(R u65 Z70 65)⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨Z1784,Z5451,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6870,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3759,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1172,Z4845,Z1172,Z1172⟩,⟨Z1981,(R (R Z5595 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2764,(R (R Z7320 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z500,(R (R Z4069 u26 26) u90 90),Z500,Z500⟩,⟨Z1390,(R (R Z4986 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2094,Z5763,Z2094,Z2094⟩,⟨Z2949,Z7401,Z2949,Z2949⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4412 u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5247,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2278 107),(R Z6574 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7600 u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1041,Z4768,Z1041,Z1041⟩,⟨Z1853,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z323,Z3818,Z323,Z323⟩,⟨Z1216,Z4878,Z1216,Z1216⟩,⟨Z2035,(R (R Z5617 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u127 Z2821 127),(R (R Z7336 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4110,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,Z5013,Z1418,Z1418⟩,⟨Z2177,Z5829,Z2177,Z2177⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7445,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4444 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 Z1605 127),Z5289,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2331 45),(R (R Z6768 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3309,Z7644,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7684 u64 64),(R u65 Z20 65)⟩,⟨Z991,Z4504,Z991,Z991⟩,⟨Z1669,Z5358,Z1669,Z1669⟩,⟨(R u113 Z2508 113),(R Z6797 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z179,Z3653,Z179,Z179⟩,⟨Z1104,Z4802,Z1104,Z1104⟩,⟨Z1884,(R Z5538 u87 87),Z1884,Z1884⟩,⟨Z2671,(R (R Z7176 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3864,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1250 u87 87),Z4948,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2061,(R (R Z5647 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2868,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z615,(R (R Z4261 u26 26) u90 90),Z615,Z615⟩,⟨(R Z1460 u90 90),(R (R Z5195 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z6263 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3087,Z7489,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7759,(R u1 Z39 1)⟩,⟨Z1007,Z4604,Z1007,Z1007⟩,⟨Z1748,(R (R Z5432 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R Z6849 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3712,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1152,(R (R Z4826 u26 26) u90 90),Z1152,Z1152⟩,⟨(R u109 Z1936 109),(R Z5572 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1365,(R Z4972 u87 87),Z1365,Z1365⟩,⟨Z2082,Z5721,Z2082,Z2082⟩,⟨Z2886,(R (R Z7385 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1488,(R Z5230 u87 87),Z1488,Z1488⟩,⟨(R u43 Z2250 43),Z6425,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7554,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7805,(R u1 Z91 1)⟩,⟨Z1029,Z4696,Z1029,Z1029⟩,⟨Z1807,Z5474,Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3763,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1204,Z4855,Z1204,Z1204⟩,⟨(R Z1990 u110 110),(R (R Z5601 u26 26) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2774 126),(R (R Z7324 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4074,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1394,Z4992,Z1394,Z1394⟩,⟨Z2098,Z5790,Z2098,Z2098⟩,⟨(R u126 Z2973 126),(R Z7410 u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4428 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,Z5255,Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3296 127),Z7613,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z146,Z3615,Z146,Z146⟩,⟨Z1064,Z4772,Z1064,Z1064⟩,⟨Z1862,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2633,(R Z7098 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z333,Z3827,Z333,Z333⟩,⟨Z1220,Z4890,Z1220,Z1220⟩,⟨(R Z2044 u111 111),(R (R Z5621 u26 26) u90 90),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2840,(R (R Z7340 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z579,Z4196,Z579,Z579⟩,⟨Z1422,Z5023,Z1422,Z1422⟩,⟨Z2197,(R (R Z5966 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u107 Z3041 107),(R Z7453 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,(R (R Z4451 u26 26) u90 90),Z936,Z936⟩,⟨(R u127 Z1614 127),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6772 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,(R Z7652 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R Z7722 u64 64),(R u65 Z24 65)⟩,⟨Z995,Z4532,Z995,Z995⟩,⟨(R (R Z1675 u80 80) u94 94),Z5383,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2512 113),(R Z6809 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3671,Z185,Z185⟩,⟨Z1113,Z4809,Z1113,Z1113⟩,⟨Z1888,(R Z5544 u87 87),Z1888,Z1888⟩,⟨Z2675,(R Z7229 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u70 Z382 70),Z3881,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1275 u26 26),Z4955,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2065,Z5659,Z2065,Z2065⟩,⟨Z2872,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z631 45),Z4292,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1464,Z5210,Z1464,Z1464⟩,⟨(R u107 Z2238 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3096,Z7501,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R Z7774 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1017,Z4624,Z1017,Z1017⟩,⟨Z1768,(R (R Z5436 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z6853 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,(R (R Z4830 u26 26) u90 90),Z1158,Z1158⟩,⟨Z1964,(R (R Z5587 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,⟨Z1381,(R Z4976 u87 87),Z1381,Z1381⟩,⟨Z2086,Z5729,Z2086,Z2086⟩,⟨Z2892,(R (R Z7389 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z746 u16 16),(R Z4376 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1514 u94 94) u125 125),(R (R Z5237 u26 26) u90 90),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u107 Z2270 107),Z6470,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 Z3244 127),Z7573,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R Z7826 u64 64),(R u1 Z104 1)⟩,⟨Z1033,(R Z4737 u87 87),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z5485,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z7058 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3793,Z302,Z302⟩,⟨Z1208,Z4864,Z1208,Z1208⟩,⟨Z2017,(R (R Z5605 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2783,(R (R Z7328 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z531 43),Z4090,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,Z4996,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2984 126),(R Z7422 u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4434 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z5263,Z1583,Z1583⟩,⟨(R u45 Z2308 45),(R Z6686 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 Z3300 127),Z7619,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z160,Z3619,Z160,Z160⟩,⟨Z1077,Z4776,Z1077,Z1077⟩,⟨Z1867,(R Z5522 u87 87),Z1867,Z1867⟩,⟨Z2647,(R Z7117 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R Z347 u87 87),Z3831,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1238,(R (R Z4924 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2049,(R (R Z5627 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2846,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2846,Z2846⟩⟩,⟨⟨Z589,Z4206,Z589,Z589⟩,⟨Z1432,Z5030,Z1432,Z1432⟩,⟨(R Z2204 u110 110),Z6186,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3052,(R (R Z7460 u64 64) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z959,(R (R Z4455 u26 26) u90 90),Z959,Z959⟩,⟨Z1626,(R (R Z5340 u26 26) u90 90),Z1626,Z1626⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6777 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3327,(R Z7658 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R (R Z7740 u64 64) u94 94),(R u65 Z28 65)⟩,⟨Z999,Z4556,Z999,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5393,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z6814,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3682,Z189,Z189⟩,⟨(R u70 Z1127 70),(R Z4815 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1898 45),(R Z5551 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2679,(R (R Z7294 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u70 Z391 70),Z3992,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1299,Z4962,Z1299,Z1299⟩,⟨Z2069,Z5684,Z2069,Z2069⟩,⟨Z2877,(R (R Z7371 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4318 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1468,Z5218,Z1468,Z1468⟩,⟨Z2242,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨Z3101,(R Z7511 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3496,(R Z7782 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1021,Z4636,Z1021,Z1021⟩,⟨Z1779,(R (R Z5440 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z6860,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3733,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1162,(R (R Z4834 u26 26) u90 90),Z1162,Z1162⟩,⟨(R Z1969 u6 6),(R (R Z5591 u26 26) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2756 u62 62),(R (R Z7315 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4040,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R (R Z4982 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2090,Z5743,Z2090,Z2090⟩,⟨(R u113 Z2928 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z750,(R Z4392 u87 87),Z750,Z750⟩,⟨(R Z1518 u125 125),(R (R Z5241 u26 26) u90 90),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u107 Z2274 107),Z6486,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7591,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7837,(R u65 Z118 65)⟩,⟨Z1037,Z4742,Z1037,Z1037⟩,⟨Z1843,Z5503,Z1843,Z1843⟩,⟨(R u113 Z2603 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z3811,Z310,Z310⟩,⟨Z1212,Z4871,Z1212,Z1212⟩,⟨Z2025,(R (R Z5611 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2797,(R (R Z7332 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z548 107),Z4102,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,Z5004,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5807,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7428,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z906,(R (R Z4438 u26 26) u90 90),Z906,Z906⟩,⟨Z1599,Z5277,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3304 126),(R Z7626 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z165,Z3635,Z165,Z165⟩,⟨Z1093,(R (R Z4786 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1874,(R Z5528 u87 87),Z1874,Z1874⟩,⟨Z2659,(R Z7139 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R Z351 u87 87),Z3848,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1242,Z4932,Z1242,Z1242⟩,⟨Z2053,(R (R Z5633 u26 26) u90 90),Z2053,Z2053⟩,⟨Z2853,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z594,Z4216,Z594,Z594⟩,⟨Z1446,Z5037,Z1446,Z1446⟩,⟨(R u43 Z2214 43),(R (R Z6241 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3074 u64 64),Z7470,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z971,Z4470,Z971,Z971⟩,⟨(R Z1647 u64 64),(R (R Z5344 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6781,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3352,Z7673,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,Z7679,(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z4492,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1656,(R (R Z5349 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2505 49),Z6789,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3644,Z176,Z176⟩,⟨Z1099,(R Z4799 u87 87),Z1099,Z1099⟩,⟨Z1881,(R Z5535 u87 87),Z1881,Z1881⟩,⟨Z2664,(R Z7162 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨Z1247,Z4942,Z1247,Z1247⟩,⟨Z2058,(R (R Z5640 u26 26) u90 90),Z2058,Z2058⟩,⟨(R Z2865 u64 64),(R (R Z7358 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4236,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1457,Z5044,Z1457,Z1457⟩,⟨(R u107 Z2226 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3080,(R Z7482 u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7754,(R u65 Z34 65)⟩,⟨Z1004,Z4596,Z1004,Z1004⟩,⟨Z1731,(R Z5427 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6839 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3691,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1140 70),(R Z4821 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1925 109),(R Z5561 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4002,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R Z4969 u87 87),Z1306,Z1306⟩,⟨Z2079,Z5717,Z2079,Z2079⟩,⟨Z2882,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),Z4338,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1473,(R Z5225 u87 87),Z1473,Z1473⟩,⟨(R u43 Z2247 43),Z6334,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3195 126),(R Z7532 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R (R Z7790 u64 64) u94 94),(R u65 Z71 65)⟩,⟨Z1026,Z4678,Z1026,Z1026⟩,⟨(R u43 Z1789 43),Z5455,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3760,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1173,Z4850,Z1173,Z1173⟩,⟨(R u70 Z1982 70),(R (R Z5598 u26 26) u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u126 Z2768 126),(R (R Z7321 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4070 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1391,(R (R Z4987 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2095,Z5764,Z2095,Z2095⟩,⟨Z2960,(R Z7402 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4422 u26 26) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨Z2294,(R Z6578 u94 94),Z2294,Z2294⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7602 u94 94),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z4769,Z1042,Z1042⟩,⟨Z1856,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7076,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3823,Z328,Z328⟩,⟨Z1217,Z4879,Z1217,Z1217⟩,⟨Z2038,(R (R Z5618 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u127 Z2827 127),(R (R Z7337 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4112,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1419,Z5015,Z1419,Z1419⟩,⟨Z2178,Z5839,Z2178,Z2178⟩,⟨(R u107 Z3033 107),Z7447,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z932,(R (R Z4446 u26 26) u90 90),Z932,Z932⟩,⟨(R u127 Z1608 127),Z5304,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2334 45),(R (R Z6769 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3310,Z7646,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R Z7686 u64 64),(R u65 Z21 65)⟩,⟨Z992,Z4516,Z992,Z992⟩,⟨(R (R Z1672 u80 80) u94 94),Z5368,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3654,Z182,Z182⟩,⟨Z1106,Z4804,Z1106,Z1106⟩,⟨Z1885,(R Z5539 u87 87),Z1885,Z1885⟩,⟨Z2672,(R (R Z7178 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u87 87),(R Z4952 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2062,Z5653,Z2062,Z2062⟩,⟨Z2869,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4262 u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1461 u90 90),Z5197,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2232 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3089,Z7491,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7762 u64 64),(R u1 Z43 1)⟩,⟨Z1008,Z4608,Z1008,Z1008⟩,⟨Z1749,(R (R Z5433 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z6850 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1154,(R (R Z4827 u26 26) u90 90),Z1154,Z1154⟩,⟨Z1939,(R Z5573 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z4973 u87 87),Z1371,Z1371⟩,⟨Z2083,Z5722,Z2083,Z2083⟩,⟨Z2888,(R (R Z7386 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1490,(R Z5232 u87 87),Z1490,Z1490⟩,⟨(R u43 Z2251 43),(R Z6458 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7560 u64 64),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,Z7818,(R u1 Z92 1)⟩,⟨Z1030,Z4700,Z1030,Z1030⟩,⟨(R u107 Z1815 107),Z5477,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R (R Z7055 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3764,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1205,Z4856,Z1205,Z1205⟩,⟨Z1996,(R (R Z5602 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u126 Z2775 126),(R (R Z7325 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4076,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,Z4993,Z1395,Z1395⟩,⟨Z2099,Z5791,Z2099,Z2099⟩,⟨Z2975,Z7416,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4430 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,Z5258,Z1577,Z1577⟩,⟨(R u45 Z2301 45),Z6606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3297 127),Z7614,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,⟨Z1065,Z4773,Z1065,Z1065⟩,⟨Z1863,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1863,Z1863⟩,⟨Z2639,Z7101,Z2639,Z2639⟩⟩,⟨⟨Z335,Z3828,Z335,Z335⟩,⟨Z1221,Z4894,Z1221,Z1221⟩,⟨(R Z2046 u111 111),(R (R Z5622 u26 26) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2841,(R (R Z7341 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),(R Z4200 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,Z5024,Z1423,Z1423⟩,⟨Z2201,Z5982,Z2201,Z2201⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7455 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z941,(R (R Z4452 u26 26) u90 90),Z941,Z941⟩,⟨(R u127 Z1617 127),(R Z5328 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2435,(R (R Z6773 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3322,(R Z7653 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7726 u64 64),(R u65 Z25 65)⟩,⟨Z996,Z4534,Z996,Z996⟩,⟨(R (R Z1677 u80 80) u94 94),Z5385,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),Z6811,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3672,Z186,Z186⟩,⟨Z1122,Z4810,Z1122,Z1122⟩,⟨Z1889,(R Z5545 u87 87),Z1889,Z1889⟩,⟨Z2676,Z7249,Z2676,Z2676⟩⟩,⟨⟨(R u70 Z383 70),Z3976,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1279 u26 26),Z4957,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,Z5660,Z2066,Z2066⟩,⟨Z2873,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z633 45),Z4296,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1465 u90 90),Z5213,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2239 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3098,(R Z7503 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7776 u94 94),(R u65 Z63 65)⟩,⟨Z1018,Z4626,Z1018,Z1018⟩,⟨Z1771,(R (R Z5437 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1159,(R (R Z4831 u26 26) u90 90),Z1159,Z1159⟩,⟨(R Z1965 u6 6),(R (R Z5588 u26 26) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2731 u125 125),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,⟨Z1382,(R (R Z4979 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2087,Z5738,Z2087,Z2087⟩,⟨Z2893,(R (R Z7390 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),(R Z4378 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1515 u94 94) u125 125),(R (R Z5238 u26 26) u90 90),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u107 Z2271 107),Z6474,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u127 Z3246 127),(R Z7577 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,Z7833,(R u65 Z115 65)⟩,⟨Z1034,(R (R Z4738 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1833,Z5490,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,Z3794,Z305,Z305⟩,⟨Z1209,Z4865,Z1209,Z1209⟩,⟨Z2018,(R (R Z5608 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2787,(R (R Z7329 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),Z4092,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,Z4998,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5798,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2989 126),Z7424,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4435 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5265,Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R (R Z6732 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3301 126),Z7620,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R Z1089 u87 87),Z4779,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1869,(R Z5523 u87 87),Z1869,Z1869⟩,⟨Z2648,Z7129,Z2648,Z2648⟩⟩,⟨⟨Z348,Z3832,Z348,Z348⟩,⟨Z1239,Z4926,Z1239,Z1239⟩,⟨Z2050,(R (R Z5628 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2847,(R (R Z7345 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),Z4208,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1433,Z5031,Z1433,Z1433⟩,⟨(R Z2206 u110 110),(R Z6198 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3061,Z7464,Z3061,Z3061⟩⟩,⟨⟨Z960,(R (R Z4456 u26 26) u90 90),Z960,Z960⟩,⟨Z1627,(R (R Z5341 u26 26) u90 90),Z1627,Z1627⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7659 u64 64) u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,Z7742,(R u65 Z29 65)⟩,⟨Z1000,Z4568,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5408,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),Z6819,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3683,Z190,Z190⟩,⟨(R u70 Z1131 70),(R Z4816 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1904 45),(R Z5554 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2680,(R (R Z7295 u16 16) u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u70 Z392 70),(R Z3994 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1301 u90 90),Z4963,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2072,Z5688,Z2072,Z2072⟩,⟨Z2878,(R (R Z7372 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4319 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1469,Z5219,Z1469,Z1469⟩,⟨(R u43 Z2243 43),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3102,(R Z7522 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3498,(R Z7783 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4638,Z1022,Z1022⟩,⟨Z1780,Z5443,Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3735,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1164,(R (R Z4835 u26 26) u90 90),Z1164,Z1164⟩,⟨(R u70 Z1973 70),(R (R Z5592 u26 26) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2757,(R (R Z7316 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z4056,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1387,(R (R Z4983 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2091,Z5753,Z2091,Z2091⟩,⟨(R u113 Z2934 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4400 u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1521,(R (R Z5242 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2275 107),(R Z6490 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7596 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7843,(R u65 Z125 65)⟩,⟨Z1038,Z4743,Z1038,Z1038⟩,⟨Z1847,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z314,Z3813,Z314,Z314⟩,⟨Z1213,Z4872,Z1213,Z1213⟩,⟨Z2026,(R (R Z5612 u26 26) u90 90),Z2026,Z2026⟩,⟨Z2810,(R (R Z7333 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z551 107),Z4104,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,Z5007,Z1411,Z1411⟩,⟨Z2155,Z5818,Z2155,Z2155⟩,⟨(R u43 Z3015 43),Z7429,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4439 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1601,Z5282,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R (R Z6765 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3305 126),Z7627,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z172,Z3637,Z172,Z172⟩,⟨(R Z1094 u87 87),Z4789,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1875,(R Z5529 u87 87),Z1875,Z1875⟩,⟨Z2660,(R (R Z7144 u64 64) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),Z3854,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1243,Z4933,Z1243,Z1243⟩,⟨Z2054,(R (R Z5634 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2856,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨Z1447,Z5038,Z1447,Z1447⟩,⟨(R u43 Z2222 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3075 u64 64),Z7474,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4472,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5345 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z6783,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3357,Z7674,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R Z7681 u64 64),(R u1 Z18 1)⟩,⟨Z989,Z4494,Z989,Z989⟩,⟨Z1658,Z5353,Z1658,Z1658⟩,⟨(R u113 Z2506 113),(R Z6792 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z177,Z3649,Z177,Z177⟩,⟨Z1100,(R (R Z4800 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1882,(R Z5536 u87 87),Z1882,Z1882⟩,⟨Z2669,(R Z7166 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨(R Z1248 u87 87),Z4943,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2059,(R (R Z5643 u26 26) u90 90),Z2059,Z2059⟩,⟨(R Z2866 u64 64),(R (R Z7359 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4240,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1458,Z5047,Z1458,Z1458⟩,⟨(R u107 Z2228 107),(R (R Z6261 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3082,Z7483,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z7755,(R u1 Z37 1)⟩,⟨Z1005,Z4598,Z1005,Z1005⟩,⟨Z1742,(R Z5428 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3707,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1143 u94 94),(R Z4822 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1930 109),(R Z5563 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z4970 u87 87),Z1360,Z1360⟩,⟨Z2080,Z5718,Z2080,Z2080⟩,⟨Z2883,(R (R Z7383 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),Z4358,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R Z5226 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R Z6346 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7533 u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7791 u94 94),Z88⟩,⟨Z1027,Z4680,Z1027,Z1027⟩,⟨(R u43 Z1801 43),Z5460,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z6877 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z289 70),Z3761,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1201,Z4851,Z1201,Z1201⟩,⟨(R u70 Z1985 70),(R (R Z5599 u26 26) u90 90),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u126 Z2769 126),(R (R Z7322 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4071 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1392,(R (R Z4988 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2096,Z5780,Z2096,Z2096⟩,⟨(R (R Z2971 u26 26) u62 62),Z7405,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4424 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z5250,Z1573,Z1573⟩,⟨(R u45 Z2298 45),(R Z6586 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7604 u64 64) u94 94),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨Z1044,(R Z4770 u87 87),Z1044,Z1044⟩,⟨Z1858,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7077,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3825,Z330,Z330⟩,⟨Z1218,Z4884,Z1218,Z1218⟩,⟨Z2041,(R (R Z5619 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u127 Z2830 127),(R (R Z7338 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z559,Z4192,Z559,Z559⟩,⟨Z1420,Z5021,Z1420,Z1420⟩,⟨Z2195,Z5843,Z2195,Z2195⟩,⟨(R u107 Z3035 107),Z7448,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4448 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1610,(R (R Z5314 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,Z7647,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z7691,(R u65 Z22 65)⟩,⟨Z993,Z4518,Z993,Z993⟩,⟨(R Z1673 u94 94),Z5378,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6805 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3656,Z183,Z183⟩,⟨Z1108,Z4805,Z1108,Z1108⟩,⟨Z1886,(R Z5542 u87 87),Z1886,Z1886⟩,⟨Z2673,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3868,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1252 u87 87),(R (R Z4953 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2063,Z5654,Z2063,Z2063⟩,⟨Z2870,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R Z617 u80 80),Z4268,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u90 90),(R Z5208 u87 87),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2233 107),(R (R Z6270 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3091,(R Z7492 u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7769 u94 94),(R u1 Z44 1)⟩,⟨Z1009,Z4610,Z1009,Z1009⟩,⟨Z1754,(R (R Z5434 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z6851 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z4828 u26 26) u90 90),Z1155,Z1155⟩,⟨Z1943,(R Z5577 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨Z1374,(R Z4974 u87 87),Z1374,Z1374⟩,⟨Z2084,Z5727,Z2084,Z2084⟩,⟨Z2890,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R Z4371 u26 26) u87 87) u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1503,(R (R Z5235 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z6462,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7571,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7819,(R u1 Z100 1)⟩,⟨Z1031,Z4712,Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z5478,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3767,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1206,Z4860,Z1206,Z1206⟩,⟨Z2002,(R (R Z5603 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u126 Z2778 126),(R (R Z7326 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4080,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1397,Z4994,Z1397,Z1397⟩,⟨Z2100,Z5792,Z2100,Z2100⟩,⟨(R u126 Z2978 126),Z7417,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4432 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z5259,Z1578,Z1578⟩,⟨(R u45 Z2303 45),(R Z6649 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3298 127),(R Z7617 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z158,Z3617,Z158,Z158⟩,⟨Z1067,Z4774,Z1067,Z1067⟩,⟨Z1864,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1864,Z1864⟩,⟨Z2645,(R Z7109 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z341,Z3829,Z341,Z341⟩,⟨Z1223,Z4922,Z1223,Z1223⟩,⟨(R Z2047 u111 111),(R (R Z5625 u26 26) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2843,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4202 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,Z5025,Z1430,Z1430⟩,⟨(R Z2202 u110 110),(R Z6026 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7456 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z954,(R (R Z4453 u26 26) u90 90),Z954,Z954⟩,⟨(R Z1619 u87 87),(R Z5329 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2456 u64 64),(R (R Z6774 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,(R Z7654 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7733 u94 94),(R u65 Z26 65)⟩,⟨Z997,Z4536,Z997,Z997⟩,⟨Z1678,Z5386,Z1678,Z1678⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,Z3675,Z187,Z187⟩,⟨(R u70 Z1124 70),(R (R (R Z4813 u26 26) u87 87) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1890,(R Z5546 u87 87),Z1890,Z1890⟩,⟨Z2677,(R Z7257 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z385,Z3982,Z385,Z385⟩,⟨Z1292,Z4958,Z1292,Z1292⟩,⟨Z2067,Z5677,Z2067,Z2067⟩,⟨Z2874,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u45 Z634 45),(R Z4316 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,Z5214,Z1466,Z1466⟩,⟨(R u107 Z2240 107),(R (R Z6286 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3099,Z7506,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z7777 u94 94),(R u65 Z64 65)⟩,⟨Z1019,Z4628,Z1019,Z1019⟩,⟨Z1772,(R (R Z5438 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3722,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1160,(R (R Z4832 u26 26) u90 90),Z1160,Z1160⟩,⟨(R Z1966 u6 6),(R (R Z5589 u26 26) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(R (R Z7312 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4034,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1383,(R (R Z4980 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2088,Z5739,Z2088,Z2088⟩,⟨(R u49 Z2902 49),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4384 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1516 u94 94) u125 125),(R (R Z5239 u26 26) u90 90),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u107 Z2272 107),Z6478,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7589,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,Z7834,(R u65 Z116 65)⟩,⟨Z1035,Z4739,Z1035,Z1035⟩,⟨Z1837,Z5495,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨Z1210,Z4868,Z1210,Z1210⟩,⟨Z2020,(R (R Z5609 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2791,(R (R Z7330 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u107 Z545 107),Z4096,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,Z4999,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5802,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u90 90),(R Z7425 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4436 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1586,Z5270,Z1586,Z1586⟩,⟨(R u45 Z2311 45),(R Z6739 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3302 126),(R Z7622 u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨(R Z1090 u87 87),Z4780,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,(R Z5524 u87 87),Z1870,Z1870⟩,⟨Z2651,(R Z7136 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z349 u87 87),Z3843,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1240,Z4928,Z1240,Z1240⟩,⟨Z2051,(R (R Z5629 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2850,(R (R Z7347 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z591 u16 16),Z4210,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,Z5032,Z1444,Z1444⟩,⟨(R u43 Z2212 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,Z7468,Z3067,Z3067⟩⟩,⟨⟨Z962,(R (R Z4458 u26 26) u90 90),Z962,Z962⟩,⟨Z1630,(R (R Z5342 u26 26) u90 90),Z1630,Z1630⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3436,Z7743,(R u65 Z30 65)⟩,⟨Z1001,Z4572,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6820 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3684,Z192,Z192⟩,⟨(R u70 Z1133 70),(R Z4817 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1905 45),(R Z5555 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2681,(R (R Z7297 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u70 Z395 70),(R Z3996 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1302 u90 90),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,Z5699,Z2076,Z2076⟩,⟨Z2879,(R (R Z7374 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4320 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1470,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1470,Z1470⟩,⟨(R u43 Z2244 43),Z6302,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3103,Z7523,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3500,(R Z7784 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1781,Z5446,Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6865,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3756,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1167,Z4838,Z1167,Z1167⟩,⟨(R u70 Z1976 70),(R (R Z5593 u26 26) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2759 u62 62),(R (R Z7317 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z496 78),Z4064,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1388,(R (R Z4984 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2092,Z5754,Z2092,Z2092⟩,⟨(R Z2942 u125 125),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4402 u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5243 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z6510,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7598 u94 94),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z4746,Z1039,Z1039⟩,⟨Z1849,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3814,Z320,Z320⟩,⟨Z1214,Z4873,Z1214,Z1214⟩,⟨Z2028,(R (R Z5613 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u127 Z2815 127),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4106,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,Z5008,Z1412,Z1412⟩,⟨Z2175,Z5819,Z2175,Z2175⟩,⟨(R u43 Z3019 43),(R Z7433 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4440 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u127 Z1602 127),Z5285,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z6766 u16 16) u80 80),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨(R u126 Z3306 126),(R Z7629 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z173,Z3639,Z173,Z173⟩,⟨Z1095,Z4791,Z1095,Z1095⟩,⟨Z1876,(R Z5532 u87 87),Z1876,Z1876⟩,⟨Z2661,Z7146,Z2661,Z2661⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1244,Z4934,Z1244,Z1244⟩,⟨Z2055,(R (R Z5635 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2859,(R (R Z7354 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z605,Z4222,Z605,Z605⟩,⟨Z1448,Z5039,Z1448,Z1448⟩,⟨(R u43 Z2223 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3076,Z7475,Z3076,Z3076⟩⟩,⟨⟨(R Z984 u87 87),Z4474,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5346 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z6784 u94 94),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3359,Z7675,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30217 ok30217)
