import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s35005 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205089) (lf 8315766188303398) (lf 3589)) (node (lf 8199099941) (lf 30107549748) (lf 8199099941) (lf 8199099941)) (node (lf 100933) (lf 14591904996396) (lf 100933) (lf 100933)) (node (lf 62770887) (lf 17622165946428) (lf 62770887) (lf 62770887))) (node (node (lf 27829026447) (lf 213321) (lf 8601227433662506) (lf 27829026447)) (node (lf 10703752285149224) (lf 11565284741144) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 6020685853485732934) (lf 15416541866030) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409245359) (lf 6909074462504968) (lf 32409245359) (lf 32409245359))) (node (node (lf 41760403) (lf 213919) (lf 8175718309591096) (lf 41760403)) (node (lf 5588619561984085014) (lf 16513108074520) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 14592978753590) (lf 111255) (lf 111255)) (node (lf 9023792654438576) (lf 6274520420209684) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 8104385361822854) (lf 13425306530856) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8202775085) (lf 17475986585630) (lf 8202775085) (lf 8202775085)) (node (lf 130783) (lf 15346766466084) (lf 130783) (lf 130783)) (node (lf 17346914877) (lf 6697147352768548) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 18092549) (lf 203051) (lf 8597928361883686) (lf 18092549)) (node (lf 14911036967) (lf 16518894641206) (lf 14911036967) (lf 14911036967)) (node (lf 60661447) (lf 13768341875756) (lf 60661447) (lf 60661447)) (node (lf 61197001) (lf 6624850704607240) (lf 61197001) (lf 61197001))) (node (node (lf 47000211) (lf 214357) (lf 9019867294363696) (lf 47000211)) (node (lf 15450532403) (lf 12802238994456) (lf 15450532403) (lf 15450532403)) (node (lf 15187877449) (lf 8949635720180782) (lf 15187877449) (lf 15187877449)) (node (lf 8953355323415726) (lf 9023435338471432) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 25677344399) (lf 26212325400) (lf 8601229312710712) (lf 25677344399)) (node (lf 8668436843023510) (lf 12803044300830) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473561) (lf 8952248670928954) (lf 25473561) (lf 25473561)) (node (lf 13096641922902068) (lf 7330601346556948) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14105727525) (lf 26220194860) (lf 14105727525) (lf 14105727525)) (node (lf 17062196767) (lf 11979757476904) (lf 17062196767) (lf 17062196767)) (node (lf 58987) (lf 17620549042212) (lf 58987) (lf 58987)) (node (lf 34560925375) (lf 6627328363884580) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 52252295) (lf 214325) (lf 7330466860392490) (lf 52252295)) (node (lf 25682075307) (lf 16519569137736) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877871624) (lf 26863505452) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772939) (lf 5992768952880136) (lf 62772939) (lf 62772939))) (node (node (lf 14430743) (lf 220075) (lf 8319478382252080) (lf 14430743)) (node (lf 7664330277) (lf 11977622576152) (lf 7664330277) (lf 7664330277)) (node (lf 16522794081480) (lf 8953346571952174) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343765073) (lf 8315625528123406) (lf 17343765073) (lf 17343765073))) (node (node (lf 87715) (lf 26212366360) (lf 8389848737566780) (lf 87715)) (node (lf 48590489) (lf 8948808938970142) (lf 48590489) (lf 48590489)) (node (lf 63003) (lf 16521157978188) (lf 63003) (lf 63003)) (node (lf 64868023) (lf 8316588406111252) (lf 64868023) (lf 64868023))) (node (node (lf 31321313959) (lf 34134096940) (lf 31321313959) (lf 31321313959)) (node (lf 66944687) (lf 6556822717099048) (lf 66944687) (lf 66944687)) (node (lf 100003) (lf 15971283161130) (lf 100003) (lf 100003)) (node (lf 67501793) (lf 8175853064191012) (lf 67501793) (lf 67501793)))) (node (node (node (lf 52777609) (lf 219451) (lf 8597654020845610) (lf 52777609)) (node (lf 32128196263) (lf 28505339988) (lf 32128196263) (lf 32128196263)) (node (lf 8177645701662856) (lf 17482429013036) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 63036138) (lf 8596687384761352) (lf 63036138) (lf 63036138))) (node (node (lf 7656974857) (lf 205711) (lf 8386823738390578) (lf 7656974857)) (node (lf 15719492133) (lf 7894101596861464) (lf 15719492133) (lf 15719492133)) (node (lf 7755433910044820) (lf 32544820) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255401) (lf 5992633124538388) (lf 34557255401) (lf 34557255401))) (node (node (lf 7394316839) (lf 15414394390046) (lf 9023443391535172) (lf 7394316839)) (node (lf 33738816187) (lf 7894102402167838) (lf 33738816187) (lf 33738816187)) (node (lf 25475669) (lf 14527762571272) (lf 25475669) (lf 25475669)) (node (lf 17625267687608) (lf 8314941286140964) (lf 17625267687608) (lf 17625267687608))) (node (node (lf 87595) (lf 23396677678) (lf 87595) (lf 87595)) (node (lf 67468985) (lf 7895478133890088) (lf 67468985) (lf 67468985)) (node (lf 64346853) (lf 15349991373874) (lf 64346853) (lf 64346853)) (node (lf 206089) (lf 6626366559638566) (lf 206089) (lf 206089))))) (node (node (node (node (lf 9735) (lf 202021) (lf 7331016079339558) (lf 9735)) (node (lf 14642600485) (lf 32263430196) (lf 14642600485) (lf 14642600485)) (node (lf 5840188786643076100) (lf 17478134029356) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119401) (lf 17622166470718) (lf 119401) (lf 119401))) (node (node (lf 107151) (lf 212301) (lf 6626917657633840) (lf 107151)) (node (lf 46489257) (lf 6555858496933912) (lf 46489257) (lf 46489257)) (node (lf 32132931275) (lf 6556823522405422) (lf 32132931275) (lf 32132931275)) (node (lf 34288819919) (lf 8386818101245960) (lf 34288819919) (lf 34288819919))) (node (node (lf 49624725) (lf 221565) (lf 9020143246014520) (lf 49624725)) (node (lf 33200369331) (lf 6133646834028574) (lf 33200369331) (lf 33200369331)) (node (lf 114375) (lf 15417622970422) (lf 114375) (lf 114375)) (node (lf 9023792384942256) (lf 8315214016566292) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 6587436581) (lf 15415754145832) (lf 6587436581) (lf 6587436581)) (node (lf 21723557161004) (lf 12804386478120) (lf 21723557161004) (lf 21723557161004)) (node (lf 33866329) (lf 15348108648484) (lf 33866329) (lf 33866329)) (node (lf 6849983639570143292) (lf 8315628480913444) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 69127) (lf 216367) (lf 8386959566732326) (lf 69127)) (node (lf 8468059687) (lf 17480967322678) (lf 8468059687) (lf 8468059687)) (node (lf 14112034373) (lf 15417615608876) (lf 14112034373) (lf 14112034373)) (node (lf 32407655081) (lf 5851894024521736) (lf 32407655081) (lf 32407655081))) (node (node (lf 76309) (lf 214359) (lf 8175717235849264) (lf 76309)) (node (lf 5516420955310679586) (lf 14588952205336) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15192072781) (lf 14591905011758) (lf 15192072781) (lf 15192072781)) (node (lf 17343766125) (lf 6203738553337870) (lf 17343766125) (lf 17343766125))) (node (node (lf 15281266961550) (lf 26212329496) (lf 8386962519522364) (lf 15281266961550)) (node (lf 7664849433) (lf 14589757511710) (lf 7664849433) (lf 7664849433)) (node (lf 111317) (lf 15420031539272) (lf 111317) (lf 111317)) (node (lf 64342741) (lf 6627326216400916) (lf 64342741) (lf 64342741))) (node (node (lf 7663276553) (lf 26894700588) (lf 7663276553) (lf 7663276553)) (node (lf 17062190623) (lf 11979770059816) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 15349182918694) (lf 124645) (lf 124645)) (node (lf 9024756338244798) (lf 8316178236731428) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 9293625257364484) (lf 213303) (lf 9019316733239338) (lf 9293625257364484)) (node (lf 23802498703) (lf 28505319500) (lf 23802498703) (lf 23802498703)) (node (lf 31325523593) (lf 26876088364) (lf 31325523593) (lf 31325523593)) (node (lf 121453) (lf 6696456399899656) (lf 121453) (lf 121453))) (node (node (lf 40185479) (lf 207203) (lf 9023440707180592) (lf 40185479)) (node (lf 8201201173) (lf 13764315342872) (lf 8201201173) (lf 8201201173)) (node (lf 124627) (lf 24460160052) (lf 124627) (lf 124627)) (node (lf 17343762993) (lf 8386544028643342) (lf 17343762993) (lf 17343762993))) (node (node (lf 13569905189) (lf 21918930974) (lf 8601229849581628) (lf 13569905189)) (node (lf 95803) (lf 21226350622) (lf 95803) (lf 95803)) (node (lf 113355) (lf 30097326156) (lf 113355) (lf 113355)) (node (lf 67497657) (lf 8599300335509524) (lf 67497657) (lf 67497657))) (node (node (lf 24874666633) (lf 12530341407790) (lf 24874666633) (lf 24874666633)) (node (lf 34275686071) (lf 7894103744345128) (lf 34275686071) (lf 34275686071)) (node (lf 30724709) (lf 16247771682858) (lf 30724709) (lf 30724709)) (node (lf 199555) (lf 9020278000614436) (lf 199555) (lf 199555)))) (node (node (node (lf 10611334667) (lf 203069) (lf 8175716430542890) (lf 10611334667)) (node (lf 8386960926004390) (lf 17484863044704) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31461054146) (lf 17483234322476) (lf 31461054146) (lf 31461054146)) (node (lf 17075330639) (lf 7330462296989704) (lf 17075330639) (lf 17075330639))) (node (node (lf 24870464137) (lf 216433) (lf 8316592432643122) (lf 24870464137)) (node (lf 5552520258781471764) (lf 7895063669542936) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 45639) (lf 28486707252) (lf 45639) (lf 45639)) (node (lf 34557255345) (lf 6625951826855956) (lf 34557255345) (lf 34557255345))) (node (node (lf 5299825134215644166) (lf 26213939230) (lf 8601232533936208) (lf 5299825134215644166)) (node (lf 33738290859) (lf 14589757528094) (lf 33738290859) (lf 33738290859)) (node (lf 32815701) (lf 15346492262414) (lf 32815701) (lf 32815701)) (node (lf 17624996098232) (lf 6485628801799204) (lf 17624996098232) (lf 17624996098232))) (node (node (lf 5372023466279846922) (lf 24470383668) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 67467953) (lf 8459665042096168) (lf 67467953) (lf 67467953)) (node (lf 64342693) (lf 15972897443896) (lf 64342693) (lf 64342693)) (node (lf 206095) (lf 6274935152992294) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75399) (lf 197927) (lf 8597653483974694) (lf 75399)) (node (lf 10562741395806756) (lf 34142485556) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 30654171842) (lf 19949612) (lf 30654171842) (lf 30654171842)) (node (lf 12673603213496360) (lf 17623919951980) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 90761) (lf 210255) (lf 9019454977500208) (lf 90761)) (node (lf 63267503) (lf 7470652178059288) (lf 63267503) (lf 63267503)) (node (lf 8389164252632206) (lf 8456779629358126) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288293551) (lf 8175849306094600) (lf 34288293551) (lf 34288293551))) (node (node (lf 58030741) (lf 215423) (lf 8598068216757304) (lf 58030741)) (node (lf 25683650215) (lf 7470652983365662) (lf 25683650215) (lf 25683650215)) (node (lf 102039) (lf 17479207811126) (lf 102039) (lf 102039)) (node (lf 65923827) (lf 6486038971179028) (lf 65923827) (lf 65923827))) (node (node (lf 7663276583) (lf 26216560680) (lf 7663276583) (lf 7663276583)) (node (lf 21732013664300) (lf 14591099689000) (lf 21732013664300) (lf 21732013664300)) (node (lf 17622443342040) (lf 15349182394404) (lf 17622443342040) (lf 17622443342040)) (node (lf 6849983638762731580) (lf 6486178557617188) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 37556871) (lf 204081) (lf 8390120662685734) (lf 37556871)) (node (lf 14914706987) (lf 15419384053818) (lf 14914706987) (lf 14914706987)) (node (lf 10890807817) (lf 13768878748716) (lf 10890807817) (lf 10890807817)) (node (lf 29153899) (lf 6485212726839304) (lf 29153899) (lf 29153899))) (node (node (lf 9716666117399556) (lf 212315) (lf 9020142172272688) (lf 9716666117399556)) (node (lf 32664022707) (lf 17475181238296) (lf 32664022707) (lf 32664022707)) (node (lf 30253883081) (lf 8458428896812078) (lf 30253883081) (lf 30253883081)) (node (lf 15195755089) (lf 6626088460504078) (lf 15195755089) (lf 15195755089))) (node (node (lf 75546654) (lf 13770107686936) (lf 8176268602279996) (lf 75546654)) (node (lf 10981448363298840) (lf 17475986544670) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 111305) (lf 8458844703336520) (lf 111305) (lf 111305)) (node (lf 126707) (lf 8597651068055572) (lf 126707) (lf 126707))) (node (node (lf 23800925861) (lf 28496930860) (lf 23800925861) (lf 23800925861)) (node (lf 50165431) (lf 13766462826536) (lf 50165431) (lf 50165431)) (node (lf 124647) (lf 14523744937002) (lf 124647) (lf 124647)) (node (lf 17347443313) (lf 6697971986495524) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 9293627408781828) (lf 198969) (lf 7330604299346986) (lf 9293627408781828)) (node (lf 32124526223) (lf 34142485580) (lf 32124526223) (lf 32124526223)) (node (lf 29178038921) (lf 30089975852) (lf 29178038921) (lf 29178038921)) (node (lf 15195216429) (lf 9018624975064072) (lf 15195216429) (lf 15195216429))) (node (node (lf 41758343) (lf 204137) (lf 7331017689952306) (lf 41758343)) (node (lf 15717393941) (lf 15413589075992) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523140) (lf 24997033012) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6633810031209926704) (lf 8316450161850382) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 5263726380768838660) (lf 26213902366) (lf 9023167708319806) (lf 5263726380768838660)) (node (lf 8471209515) (lf 16513910204446) (lf 8471209515) (lf 8471209515)) (node (lf 114331) (lf 16522771751008) (lf 114331) (lf 114331)) (node (lf 64344793) (lf 9023986704902164) (lf 64344793) (lf 64344793))) (node (node (lf 31321318057) (lf 13767291998254) (lf 31321318057) (lf 31321318057)) (node (lf 25683648159) (lf 13766463885352) (lf 25683648159) (lf 25683648159)) (node (lf 28625445) (lf 15349185540144) (lf 28625445) (lf 28625445)) (node (lf 206083) (lf 8319476771639332) (lf 206083) (lf 206083)))) (node (node (node (lf 9505146761122822) (lf 209815) (lf 6909216464862250) (lf 9505146761122822)) (node (lf 8386960790473870) (lf 5921852599843864) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 5984586550283113540) (lf 32244817964) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074802255) (lf 9019312169836552) (lf 17074802255) (lf 17074802255))) (node (node (lf 7612489329617032) (lf 205173) (lf 8317829383233586) (lf 7612489329617032)) (node (lf 7664854567) (lf 14588952221720) (lf 7664854567) (lf 7664854567)) (node (lf 61011) (lf 17484844941364) (lf 61011) (lf 61011)) (node (lf 34557254353) (lf 8174064210298900) (lf 34557254353) (lf 34557254353))) (node (node (lf 23532490375) (lf 11979780283432) (lf 9023586199198828) (lf 23532490375)) (node (lf 25145726619) (lf 7895476791712798) (lf 25145726619) (lf 25145726619)) (node (lf 113365) (lf 16385203297294) (lf 113365) (lf 113365)) (node (lf 33355323) (lf 8174478674646052) (lf 33355323) (lf 33355323))) (node (node (lf 25010198178) (lf 26894700596) (lf 25010198178) (lf 25010198178)) (node (lf 34409642168) (lf 8953345766645800) (lf 34409642168) (lf 34409642168)) (node (lf 29151847) (lf 16243057796668) (lf 29151847) (lf 29151847)) (node (lf 218393) (lf 7330466323521574) (lf 218393) (lf 218393))))) (node (node (node (node (lf 99987) (lf 207143) (lf 7331290957248550) (lf 99987)) (node (lf 6589011471) (lf 14182432414774) (lf 6589011471) (lf 6589011471)) (node (lf 20746823) (lf 32241641516) (lf 20746823) (lf 20746823)) (node (lf 61198025) (lf 6694807132445704) (lf 61198025) (lf 61198025))) (node (node (lf 75283) (lf 206161) (lf 8175442357940272) (lf 75283)) (node (lf 63267497) (lf 8948395816800280) (lf 63267497) (lf 63267497)) (node (lf 10892384841) (lf 7260785847333934) (lf 10892384841) (lf 10892384841)) (node (lf 8953355324476622) (lf 8317823746088968) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 8140303) (lf 13421544225816) (lf 8317830188539960) (lf 8140303)) (node (lf 8668436978558118) (lf 8948396622106654) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473621) (lf 24997042234) (lf 25473621) (lf 25473621)) (node (lf 8813030826419378) (lf 9019313780449300) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14107824679) (lf 26218093612) (lf 14107824679) (lf 14107824679)) (node (lf 8471211551) (lf 17477328721960) (lf 8471211551) (lf 8471211551)) (node (lf 54885) (lf 16246159497252) (lf 54885) (lf 54885)) (node (lf 6886012574028577854) (lf 8315765919867940) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 39657095) (lf 199987) (lf 6274935689863210) (lf 39657095)) (node (lf 14910508559) (lf 17480968371258) (lf 14910508559) (lf 14910508559)) (node (lf 14114132489) (lf 15418152481836) (lf 14114132489) (lf 14114132489)) (node (lf 65919723) (lf 8174062599686152) (lf 65919723) (lf 65919723))) (node (node (lf 55915157) (lf 213345) (lf 8317004481071152) (lf 55915157)) (node (lf 16654588003474) (lf 7048852026711064) (lf 16654588003474) (lf 16654588003474)) (node (lf 63283919) (lf 8459665847402542) (lf 63283919) (lf 63283919)) (node (lf 15195742769) (lf 6626363338413070) (lf 15195742769) (lf 15195742769))) (node (node (lf 22051) (lf 15419375140888) (lf 8317830725410876) (lf 22051)) (node (lf 48590489) (lf 7259959066123294) (lf 48590489) (lf 48590489)) (node (lf 63069) (lf 14596199980108) (lf 63069) (lf 63069)) (node (lf 66973427) (lf 8175713477752852) (lf 66973427) (lf 66973427))) (node (node (lf 24876765863) (lf 32255041580) (lf 24876765863) (lf 24876765863)) (node (lf 50163375) (lf 15415736559656) (lf 50163375) (lf 50163375)) (node (lf 120515) (lf 15349720840234) (lf 120515) (lf 120515)) (node (lf 67501809) (lf 8316453114640420) (lf 67501809) (lf 67501809)))) (node (node (node (lf 27017941639) (lf 210235) (lf 6627329169190954) (lf 27017941639)) (node (lf 25681548943) (lf 27700033614) (lf 25681548943) (lf 25681548943)) (node (lf 7614145052117128) (lf 14596199980076) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561189211801688108) (lf 6696731277808648) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 78361) (lf 207213) (lf 9019867562799154) (lf 78361)) (node (lf 7664323093) (lf 7049401782529048) (lf 7664323093) (lf 7664323093)) (node (lf 32940337813) (lf 27669338164) (lf 32940337813) (lf 32940337813)) (node (lf 32409246441) (lf 8390117441460238) (lf 32409246441) (lf 32409246441))) (node (node (lf 30645766818) (lf 13770109259806) (lf 9023580025183294) (lf 30645766818)) (node (lf 5660817894048289818) (lf 8456777481874462) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128715) (lf 14522662278152) (lf 128715) (lf 128715)) (node (lf 67490489) (lf 6626091413294116) (lf 67490489) (lf 67490489))) (node (node (lf 8175442375036068) (lf 14182430317614) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 50166457) (lf 13766476468264) (lf 50166457) (lf 50166457)) (node (lf 62247653) (lf 16241447183920) (lf 62247653) (lf 62247653)) (node (lf 198921) (lf 9023576535522340) (lf 198921) (lf 198921)))) (node (node (node (lf 54337159) (lf 204101) (lf 8317003675764778) (lf 54337159)) (node (lf 15179472425) (lf 7047752515075096) (lf 15179472425) (lf 15179472425)) (node (lf 11688645606021700) (lf 12805191788590) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 6597218146260130862) (lf 7331012052807688) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 15482395) (lf 199555) (lf 9023990731434034) (lf 15482395)) (node (lf 8470160935) (lf 8458838260885528) (lf 8470160935) (lf 8470160935)) (node (lf 111315) (lf 7894105623393334) (lf 111315) (lf 111315)) (node (lf 34557252273) (lf 6485351776406548) (lf 34557252273) (lf 34557252273))) (node (node (lf 31050256007) (lf 26216523816) (lf 31050256007) (lf 31050256007)) (node (lf 8809175004832922) (lf 15414401744926) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 65119) (lf 15348104454164) (lf 65119) (lf 65119)) (node (lf 65922747) (lf 9018903611069476) (lf 65922747) (lf 65922747))) (node (node (lf 16105367754402) (lf 27700010036) (lf 16105367754402) (lf 16105367754402)) (node (lf 35395) (lf 12805191785516) (lf 35395) (lf 35395)) (node (lf 64869095) (lf 16383604743228) (lf 64869095) (lf 64869095)) (node (lf 215327) (lf 9019316196368422) (lf 215327) (lf 215327)))))) (node (node (node (node (node (lf 9733) (lf 206113) (lf 9019453635322918) (lf 9733)) (node (lf 14641550885) (lf 30089971252) (lf 14641550885) (lf 14641550885)) (node (lf 11428729413) (lf 15416541862956) (lf 11428729413) (lf 11428729413)) (node (lf 62770855) (lf 16246166313022) (lf 62770855) (lf 62770855))) (node (node (lf 14179607584390) (lf 214345) (lf 9023439901874218) (lf 14179607584390)) (node (lf 20905766181932) (lf 6133646028722200) (lf 20905766181932) (lf 20905766181932)) (node (lf 6020121941324106766) (lf 16516057688110) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819943) (lf 7331286930716680) (lf 34288819943) (lf 34288819943))) (node (node (lf 49102491) (lf 215421) (lf 8316455798995000) (lf 49102491)) (node (lf 25684176563) (lf 8953343619162136) (lf 25684176563) (lf 25684176563)) (node (lf 108231) (lf 16517131442230) (lf 108231) (lf 108231)) (node (lf 8495820645179568) (lf 6485626654315540) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 8104935117636742) (lf 26216536104) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 16793237045) (lf 11979749611560) (lf 16793237045) (lf 16793237045)) (node (lf 114335) (lf 14522669618212) (lf 114335) (lf 114335)) (node (lf 17346910781) (lf 6908253586874404) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 9710085) (lf 204075) (lf 9020140830095398) (lf 9710085)) (node (lf 8468585999) (lf 24470419510) (lf 8468585999) (lf 8468585999)) (node (lf 54365831) (lf 24447577132) (lf 54365831) (lf 54365831)) (node (lf 61196969) (lf 7328538151626760) (lf 61196969) (lf 61196969))) (node (node (lf 47001235) (lf 218453) (lf 6697973597108272) (lf 47001235)) (node (lf 7933290003) (lf 13764315338776) (lf 7933290003) (lf 7933290003)) (node (lf 15192072783) (lf 7261747920015406) (lf 15192072783) (lf 15192072783)) (node (lf 8953285932850350) (lf 8313701382760462) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 15277104901262) (lf 11979106311192) (lf 9023441780922424) (lf 15277104901262)) (node (lf 94777) (lf 13765120645150) (lf 94777) (lf 94777)) (node (lf 23368217) (lf 16517671477306) (lf 23368217) (lf 23368217)) (node (lf 6705727163172169780) (lf 8315763772384276) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 7661177353) (lf 25007256620) (lf 7661177353) (lf 7661177353)) (node (lf 8470158879) (lf 7259960408300584) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 17622159654948) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34291441343) (lf 6697697108586532) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 70153) (lf 219445) (lf 8174891796815914) (lf 70153)) (node (lf 23802500751) (lf 26894727240) (lf 23802500751) (lf 23802500751)) (node (lf 28104298181) (lf 14183076237356) (lf 28104298181) (lf 28104298181)) (node (lf 62772907) (lf 6203875186985992) (lf 62772907) (lf 62772907))) (node (node (lf 14433815) (lf 197987) (lf 8389847126954032) (lf 14433815)) (node (lf 7664330261) (lf 8948808133663768) (lf 7664330261) (lf 7664330261)) (node (lf 43603) (lf 17478134069294) (lf 43603) (lf 43603)) (node (lf 17343765041) (lf 8386131711779854) (lf 17343765041) (lf 17343765041))) (node (node (lf 91811) (lf 17480959458328) (lf 8600954971672636) (lf 91811)) (node (lf 94889) (lf 12528165349406) (lf 94889) (lf 94889)) (node (lf 6237280849675981850) (lf 28486707276) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64875241) (lf 8598063384919060) (lf 64875241) (lf 64875241))) (node (node (lf 31317118601) (lf 34142485548) (lf 31317118601) (lf 31317118601)) (node (lf 66944671) (lf 7893828866436136) (lf 66944671) (lf 66944671)) (node (lf 8530729332999330) (lf 16240641877546) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 67494625) (lf 8316590553594916) (lf 67494625) (lf 67494625)))) (node (node (node (lf 13766483841670) (lf 220475) (lf 6697972791801898) (lf 13766483841670)) (node (lf 32123997839) (lf 16522790363232) (lf 32123997839) (lf 32123997839)) (node (lf 104011) (lf 15421642156076) (lf 104011) (lf 104011)) (node (lf 62248164) (lf 6486037360566280) (lf 62248164) (lf 62248164))) (node (node (lf 14955017) (lf 209263) (lf 8597929972496434) (lf 14955017)) (node (lf 15719492117) (lf 8457051554477080) (lf 15719492117) (lf 15719492117)) (node (lf 8600134121530516) (lf 34124372020) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244369) (lf 6203739358644244) (lf 32409244369) (lf 32409244369))) (node (node (lf 13838864935) (lf 15419376713758) (lf 8319482677219408) (lf 13838864935)) (node (lf 25416263339) (lf 8457052359783454) (lf 25416263339) (lf 25416263339)) (node (lf 25475661) (lf 14311929716744) (lf 25475661) (lf 25475661)) (node (lf 17625267679416) (lf 9018628733160484) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 7931189803) (lf 26218133550) (lf 7931189803) (lf 7931189803)) (node (lf 67468977) (lf 8458428091505704) (lf 67468977) (lf 67468977)) (node (lf 62245573) (lf 16246163167282) (lf 62245573) (lf 62245573)) (node (lf 208137) (lf 6696735304340518) (lf 208137) (lf 208137))))) (node (node (node (node (lf 34315) (lf 204069) (lf 8175441015762982) (lf 34315)) (node (lf 14645748269) (lf 42793012) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336398889988) (lf 24441808940) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 15194165801) (lf 16386969361516) (lf 15194165801) (lf 15194165801))) (node (node (lf 46472841) (lf 216397) (lf 6697286402335792) (lf 46472841)) (node (lf 46489257) (lf 7048439709847576) (lf 46489257) (lf 46489257)) (node (lf 32132402831) (lf 12530318601262) (lf 32132402831) (lf 32132402831)) (node (lf 34288819887) (lf 8597924335351816) (lf 34288819887) (lf 34288819887))) (node (node (lf 96923) (lf 210303) (lf 8175855748545592) (lf 96923)) (node (lf 25684176551) (lf 11566092144670) (lf 25684176551) (lf 25684176551)) (node (lf 126687) (lf 8952248134058038) (lf 126687) (lf 126687)) (node (lf 124531) (lf 8385582761268244) (lf 124531) (lf 124531))) (node (node (lf 7661178405) (lf 15419379335208) (lf 7661178405) (lf 7661178405)) (node (lf 11126790997698604) (lf 13766462822440) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 33866321) (lf 14523743364132) (lf 33866321) (lf 33866321)) (node (lf 6849983639570135100) (lf 8385997225615396) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 3936775) (lf 198961) (lf 8598065800838182) (lf 3936775)) (node (lf 6319525391) (lf 13770116599866) (lf 6319525391) (lf 6319525391)) (node (lf 9816541705) (lf 16517131430956) (lf 9816541705) (lf 9816541705)) (node (lf 61182633) (lf 5992631513925640) (lf 61182633) (lf 61182633))) (node (node (lf 11422413333) (lf 217431) (lf 8316454725253168) (lf 11422413333)) (node (lf 5516420680164066322) (lf 15413589071896) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15192072777) (lf 15416541878318) (lf 15192072777) (lf 15192072777)) (node (lf 15195757137) (lf 6625951021549582) (lf 15195757137) (lf 15195757137))) (node (node (lf 7824008685366414) (lf 13424765463576) (lf 8598068753628220) (lf 7824008685366414)) (node (lf 7664325145) (lf 15414394378270) (lf 7664325145) (lf 7664325145)) (node (lf 56994457) (lf 16519547361352) (lf 56994457) (lf 56994457)) (node (lf 32946899156) (lf 6697694961102868) (lf 32946899156) (lf 32946899156))) (node (node (lf 14107828777) (lf 42768428) (lf 14107828777) (lf 14107828777)) (node (lf 11192967450090526) (lf 8948810281147432) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 117443) (lf 14525086070822) (lf 117443) (lf 117443)) (node (lf 9024755801373886) (lf 8386546981433380) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 9293627404848132) (lf 214327) (lf 6486179362923562) (lf 9293627404848132)) (node (lf 32124526247) (lf 30115938380) (lf 32124526247) (lf 32124526247)) (node (lf 31327621829) (lf 17481623703596) (lf 31327621829) (lf 31327621829)) (node (lf 16805844557) (lf 7329775102217224) (lf 16805844557) (lf 16805844557))) (node (node (lf 48050839) (lf 199017) (lf 9023990462998576) (lf 48050839)) (node (lf 15719492147) (lf 20421044248) (lf 15719492147) (lf 15719492147)) (node (lf 108179) (lf 17479207775284) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 6909075267811342) (lf 15194169905) (lf 15194169905))) (node (node (lf 5262036981152760836) (lf 26213898270) (lf 9023442317793340) (lf 5262036981152760836)) (node (lf 8471737907) (lf 14177439082526) (lf 8471737907) (lf 8471737907)) (node (lf 128733) (lf 8459670142369870) (lf 128733) (lf 128733)) (node (lf 64869049) (lf 8319474624155668) (lf 64869049) (lf 64869049))) (node (node (lf 31321313957) (lf 13424771230766) (lf 31321313957) (lf 31321313957)) (node (lf 25684696735) (lf 8457053701960744) (lf 25684696735) (lf 25684696735)) (node (lf 27576901) (lf 16383600024618) (lf 27576901) (lf 27576901)) (node (lf 201607) (lf 8317002870458404) (lf 201607) (lf 201607)))) (node (node (node (lf 10611334663) (lf 205117) (lf 8316453919946794) (lf 10611334663)) (node (lf 8385998717799566) (lf 32263436400) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 10891859525) (lf 16522768597036) (lf 10891859525) (lf 10891859525)) (node (lf 17075330607) (lf 8174887233413128) (lf 17075330607) (lf 17075330607))) (node (node (lf 12664958429320) (lf 218023) (lf 8386961177345074) (lf 12664958429320)) (node (lf 5552520258781464596) (lf 8458013627158552) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 61017) (lf 17483234322484) (lf 61017) (lf 61017)) (node (lf 34557254377) (lf 6696320571557908) (lf 34557254377) (lf 34557254377))) (node (node (lf 5299825683971458054) (lf 17480961031198) (lf 9023445002147920) (lf 5299825683971458054)) (node (lf 25684698795) (lf 15414394394654) (lf 25684698795) (lf 25684698795)) (node (lf 32815693) (lf 14522663851022) (lf 32815693) (lf 32815693)) (node (lf 128635) (lf 6626366291203108) (lf 128635) (lf 128635))) (node (node (lf 5372024290913567754) (lf 25007256628) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 67465905) (lf 15415743922216) (lf 67465905) (lf 67465905)) (node (lf 60132005) (lf 16246164740152) (lf 60132005) (lf 60132005)) (node (lf 199957) (lf 6486041387098150) (lf 199957) (lf 199957))))) (node (node (node (node (lf 83591) (lf 200999) (lf 9019865952186406) (lf 83591)) (node (lf 89647) (lf 12806293058614) (lf 89647) (lf 89647)) (node (lf 15696547384002) (lf 27669325868) (lf 15696547384002) (lf 15696547384002)) (node (lf 12674084653010984) (lf 5991119685426184) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 107145) (lf 213327) (lf 6627329974497328) (lf 107145)) (node (lf 63267503) (lf 7892864646271000) (lf 63267503) (lf 63267503)) (node (lf 8389164252630158) (lf 12530331184174) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288291535) (lf 7331836686534664) (lf 34288291535) (lf 34288291535))) (node (node (lf 113341) (lf 217471) (lf 9020280684969016) (lf 113341)) (node (lf 24608853655) (lf 7892865451577374) (lf 24608853655) (lf 24608853655)) (node (lf 126615) (lf 7895068232945722) (lf 126615) (lf 126615)) (node (lf 64349875) (lf 6626776460582932) (lf 64349875) (lf 64349875))) (node (node (lf 6587436553) (lf 17477338463272) (lf 6587436553) (lf 6587436553)) (node (lf 96955) (lf 15415736555560) (lf 96955) (lf 96955)) (node (lf 17622443342032) (lf 14525085546532) (lf 17622443342032) (lf 17622443342032)) (node (lf 130687) (lf 6626916047021092) (lf 130687) (lf 130687)))) (node (node (node (lf 39654023) (lf 207153) (lf 9023439365003302) (lf 39654023)) (node (lf 14910510607) (lf 16518895689786) (lf 14910510607) (lf 14910510607)) (node (lf 14116229701) (lf 24984450092) (lf 14116229701) (lf 14116229701)) (node (lf 28628523) (lf 6625950216243208) (lf 28628523) (lf 28628523))) (node (node (lf 40184467) (lf 218459) (lf 8316592164207664) (lf 40184467)) (node (lf 32664020627) (lf 11977603701784) (lf 32664020627) (lf 32664020627)) (node (lf 32401366729) (lf 7895891256059950) (lf 32401366729) (lf 32401366729)) (node (lf 15195755057) (lf 6696457205206030) (lf 15195755057) (lf 15195755057))) (node (node (lf 75546648) (lf 26212341784) (lf 8317006091683900) (lf 75546648)) (node (lf 21448141328408) (lf 11978409008158) (lf 21448141328408) (lf 21448141328408)) (node (lf 56988313) (lf 8459669337063496) (lf 56988313) (lf 56988313)) (node (lf 130807) (lf 9019863536267284) (lf 130807) (lf 130807))) (node (node (lf 24874667685) (lf 28505319468) (lf 24874667685) (lf 24874667685)) (node (lf 50165423) (lf 22568527912) (lf 50165423) (lf 50165423)) (node (lf 118467) (lf 14524550246442) (lf 118467) (lf 118467)) (node (lf 17347443297) (lf 6909078220601380) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 40178311) (lf 201017) (lf 8315766725174314) (lf 40178311)) (node (lf 25681548967) (lf 14596229081166) (lf 25681548967) (lf 25681548967)) (node (lf 31325522569) (lf 32241653804) (lf 31325522569) (lf 31325522569)) (node (lf 16805841485) (lf 6204150064894984) (lf 16805841485) (lf 16805841485))) (node (node (lf 48053911) (lf 207209) (lf 8316180115779634) (lf 48053911)) (node (lf 8202250789) (lf 16513104898072) (lf 8202250789) (lf 8202250789)) (node (lf 6128138514200037396) (lf 17479744648244) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6633810031209914416) (lf 8386818906552334) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 5263726381305709572) (lf 12528863702046) (lf 8390123883911230) (lf 5263726381305709572)) (node (lf 5658706694147429402) (lf 21238933534) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108235) (lf 8953353282838624) (lf 108235) (lf 108235)) (node (lf 64344761) (lf 5992772710976548) (lf 64344761) (lf 64344761))) (node (node (lf 31319216777) (lf 13770113454126) (lf 31319216777) (lf 31319216777)) (node (lf 34275684015) (lf 7472853348814888) (lf 34275684015) (lf 34275684015)) (node (lf 30722629) (lf 14525088692272) (lf 30722629) (lf 30722629)) (node (lf 207763) (lf 8390120394250276) (lf 207763) (lf 207763)))) (node (node (node (lf 9505146765057542) (lf 222127) (lf 8316591358901290) (lf 9505146765057542)) (node (lf 90673) (lf 10878089968664) (lf 90673) (lf 90673)) (node (lf 11687544482993220) (lf 17486992433196) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 14925209135) (lf 7330599735944200) (lf 14925209135) (lf 14925209135))) (node (node (lf 14868143221896) (lf 207221) (lf 8599304362041394) (lf 14868143221896)) (node (lf 8470687271) (lf 16513104910360) (lf 8470687271) (lf 8470687271)) (node (lf 60999) (lf 32244817972) (lf 60999) (lf 60999)) (node (lf 34557254321) (lf 8314801699702804) (lf 34557254321) (lf 34557254321))) (node (node (lf 24606232199) (lf 13423695911976) (lf 9023998516062316) (lf 24606232199)) (node (lf 33737762475) (lf 8458426749328414) (lf 33737762475) (lf 33737762475)) (node (lf 114271) (lf 14521860114452) (lf 114271) (lf 114271)) (node (lf 66975475) (lf 8315216164049956) (lf 66975475) (lf 66975475))) (node (node (lf 16105367754402) (lf 42768436) (lf 16105367754402) (lf 16105367754402)) (node (lf 34409642160) (lf 17477328762920) (lf 34409642160) (lf 34409642160)) (node (lf 27577895) (lf 16246165788732) (lf 27577895) (lf 27577895)) (node (lf 220441) (lf 8174891259944998) (lf 220441) (lf 220441))))) (node (node (node (node (lf 26080781446) (lf 208167) (lf 8175715893671974) (lf 26080781446)) (node (lf 14911036971) (lf 15417633194038) (lf 14911036971) (lf 14911036971)) (node (lf 54366919) (lf 32532524) (lf 54366919) (lf 54366919)) (node (lf 61197993) (lf 7328125834763272) (lf 61197993) (lf 61197993))) (node (node (lf 13380115) (lf 209233) (lf 8316179847344176) (lf 13380115)) (node (lf 123569) (lf 11977602127896) (lf 123569) (lf 123569)) (node (lf 13040393805) (lf 7471892081439790) (lf 13040393805) (lf 13040393805)) (node (lf 8953355324476590) (lf 8388192490790920) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 8138255) (lf 11566789447704) (lf 8599305167347768) (lf 8138255)) (node (lf 8668436978558102) (lf 11978407434270) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374409) (lf 8458842824288314) (lf 23374409) (lf 23374409)) (node (lf 125557) (lf 6486176410133524) (lf 125557) (lf 125557))) (node (node (lf 14103629321) (lf 42756140) (lf 14103629321) (lf 14103629321)) (node (lf 17062196791) (lf 11979751185448) (lf 17062196791) (lf 17062196791)) (node (lf 58981) (lf 16247770109988) (lf 58981) (lf 58981)) (node (lf 6886012574026480702) (lf 8386134664569892) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 43851399) (lf 202035) (lf 6486041923969066) (lf 43851399)) (node (lf 14914706959) (lf 26894702664) (lf 14914706959) (lf 14914706959)) (node (lf 14116229641) (lf 16517668303916) (lf 14116229641) (lf 14116229641)) (node (lf 62248651) (lf 8314800089090056) (lf 62248651) (lf 62248651))) (node (node (lf 28494080658) (lf 215393) (lf 8177091625394224) (lf 28494080658)) (node (lf 16655124874386) (lf 11977609993240) (lf 16655124874386) (lf 16655124874386)) (node (lf 59089609) (lf 15416549228590) (lf 59089609) (lf 59089609)) (node (lf 17343765097) (lf 8315213211259918) (lf 17343765097) (lf 17343765097))) (node (node (lf 26147) (lf 16514591809560) (lf 8388199470112828) (lf 26147)) (node (lf 94903) (lf 7893277768440862) (lf 94903) (lf 94903)) (node (lf 47643) (lf 15420836846668) (lf 47643) (lf 47643)) (node (lf 64874167) (lf 8316450967156756) (lf 64874167) (lf 64874167))) (node (node (lf 23800925833) (lf 32263430188) (lf 23800925833) (lf 23800925833)) (node (lf 50163359) (lf 16515252381736) (lf 50163359) (lf 50163359)) (node (lf 120483) (lf 14525355555882) (lf 120483) (lf 120483)) (node (lf 67501793) (lf 8386821859342372) (lf 67501793) (lf 67501793)))) (node (node (node (lf 27022135943) (lf 212283) (lf 6908804147998762) (lf 27022135943)) (node (lf 32128196267) (lf 17482447125582) (lf 32128196267) (lf 32128196267)) (node (lf 8177095005538440) (lf 15420836846636) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32274502884) (lf 6907837511914504) (lf 32274502884) (lf 32274502884))) (node (node (lf 6565385) (lf 197999) (lf 6697973865543730) (lf 6565385)) (node (lf 15718443557) (lf 7893826718952472) (lf 15718443557) (lf 15718443557)) (node (lf 29718055573) (lf 28476217396) (lf 29718055573) (lf 29718055573)) (node (lf 34557255405) (lf 8601223675566094) (lf 34557255405) (lf 34557255405))) (node (node (lf 30645766818) (lf 26213914654) (lf 9023992342046782) (lf 30645766818)) (node (lf 5660817893911712794) (lf 8949358694788126) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 104091) (lf 15348101308424) (lf 104091) (lf 104091)) (node (lf 67482297) (lf 6696460157996068) (lf 67482297) (lf 67482297))) (node (node (lf 8174891678910600) (lf 15416559452206) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 50166449) (lf 8950596987555880) (lf 50166449) (lf 50166449)) (node (lf 64344805) (lf 16246162642992) (lf 64344805) (lf 64344805)) (node (lf 200969) (lf 9023988852385828) (lf 200969) (lf 200969)))) (node (node (node (lf 45956751) (lf 206149) (lf 8317828309491754) (lf 45956751)) (node (lf 15179471401) (lf 7892177451498520) (lf 15179471401) (lf 15179471401)) (node (lf 106063) (lf 13767268132910) (lf 106063) (lf 106063)) (node (lf 6597710727469374510) (lf 8175436989231112) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 81563) (lf 201607) (lf 6697974670850104) (lf 81563)) (node (lf 5586648824694721558) (lf 8459662894612504) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 114393) (lf 8457055581008950) (lf 114393) (lf 114393)) (node (lf 32407659185) (lf 6626089265810452) (lf 32407659185) (lf 32407659185))) (node (node (lf 31052353159) (lf 12529536101416) (lf 31052353159) (lf 31052353159)) (node (lf 8809175004828826) (lf 8952244912832542) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 48671) (lf 16246155302932) (lf 48671) (lf 48671)) (node (lf 65918651) (lf 6274934884556836) (lf 65918651) (lf 65918651))) (node (node (lf 6588487205) (lf 28496930868) (lf 6588487205) (lf 6588487205)) (node (lf 101059) (lf 13767268129836) (lf 101059) (lf 101059)) (node (lf 61198023) (lf 17617452574268) (lf 61198023) (lf 61198023)) (node (lf 217375) (lf 6486178826052646) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 34309) (lf 198949) (lf 6627328632320038) (lf 34309)) (node (lf 14645746219) (lf 30115938356) (lf 14645746219) (lf 14645746219)) (node (lf 13576213061) (lf 16516057685036) (lf 13576213061) (lf 13576213061)) (node (lf 64868007) (lf 16247776925758) (lf 64868007) (lf 64868007))) (node (node (lf 73353) (lf 218441) (lf 9023989657692202) (lf 73353)) (node (lf 20905766181928) (lf 11565286838296) (lf 20905766181928) (lf 20905766181928)) (node (lf 6020685853485732878) (lf 23386417198) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409243343) (lf 8175711867140104) (lf 32409243343) (lf 32409243343))) (node (node (lf 49100435) (lf 217469) (lf 8386824543696952) (lf 49100435)) (node (lf 24878343847) (lf 17475181279256) (lf 24878343847) (lf 24878343847)) (node (lf 126675) (lf 8458429970553910) (lf 126675) (lf 126675)) (node (lf 9023792654426288) (lf 6626364143719444) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 8104935922943110) (lf 14182428744744) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 16793237037) (lf 22562232360) (lf 16793237037) (lf 16793237037)) (node (lf 115297) (lf 15347303339044) (lf 115297) (lf 115297)) (node (lf 16807942717) (lf 7330466055086116) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18098693) (lf 216365) (lf 8175853332626470) (lf 18098693)) (node (lf 14914708015) (lf 26220230710) (lf 14914708015) (lf 14914708015)) (node (lf 8106588688450694) (lf 14180660309036) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 63296201) (lf 8313700577454088) (lf 63296201) (lf 63296201))) (node (node (lf 47003283) (lf 221525) (lf 6909079831214128) (lf 47003283)) (node (lf 15450533427) (lf 20421040152) (lf 15450533427) (lf 15450533427)) (node (lf 13040392777) (lf 7895066622332974) (lf 13040392777) (lf 13040392777)) (node (lf 123505) (lf 8384070127462414) (lf 123505) (lf 123505))) (node (node (lf 15281266963606) (lf 13423691717656) (lf 9023991536740408) (lf 15281266963606)) (node (lf 7664855593) (lf 21226346526) (lf 7664855593) (lf 7664855593)) (node (lf 59093717) (lf 14183076239432) (lf 59093717) (lf 59093717)) (node (lf 13097123361892404) (lf 8597238751192084) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 14107824677) (lf 26221245484) (lf 14107824677) (lf 14107824677)) (node (lf 17062194735) (lf 7893279110618152) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 14522670142502) (lf 118501) (lf 118501)) (node (lf 9024756340350174) (lf 7331015810904100) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9808654857) (lf 220469) (lf 8315629286219818) (lf 9808654857)) (node (lf 32124526251) (lf 27700010060) (lf 32124526251) (lf 32124526251)) (node (lf 31325523653) (lf 15420031537196) (lf 31325523653) (lf 31325523653)) (node (lf 65918635) (lf 6485350165793800) (lf 65918635) (lf 65918635))) (node (node (lf 40185491) (lf 200035) (lf 8390122004863024) (lf 40185491)) (node (lf 15718443571) (lf 12527360043032) (lf 15718443571) (lf 15718443571)) (node (lf 109267) (lf 12806265531444) (lf 109267) (lf 109267)) (node (lf 15195218481) (lf 7331012858114062) (lf 15195218481) (lf 15195218481))) (node (node (lf 84517) (lf 11566791020574) (lf 9023167439884348) (lf 84517)) (node (lf 94873) (lf 12803044304926) (lf 94873) (lf 94873)) (node (lf 114397) (lf 17483234322508) (lf 114397) (lf 114397)) (node (lf 64875193) (lf 8317000722974740) (lf 64875193) (lf 64875193))) (node (node (lf 24876765861) (lf 23396640814) (lf 24876765861) (lf 24876765861)) (node (lf 25684700847) (lf 8949360036965416) (lf 25684700847) (lf 25684700847)) (node (lf 117349) (lf 16246161070122) (lf 117349) (lf 117349)) (node (lf 131825) (lf 8386959298296868) (lf 131825) (lf 131825)))) (node (node (node (lf 11279883) (lf 198973) (lf 6909079025907754) (lf 11279883)) (node (lf 32128196239) (lf 30107564128) (lf 32128196239) (lf 32128196239)) (node (lf 20748875) (lf 16521157978156) (lf 20748875) (lf 20748875)) (node (lf 63036132) (lf 6626774849970184) (lf 63036132) (lf 63036132))) (node (node (lf 5047131659050690568) (lf 211313) (lf 9020142440708146) (lf 5047131659050690568)) (node (lf 15717386773) (lf 12802256303128) (lf 15717386773) (lf 15717386773)) (node (lf 8600133718083732) (lf 15420836846644) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244337) (lf 6274108103346196) (lf 32409244337) (lf 32409244337))) (node (node (lf 5298136284355380230) (lf 16518888349726) (lf 8389851421921360) (lf 5298136284355380230)) (node (lf 25416263323) (lf 12803061609502) (lf 25416263323) (lf 25416263323)) (node (lf 32817757) (lf 15352396292104) (lf 32817757) (lf 32817757)) (node (lf 16937801330872) (lf 6204153822991396) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 5370334616419582986) (lf 17478143769646) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 49640113) (lf 14178793331752) (lf 49640113) (lf 49640113)) (node (lf 62245541) (lf 16247773780018) (lf 62245541) (lf 62245541)) (node (lf 197903) (lf 8315216432485414) (lf 197903) (lf 197903))))) (node (node (node (node (lf 34323) (lf 207141) (lf 8316178505166886) (lf 34323)) (node (lf 14645746213) (lf 51181620) (lf 14645746213) (lf 14645746213)) (node (lf 5840189336935760900) (lf 24979728428) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674084653025320) (lf 16799286225004) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 54861449) (lf 218445) (lf 8315767530480688) (lf 54861449)) (node (lf 32392961705) (lf 11565293129752) (lf 32392961705) (lf 32392961705)) (node (lf 8389164252632262) (lf 7260510969424942) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409231023) (lf 9020136803563528) (lf 32409231023) (lf 32409231023))) (node (node (lf 96917) (lf 211867) (lf 8316593237949496) (lf 96917)) (node (lf 24878337687) (lf 6415121812836382) (lf 24878337687) (lf 24878337687)) (node (lf 114327) (lf 16517134606390) (lf 114327) (lf 114327)) (node (lf 32303731) (lf 8596688995374100) (lf 32303731) (lf 32303731))) (node (node (lf 5513169417) (lf 16515265781800) (lf 5513169417) (lf 5513169417)) (node (lf 21732013667372) (lf 22568523816) (lf 21732013667372) (lf 21732013667372)) (node (lf 6345578553394901072) (lf 15348377084964) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 6849983639568037948) (lf 8597103459721252) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 10228231) (lf 201009) (lf 9020278269049894) (lf 10228231)) (node (lf 14910510631) (lf 26221254714) (lf 14910510631) (lf 14910510631)) (node (lf 14112034313) (lf 24460160044) (lf 14112034313) (lf 14112034313)) (node (lf 8460291869348008) (lf 6203737748031496) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 9716662359303172) (lf 218455) (lf 8386823469955120) (lf 9716662359303172)) (node (lf 5516420955041973266) (lf 16513104893976) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 11829656495364168) (lf 17478134044718) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 15195757105) (lf 7329638468569102) (lf 15195757105) (lf 15195757105))) (node (node (lf 25443865) (lf 12803740038168) (lf 9020281221839932) (lf 25443865)) (node (lf 10981448363298840) (lf 16513910200350) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 115417) (lf 7895482428857416) (lf 115417) (lf 115417)) (node (lf 126583) (lf 7331013663420436) (lf 126583) (lf 126583))) (node (node (lf 14105727497) (lf 51157036) (lf 14105727497) (lf 14105727497)) (node (lf 11197297449266222) (lf 12529507526696) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 117411) (lf 14523476500522) (lf 117411) (lf 117411)) (node (lf 8989227831901374) (lf 8597653215539236) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 4758337233296296964) (lf 219447) (lf 6626916852327466) (lf 4758337233296296964)) (node (lf 25682075279) (lf 32263430220) (lf 25682075279) (lf 25682075279)) (node (lf 28104297097) (lf 27669338156) (lf 28104297097) (lf 28104297097)) (node (lf 16806894157) (lf 8174200038640648) (lf 16806894157) (lf 16806894157))) (node (node (lf 41758355) (lf 201065) (lf 6627330242932786) (lf 41758355)) (node (lf 7126927893) (lf 14176633776152) (lf 7126927893) (lf 7126927893)) (node (lf 109141) (lf 15418152481844) (lf 109141) (lf 109141)) (node (lf 17343750705) (lf 7331287736023054) (lf 17343750705) (lf 17343750705))) (node (node (lf 5263726381306497570) (lf 13423693290526) (lf 9023579756747836) (lf 5263726381306497570)) (node (lf 8471737899) (lf 14589757515806) (lf 8471737899) (lf 8471737899)) (node (lf 113307) (lf 8952251355283534) (lf 113307) (lf 113307)) (node (lf 67496681) (lf 8601224480872468) (lf 67496681) (lf 67496681))) (node (node (lf 31317117577) (lf 12805219316782) (lf 31317117577) (lf 31317117577)) (node (lf 34275686063) (lf 12804403786792) (lf 34275686063) (lf 34275686063)) (node (lf 27576869) (lf 16795916888106) (lf 27576869) (lf 27576869)) (node (lf 203659) (lf 8317827504185380) (lf 203659) (lf 203659)))) (node (node (node (lf 10615537167) (lf 197951) (lf 8386822664648746) (lf 10615537167)) (node (lf 8386960926004366) (lf 17487010528368) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 14649955909) (lf 30097326124) (lf 14649955909) (lf 14649955909)) (node (lf 15195741743) (lf 8315624722817032) (lf 15195741743) (lf 15195741743))) (node (node (lf 14863981684872) (lf 199029) (lf 8598067411450930) (lf 14863981684872)) (node (lf 93751) (lf 8950594840072216) (lf 93751) (lf 93751)) (node (lf 45591) (lf 16522768597044) (lf 45591) (lf 45591)) (node (lf 32408720081) (lf 6907426805663764) (lf 32408720081) (lf 32408720081))) (node (node (lf 5299825684776764422) (lf 22591330344) (lf 8390129521055848) (lf 5299825684776764422)) (node (lf 25684694683) (lf 16513910216734) (lf 25684694683) (lf 25684694683)) (node (lf 59095765) (lf 15349176627214) (lf 59095765) (lf 59095765)) (node (lf 33356411) (lf 6696735035905060) (lf 33356411) (lf 33356411))) (node (node (lf 5372024291182003210) (lf 26221245492) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25550745776) (lf 8952246255009832) (lf 25550745776) (lf 25550745776)) (node (lf 8601235784829092) (lf 16247775352888) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 205077) (lf 6626778876502054) (lf 205077) (lf 205077))))) (node (node (node (node (lf 99975) (lf 202023) (lf 6697972254930982) (lf 99975)) (node (lf 6589011495) (lf 13770115551286) (lf 6589011495) (lf 6589011495)) (node (lf 30657317570) (lf 28476205100) (lf 30657317570) (lf 30657317570)) (node (lf 12674084652486696) (lf 6202225919532040) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 107185) (lf 215375) (lf 6697698719199280) (lf 107185)) (node (lf 90793) (lf 8455814603886616) (lf 90793) (lf 90793)) (node (lf 8389164117101710) (lf 8949360842271790) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288291503) (lf 8387367857063944) (lf 34288291503) (lf 34288291503))) (node (node (lf 29577262228) (lf 219519) (lf 8317005554812984) (lf 29577262228)) (node (lf 25683644055) (lf 8455815409192990) (lf 25683644055) (lf 25683644055)) (node (lf 8670640303869078) (lf 14593515624506) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64874163) (lf 8315626333429780) (lf 64874163) (lf 64874163))) (node (node (lf 14105727527) (lf 17480963652648) (lf 14105727527) (lf 14105727527)) (node (lf 97855) (lf 16515252377640) (lf 97855) (lf 97855)) (node (lf 17622443339984) (lf 15349719267364) (lf 17622443339984) (lf 17622443339984)) (node (lf 17347436095) (lf 6697284791723044) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 43848327) (lf 208177) (lf 9023576803957798) (lf 43848327)) (node (lf 8468057615) (lf 25007290426) (lf 8468057615) (lf 8468057615)) (node (lf 11964549641) (lf 14181197181996) (lf 11964549641) (lf 11964549641)) (node (lf 29152811) (lf 6696318960945160) (lf 29152811) (lf 29152811))) (node (node (lf 28628560531) (lf 207763) (lf 8598067143015472) (lf 28628560531)) (node (lf 12806297306258) (lf 6415533324393496) (lf 12806297306258) (lf 12806297306258)) (node (lf 54894281) (lf 14591915501614) (lf 54894281) (lf 54894281)) (node (lf 17343766097) (lf 8314938333350926) (lf 17343766097) (lf 17343766097))) (node (node (lf 18979) (lf 14182424550424) (lf 9020693538703420) (lf 18979)) (node (lf 21448140804120) (lf 6415534129699870) (lf 21448140804120) (lf 21448140804120)) (node (lf 111257) (lf 8952250549977160) (lf 111257) (lf 111257)) (node (lf 126695) (lf 6697969839011860) (lf 126695) (lf 126695))) (node (node (lf 22726658697) (lf 30107549740) (lf 22726658697) (lf 22726658697)) (node (lf 50165407) (lf 14178781259816) (lf 50165407) (lf 50165407)) (node (lf 118435) (lf 15349183967274) (lf 118435) (lf 118435)) (node (lf 17347437153) (lf 7331290688813092) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 44372615) (lf 205113) (lf 8386135469876266) (lf 44372615)) (node (lf 23533014671) (lf 15420862808142) (lf 23533014671) (lf 23533014671)) (node (lf 31329718921) (lf 32544812) (lf 31329718921) (lf 31329718921)) (node (lf 16805829165) (lf 6485625043702792) (lf 16805829165) (lf 16805829165))) (node (node (lf 48049799) (lf 209257) (lf 8386548860481586) (lf 48049799)) (node (lf 8202250773) (lf 20433627160) (lf 8202250773) (lf 8202250773)) (node (lf 6128983214411523092) (lf 26863505460) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6633810031208865840) (lf 9020137608869902) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 44124834) (lf 13424767036446) (lf 8601230118017086) (lf 44124834)) (node (lf 5660817894048293930) (lf 17475986548766) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128723) (lf 15343537888264) (lf 128723) (lf 128723)) (node (lf 64336569) (lf 6203878945082404) (lf 64336569) (lf 64336569))) (node (node (lf 31321313929) (lf 26218108974) (lf 31321313929) (lf 31321313929)) (node (lf 34275679903) (lf 7895065817026600) (lf 34275679903) (lf 34275679903)) (node (lf 30722597) (lf 15349722413104) (lf 30722597) (lf 30722597)) (node (lf 215971) (lf 8601226628356132) (lf 215971) (lf 215971)))) (node (node (node (lf 41754247) (lf 198981) (lf 8386960103603242) (lf 41754247)) (node (lf 6589012521) (lf 6132958833949720) (lf 6589012521) (lf 6589012521)) (node (lf 11688643994620996) (lf 34124396588) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17074789935) (lf 6627324605788168) (lf 17074789935) (lf 17074789935))) (node (node (lf 14868143220872) (lf 203659) (lf 8601228507404338) (lf 14868143220872)) (node (lf 7664848407) (lf 20433639448) (lf 7664848407) (lf 7664848407)) (node (lf 60951) (lf 17486992433204) (lf 60951) (lf 60951)) (node (lf 32408707761) (lf 8596276678510612) (lf 32408707761) (lf 32408707761))) (node (node (lf 24607805063) (lf 22591334440) (lf 24607805063) (lf 24607805063)) (node (lf 6697975103968410) (lf 8951007962242078) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 49759) (lf 15346493835284) (lf 49759) (lf 49759)) (node (lf 66975467) (lf 8385584908751908) (lf 66975467) (lf 66975467))) (node (node (lf 31452649122) (lf 51157044) (lf 31452649122) (lf 31452649122)) (node (lf 34409640112) (lf 23367539756) (lf 34409640112) (lf 34409640112)) (node (lf 29150759) (lf 16243057802812) (lf 29150759) (lf 29150759)) (node (lf 210207) (lf 8315628749348902) (lf 210207) (lf 210207))))) (node (node (node (node (lf 5509637) (lf 197931) (lf 8316453383075878) (lf 5509637)) (node (lf 8468586023) (lf 15419383005238) (lf 8468586023) (lf 8468586023)) (node (lf 60658375) (lf 34124359724) (lf 60658375) (lf 60658375)) (node (lf 63296229) (lf 5780425768183816) (lf 63296229) (lf 63296229))) (node (node (lf 39660179) (lf 211285) (lf 8386548592046128) (lf 39660179)) (node (lf 91699) (lf 20414748696) (lf 91699) (lf 91699)) (node (lf 15187877453) (lf 7894104549651502) (lf 15187877453) (lf 15187877453)) (node (lf 8460704723606702) (lf 8599298724896776) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 16530959) (lf 13422886408216) (lf 8319479455993912) (lf 16530959)) (node (lf 8668024526163094) (lf 21220055070) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23374361) (lf 8459667458015290) (lf 23374361) (lf 23374361)) (node (lf 16807930421) (lf 6626913899537428) (lf 16807930421) (lf 16807930421))) (node (node (lf 7663276581) (lf 51144748) (lf 7663276581) (lf 7663276581)) (node (lf 8471207455) (lf 6415535471877160) (lf 8471207455) (lf 8471207455)) (node (lf 54887) (lf 16795915315236) (lf 54887) (lf 54887)) (node (lf 6886012573489609790) (lf 8597240898675748) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 52240007) (lf 205107) (lf 6626779413372970) (lf 52240007)) (node (lf 5444222897720151054) (lf 14183106911304) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 5912387943877872708) (lf 24997033004) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248619) (lf 8596275067897864) (lf 62248619) (lf 62248619))) (node (node (lf 77335) (lf 217441) (lf 8317829114798128) (lf 77335)) (node (lf 8527424342803602) (lf 7893276963134488) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 63283913) (lf 8952247060316206) (lf 63283913) (lf 63283913)) (node (lf 15195230801) (lf 8385581955961870) (lf 15195230801) (lf 15195230801))) (node (node (lf 84643) (lf 16518886776856) (lf 9021518172430396) (lf 84643)) (node (lf 24878338713) (lf 8456227726056478) (lf 24878338713) (lf 24878338713)) (node (lf 63059) (lf 16520352668748) (lf 63059) (lf 63059)) (node (lf 66973415) (lf 8597925945964564) (lf 66973415) (lf 66973415))) (node (node (lf 31319216807) (lf 42793004) (lf 31319216807) (lf 31319216807)) (node (lf 66944695) (lf 22581110824) (lf 66944695) (lf 66944695)) (node (lf 124611) (lf 14526160865322) (lf 124611) (lf 124611)) (node (lf 131839) (lf 8597928093448228) (lf 131839) (lf 131839)))) (node (node (node (lf 44380809) (lf 215355) (lf 8316179042037802) (lf 44380809)) (node (lf 32123999887) (lf 15421668114516) (lf 32123999887) (lf 32123999887)) (node (lf 8177644761352328) (lf 16520352668716) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32274502884) (lf 7330049980126216) (lf 32274502884) (lf 32274502884))) (node (node (lf 6564361) (lf 201071) (lf 8175717504284722) (lf 6564361)) (node (lf 15718443541) (lf 8456776676568088) (lf 15718443541) (lf 15718443541)) (node (lf 32939281045) (lf 30089975860) (lf 32939281045) (lf 32939281045)) (node (lf 32409246417) (lf 9023436143777806) (lf 32409246417) (lf 32409246417))) (node (node (lf 59853474) (lf 14182426123294) (lf 8317831799152708) (lf 59853474)) (node (lf 25685227187) (lf 12803049026590) (lf 25685227187) (lf 25685227187)) (node (lf 128667) (lf 15349175054344) (lf 128667) (lf 128667)) (node (lf 61190841) (lf 7329778860313636) (lf 61190841) (lf 61190841))) (node (node (lf 8175442375036040) (lf 15419380908078) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 67468989) (lf 15415736571944) (lf 67468989) (lf 67468989)) (node (lf 61196997) (lf 16247773255728) (lf 61196997) (lf 61196997)) (node (lf 201993) (lf 6204154091426854) (lf 201993) (lf 201993)))) (node (node (node (lf 54345359) (lf 209221) (lf 8319477576945706) (lf 54345359)) (node (lf 20897309677608) (lf 8455127409114136) (lf 20897309677608) (lf 20897309677608)) (node (lf 10892381711) (lf 23373834286) (lf 10892381711) (lf 10892381711)) (node (lf 34288819947) (lf 8316174478635016) (lf 34288819947) (lf 34288819947))) (node (node (lf 79507) (lf 211325) (lf 6909080904955960) (lf 79507)) (node (lf 5588619561984091174) (lf 15413596438552) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 111303) (lf 12806282834998) (lf 111303) (lf 111303)) (node (lf 34557239985) (lf 8596414117465108) (lf 34557239985) (lf 34557239985))) (node (node (lf 6415535501558918) (lf 13424769657896) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8809037429298330) (lf 16513913380894) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 115423) (lf 16247765915668) (lf 115423) (lf 115423)) (node (lf 17488499299514) (lf 6486041118662692) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 8200149547) (lf 28505319476) (lf 8200149547) (lf 8200149547)) (node (lf 102083) (lf 23373831212) (lf 102083) (lf 102083)) (node (lf 61197991) (lf 17620555333692) (lf 61197991) (lf 61197991)) (node (lf 218399) (lf 6626916315456550) (lf 218399) (lf 218399)))))) (node (node (node (node (node (lf 5639) (lf 199973) (lf 6697697377021990) (lf 5639)) (node (lf 8200149541) (lf 32255041588) (lf 8200149541) (lf 8200149541)) (node (lf 10353936901) (lf 23386414124) (lf 10353936901) (lf 10353936901)) (node (lf 60657319) (lf 17620555857982) (lf 60657319) (lf 60657319))) (node (node (lf 90767) (lf 211277) (lf 6486180168229936) (lf 90767)) (node (lf 20905766180904) (lf 6415121007530008) (lf 20905766180904) (lf 20905766180904)) (node (lf 6020685853485730830) (lf 17478134032430) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32409243311) (lf 8316449356544008) (lf 32409243311) (lf 32409243311))) (node (node (lf 79509) (lf 219517) (lf 8597930777802808) (lf 79509)) (node (lf 24878343831) (lf 11566090047518) (lf 24878343831) (lf 24878343831)) (node (lf 108183) (lf 8459666921144374) (lf 108183) (lf 108183)) (node (lf 9023792653377712) (lf 6907839122527252) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 86569) (lf 14594745608232) (lf 86569) (lf 86569)) (node (lf 16793233965) (lf 12529507522600) (lf 16793233965) (lf 16793233965)) (node (lf 25473617) (lf 14523474927652) (lf 25473617) (lf 25473617)) (node (lf 6849983639570143324) (lf 8174890991509540) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 18106885) (lf 220461) (lf 8316590822030374) (lf 18106885)) (node (lf 14911036943) (lf 17479217511478) (lf 14911036943) (lf 14911036943)) (node (lf 102985) (lf 14592978742316) (lf 102985) (lf 102985)) (node (lf 63296169) (lf 8595175556261896) (lf 63296169) (lf 63296169))) (node (node (lf 7400970914441363) (lf 210263) (lf 7331292299425840) (lf 7400970914441363)) (node (lf 5514450355327091730) (lf 14176633772056) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15187876425) (lf 8458016579948590) (lf 15187876425) (lf 15187876425)) (node (lf 15195757161) (lf 5992632319232014) (lf 15195757161) (lf 15195757161))) (node (node (lf 15281266963598) (lf 21917362200) (lf 8316593774820412) (lf 15281266963598)) (node (lf 7664855577) (lf 14177439078430) (lf 7664855577) (lf 7664855577)) (node (lf 56994505) (lf 14595394672712) (lf 56994505) (lf 56994505)) (node (lf 64349909) (lf 9019451219403796) (lf 64349909) (lf 64349909))) (node (node (lf 14103628297) (lf 26886311980) (lf 14103628297) (lf 14103628297)) (node (lf 17062194719) (lf 8456229068233768) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 15348109172774) (lf 120549) (lf 120549)) (node (lf 9024756340341950) (lf 8175440747327524) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 9291426234108932) (lf 210231) (lf 8597104265027626) (lf 9291426234108932)) (node (lf 25682075303) (lf 28496930892) (lf 25682075303) (lf 25682075303)) (node (lf 27030030985) (lf 16519547359276) (lf 27030030985) (lf 27030030985)) (node (lf 61707947) (lf 6626087655197704) (lf 61707947) (lf 61707947))) (node (node (lf 41759383) (lf 202083) (lf 8601228238968880) (lf 41759383)) (node (lf 8201201189) (lf 12802238998552) (lf 8201201189) (lf 8201201189)) (node (lf 108227) (lf 15417615608884) (lf 108227) (lf 108227)) (node (lf 17343763025) (lf 8316175283941390) (lf 17343763025) (lf 17343763025))) (node (node (lf 7125357093) (lf 13422887981086) (lf 8390123615475772) (lf 7125357093)) (node (lf 48583321) (lf 13765120649246) (lf 48583321) (lf 48583321)) (node (lf 113363) (lf 16522768597068) (lf 113363) (lf 113363)) (node (lf 67497705) (lf 8317825356701716) (lf 67497705) (lf 67497705))) (node (node (lf 31319216805) (lf 26218096686) (lf 31319216805) (lf 31319216805)) (node (lf 25684700831) (lf 7049678807921704) (lf 25684700831) (lf 25684700831)) (node (lf 28627557) (lf 16240641883690) (lf 28627557) (lf 28627557)) (node (lf 131809) (lf 8598065532402724) (lf 131809) (lf 131809)))) (node (node (node (lf 73231) (lf 199997) (lf 7331291494119466) (lf 73231)) (node (lf 6697148857535630) (lf 30115952736) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 61710027) (lf 28486707244) (lf 61710027) (lf 61710027)) (node (lf 122479) (lf 6697143594672136) (lf 122479) (lf 122479))) (node (node (lf 20574972553) (lf 213361) (lf 8175854943239218) (lf 20574972553)) (node (lf 5552520258781471780) (lf 13764316401688) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 45651) (lf 15421642156084) (lf 45651) (lf 45651)) (node (lf 34557255377) (lf 6485214337452052) (lf 34557255377) (lf 34557255377))) (node (node (lf 5299825684777029154) (lf 21918971934) (lf 8390126299830352) (lf 5299825684777029154)) (node (lf 33738290867) (lf 8949633572697118) (lf 33738290867) (lf 33738290867)) (node (lf 24422989) (lf 15972884860936) (lf 24422989) (lf 24422989)) (node (lf 17625264533688) (lf 6274522567693348) (lf 17625264533688) (lf 17625264533688))) (node (node (lf 5372024291182269986) (lf 17480965225518) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 67467961) (lf 8951009304419368) (lf 67467961) (lf 67467961)) (node (lf 64342725) (lf 15349992946744) (lf 64342725) (lf 64342725)) (node (lf 203023) (lf 9018903879504934) (lf 203023) (lf 203023))))) (node (node (node (node (lf 4650039322884967428) (lf 208165) (lf 8386547249868838) (lf 4650039322884967428)) (node (lf 10562741395806762) (lf 34134096948) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 28506688194) (lf 26862446636) (lf 28506688194) (lf 28506688194)) (node (lf 6489131342348980264) (lf 17623916806252) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 54878863) (lf 221517) (lf 8597242509288496) (lf 54878863)) (node (lf 90799) (lf 7259545943953432) (lf 90799) (lf 90799)) (node (lf 7825252091006094) (lf 7893829671742510) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288293583) (lf 7331424369671176) (lf 34288293583) (lf 34288293583))) (node (node (lf 113301) (lf 213375) (lf 8386961982651448) (lf 113301)) (node (lf 33200369319) (lf 6555859302240286) (lf 33200369319) (lf 33200369319)) (node (lf 126663) (lf 8953347645694006) (lf 126663) (lf 126663)) (node (lf 30729779) (lf 6274932737073172) (lf 30729779) (lf 30729779))) (node (node (lf 14103629349) (lf 22591371304) (lf 14103629349) (lf 14103629349)) (node (lf 11126790997698604) (lf 14178781255720) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 15491736383696) (lf 14524548673572) (lf 15491736383696) (lf 15491736383696)) (node (lf 6849877879488034876) (lf 9019315927932964) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 10231303) (lf 203057) (lf 8317827772620838) (lf 10231303)) (node (lf 8468059663) (lf 14182433463354) (lf 8468059663) (lf 8468059663)) (node (lf 14114132549) (lf 17479207775276) (lf 14114132549) (lf 14114132549)) (node (lf 120427) (lf 6274106492733448) (lf 120427) (lf 120427))) (node (node (lf 4974933052512019460) (lf 210267) (lf 8597929704060976) (lf 4974933052512019460)) (node (lf 25146779283) (lf 20433623064) (lf 25146779283) (lf 25146779283)) (node (lf 11829658509417544) (lf 7895478939196462) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 17343766121) (lf 8314800894396430) (lf 17343766121) (lf 17343766121))) (node (node (lf 75512856) (lf 13425302336536) (lf 7331843665856572) (lf 75512856)) (node (lf 21448141334568) (lf 21238929438) (lf 21448141334568) (lf 21448141334568)) (node (lf 59093657) (lf 8458432386473032) (lf 59093657) (lf 59093657)) (node (lf 33353271) (lf 8316176089247764) (lf 33353271) (lf 33353271))) (node (node (lf 14107824649) (lf 27691621420) (lf 14107824649) (lf 14107824649)) (node (lf 11197297449262110) (lf 12804386482216) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 120551) (lf 15348110221354) (lf 120551) (lf 120551)) (node (lf 131713) (lf 9019865683750948) (lf 131713) (lf 131713)))) (node (node (node (lf 9293627408781830) (lf 220471) (lf 6697285597029418) (lf 9293627408781830)) (node (lf 32128197295) (lf 51181644) (lf 32128197295) (lf 32128197295)) (node (lf 31329718981) (lf 28476217388) (lf 31329718981) (lf 31329718981)) (node (lf 16806894125) (lf 8314937528044552) (lf 16806894125) (lf 16806894125))) (node (node (lf 48049811) (lf 202089) (lf 6697698987634738) (lf 48049811)) (node (lf 15717393957) (lf 14588952209432) (lf 15717393957) (lf 15717393957)) (node (lf 15725791765) (lf 16517668303924) (lf 15725791765) (lf 15725791765)) (node (lf 6633810031209926736) (lf 8175712672446478) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 5263725831013024772) (lf 21918935070) (lf 9023992073611324) (lf 5263725831013024772)) (node (lf 8202774059) (lf 15414394382366) (lf 8202774059) (lf 8202774059)) (node (lf 114379) (lf 16521161138260) (lf 114379) (lf 114379)) (node (lf 67496633) (lf 9023436949084180) (lf 67496633) (lf 67496633))) (node (node (lf 24876765833) (lf 13425308103726) (lf 24876765833) (lf 24876765833)) (node (lf 34275686047) (lf 8949634914874408) (lf 34275686047) (lf 34275686047)) (node (lf 28625477) (lf 17620550615082) (lf 28625477) (lf 28625477)) (node (lf 205711) (lf 8599302482993188) (lf 205711) (lf 205711)))) (node (node (node (lf 9502945590383622) (lf 201023) (lf 9020141366966314) (lf 9502945590383622)) (node (lf 8386960926002318) (lf 34142485628) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 14651005509) (lf 17484844941356) (lf 14651005509) (lf 14651005509)) (node (lf 17074804303) (lf 8597099701624840) (lf 17074804303) (lf 17074804303))) (node (node (lf 14868143221908) (lf 200053) (lf 9020279879662642) (lf 14868143221908)) (node (lf 8470687283) (lf 14176633788440) (lf 8470687283) (lf 8470687283)) (node (lf 42567) (lf 30097326132) (lf 42567) (lf 42567)) (node (lf 32408720049) (lf 7329639273875476) (lf 32408720049) (lf 32408720049))) (node (node (lf 24607806119) (lf 26216519720) (lf 8601235755161704) (lf 24607806119)) (node (lf 33738815147) (lf 21238945822) (lf 33738815147) (lf 33738815147)) (node (lf 115421) (lf 15972886433806) (lf 115421) (lf 115421)) (node (lf 32831035) (lf 7330053738222628) (lf 32831035) (lf 32831035))) (node (node (lf 31590276779) (lf 26886311988) (lf 31590276779) (lf 31590276779)) (node (lf 17617736790192) (lf 16515255558184) (lf 17617736790192) (lf 17617736790192)) (node (lf 118375) (lf 17622164897848) (lf 118375) (lf 118375)) (node (lf 206101) (lf 6697147621204006) (lf 206101) (lf 206101))))) (node (node (node (node (lf 83603) (lf 204071) (lf 6909078489036838) (lf 83603)) (node (lf 8468586027) (lf 26220206134) (lf 8468586027) (lf 8468586027)) (node (lf 101959) (lf 30089963564) (lf 101959) (lf 101959)) (node (lf 63296231) (lf 6624438387743752) (lf 63296231) (lf 63296231))) (node (node (lf 27963497608) (lf 216399) (lf 7331017421516848) (lf 27963497608)) (node (lf 63267497) (lf 11565305712664) (lf 63267497) (lf 63267497)) (node (lf 107089) (lf 12805196510254) (lf 107089) (lf 107089)) (node (lf 34288279215) (lf 8177086256685064) (lf 34288279215) (lf 34288279215))) (node (node (lf 81439) (lf 221567) (lf 8177092699136056) (lf 81439)) (node (lf 6697699689188502) (lf 11566111019038) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111193) (lf 16517668313146) (lf 111193) (lf 111193)) (node (lf 65922739) (lf 8597101312237588) (lf 65922739) (lf 65922739))) (node (node (lf 7661178377) (lf 23396637740) (lf 7661178377) (lf 7661178377)) (node (lf 8471211567) (lf 22581106728) (lf 8471211567) (lf 8471211567)) (node (lf 52837) (lf 15972892200996) (lf 52837) (lf 52837)) (node (lf 6886012574028586078) (lf 7330603494040612) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 52236935) (lf 197939) (lf 9023989120821286) (lf 52236935)) (node (lf 14914706983) (lf 26221279290) (lf 14914706983) (lf 14914706983)) (node (lf 14112033289) (lf 14593515615276) (lf 14112033289) (lf 14112033289)) (node (lf 62773995) (lf 7329637663262728) (lf 62773995) (lf 62773995))) (node (node (lf 55913107) (lf 211297) (lf 9020279611227184) (lf 55913107)) (node (lf 16655125669538) (lf 6556270813797400) (lf 16655125669538) (lf 16655125669538)) (node (lf 59089615) (lf 8951422426589230) (lf 59089615) (lf 59089615)) (node (lf 17343766065) (lf 8385307078052878) (lf 17343766065) (lf 17343766065))) (node (node (lf 20003) (lf 14594741413912) (lf 8177093236006972) (lf 20003)) (node (lf 48590505) (lf 6556271619103774) (lf 48590505) (lf 48590505)) (node (lf 47691) (lf 16519550525512) (lf 47691) (lf 47691)) (node (lf 126647) (lf 6909076073117716) (lf 126647) (lf 126647))) (node (node (lf 31317118629) (lf 30115938348) (lf 31317118629) (lf 31317118629)) (node (lf 66944699) (lf 14591099693096) (lf 66944699) (lf 66944699)) (node (lf 124651) (lf 14525087119402) (lf 124651) (lf 124651)) (node (lf 17346912865) (lf 8175715625236516) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 52761223) (lf 207161) (lf 8597241703982122) (lf 52761223)) (node (lf 32123999911) (lf 16520374444110) (lf 32123999911) (lf 32123999911)) (node (lf 8177645701663940) (lf 34124372012) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6561611630829422636) (lf 6626362533106696) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 6414433838244998) (lf 200045) (lf 8597655094587442) (lf 6414433838244998)) (node (lf 15719494197) (lf 17475181242392) (lf 15719494197) (lf 15719494197)) (node (lf 29181184661) (lf 15420031537204) (lf 29181184661) (lf 29181184661)) (node (lf 6633810030940430384) (lf 8386956345506830) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 30645766818) (lf 13425303909406) (lf 9023442586228798) (lf 30645766818)) (node (lf 5660817894048293914) (lf 7893827524258846) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108187) (lf 15346490689544) (lf 108187) (lf 108187)) (node (lf 67490521) (lf 6485353923890212) (lf 67490521) (lf 67490521))) (node (node (lf 6486041818646664) (lf 14179608861742) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8949980942916766) (lf 8458015774642216) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 26511909) (lf 15972895346736) (lf 26511909) (lf 26511909)) (node (lf 222127) (lf 9023439096567844) (lf 222127) (lf 222127)))) (node (node (node (lf 45948551) (lf 200005) (lf 9020278805920810) (lf 45948551)) (node (lf 15179472429) (lf 10878092065816) (lf 15179472429) (lf 15179472429)) (node (lf 11688645606021706) (lf 12530312833070) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 6597710796861000750) (lf 6697693350490120) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 79387) (lf 215971) (lf 9023440975616050) (lf 79387)) (node (lf 15986880039) (lf 8458425944022040) (lf 15986880039) (lf 15986880039)) (node (lf 6165082517612825622) (lf 34124396596) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557252305) (lf 9018489146722324) (lf 34557252305) (lf 34557252305))) (node (node (lf 31052357287) (lf 22566168616) (lf 31052357287) (lf 31052357287)) (node (lf 8809175004832938) (lf 8459663699918878) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 48719) (lf 14522665423892) (lf 48719) (lf 48719)) (node (lf 66975419) (lf 8596691142857764) (lf 66975419) (lf 66975419))) (node (node (lf 31455794850) (lf 27691621428) (lf 31455794850) (lf 31455794850)) (node (lf 34409115824) (lf 12530312829996) (lf 34409115824) (lf 34409115824)) (node (lf 62771943) (lf 16247776401468) (lf 62771943) (lf 62771943)) (node (lf 213279) (lf 8597103728156710) (lf 213279) (lf 213279))))) (node (node (node (node (lf 9703941) (lf 199979) (lf 8386822127777830) (lf 9703941)) (node (lf 6589009423) (lf 16517144830006) (lf 6589009423) (lf 6589009423)) (node (lf 52792967) (lf 12806265531436) (lf 52792967) (lf 52792967)) (node (lf 32407669449) (lf 5991532002289672) (lf 32407669449) (lf 32407669449))) (node (node (lf 40708755) (lf 212309) (lf 8597654826151984) (lf 40708755)) (node (lf 7933291059) (lf 12527360038936) (lf 7933291059) (lf 7933291059)) (node (lf 13040393801) (lf 12805209093166) (lf 13040393801) (lf 13040393801)) (node (lf 8953355324464302) (lf 9021511193108488) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 5155429569463331854) (lf 21917358104) (lf 9023166903013432) (lf 5155429569463331854)) (node (lf 8668436978551958) (lf 12528165345310) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473609) (lf 15418159841338) (lf 25473609) (lf 25473609)) (node (lf 13097123365570612) (lf 6697282644239380) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 6587435529) (lf 24470383660) (lf 6587435529) (lf 6587435529)) (node (lf 17062196783) (lf 6556272961281064) (lf 17062196783) (lf 17062196783)) (node (lf 58983) (lf 16797525927972) (lf 58983) (lf 58983)) (node (lf 6885977045520137278) (lf 9019453366887460) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 43855495) (lf 212277) (lf 6697148158074922) (lf 43855495)) (node (lf 23802500775) (lf 15420057501768) (lf 23802500775) (lf 23802500775)) (node (lf 5912387943877872648) (lf 17479744648236) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65920747) (lf 9018487536109576) (lf 65920747) (lf 65920747))) (node (node (lf 8139287) (lf 218465) (lf 8388197859500080) (lf 8139287)) (node (lf 8202250803) (lf 8456226920750104) (lf 8202250803) (lf 8202250803)) (node (lf 63292113) (lf 16516060864558) (lf 63292113) (lf 63292113)) (node (lf 15195230769) (lf 6626775655276558) (lf 15195230769) (lf 15195230769))) (node (node (lf 85667) (lf 21917399064) (lf 8319479992864828) (lf 85667)) (node (lf 48590505) (lf 11978427882526) (lf 48590505) (lf 48590505)) (node (lf 63051) (lf 15421642156108) (lf 63051) (lf 63051)) (node (lf 66973367) (lf 9020138414176276) (lf 66973367) (lf 66973367))) (node (node (lf 24874667657) (lf 51181612) (lf 24874667657) (lf 24874667657)) (node (lf 50159263) (lf 17477328726056) (lf 50159263) (lf 50159263)) (node (lf 124579) (lf 14527771484202) (lf 124579) (lf 124579)) (node (lf 67501809) (lf 9020140561659940) (lf 67501809) (lf 67501809)))) (node (node (node (lf 52769417) (lf 217403) (lf 8386547786739754) (lf 52769417)) (node (lf 25681546895) (lf 16521179750484) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701663880) (lf 27681397804) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32274502884) (lf 8315212405953544) (lf 32274502884) (lf 32274502884))) (node (node (lf 14955029) (lf 203119) (lf 8316454993688626) (lf 14955029)) (node (lf 8201194005) (lf 7049676660438040) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530564) (lf 32241653812) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246385) (lf 9023573582732302) (lf 32409246385) (lf 32409246385))) (node (node (lf 85543) (lf 15414394373662) (lf 8601230923323460) (lf 85543)) (node (lf 25685227179) (lf 7260783699850270) (lf 25685227179) (lf 25685227179)) (node (lf 8811378329097370) (lf 14311926571016) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17625267687640) (lf 8174203796737060) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 8175442375035016) (lf 16518892544046) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 50164401) (lf 16515252394024) (lf 50164401) (lf 50164401)) (node (lf 61196965) (lf 14525357653042) (lf 61196965) (lf 61196965)) (node (lf 204041) (lf 6274522836128806) (lf 204041) (lf 204041)))) (node (node (node (lf 54353551) (lf 211273) (lf 8390121199556650) (lf 54353551)) (node (lf 10703752285149224) (lf 8947708622027800) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 14919441935) (lf 14179586566190) (lf 14919441935) (lf 14919441935)) (node (lf 32409245391) (lf 9019861925654536) (lf 32409245391) (lf 32409245391))) (node (node (lf 95899) (lf 212349) (lf 7331293373167672) (lf 95899)) (node (lf 5588619561984091158) (lf 8952244107526168) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126681) (lf 7895067696074806) (lf 126681) (lf 126681)) (node (lf 9023792654438608) (lf 6204151675507732) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 8104935923207842) (lf 12804414010408) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 96829) (lf 8953344424468510) (lf 96829) (lf 96829)) (node (lf 114383) (lf 17622155460628) (lf 114383) (lf 114383)) (node (lf 17346914925) (lf 6626778608066596) (lf 17346914925) (lf 17346914925))) (node (node (lf 14642600491) (lf 30089963555) (lf 14642600491) (lf 14642600491)) (node (lf 104131) (lf 14179586563116) (lf 104131) (lf 104131)) (node (lf 64872167) (lf 17617452580412) (lf 64872167) (lf 64872167)) (node (lf 220447) (lf 6697285060158502) (lf 220447) (lf 220447)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe59d2e2e483667258be60c391da1c6815e09e854214f82ba2f28bd674c9d261fca3da72ea36e31982ce2d1902647d91898f6e2f6476871a1a4827a0fb63d3476871a1a4866e8dd63ab71181420ae8b5215d637709ea3758e6c1428ec639747c9021476c26e725a3a60d99cf209d9ce609c9cba09e91da71181420ae8b522f4857674e86c616b9d058e4cea674b471b1c6a3a58e0c27a2f482b53eacfaa408471b1c69ce609e82ba2f49d3a16585a2741a37b0869c453e6cf9a40a50eb09e858a8e4500347090011c6c15e734827a43a9c46050a2f60ae8b522ef8bca2f4a2ee15d9d2e74c9d3a35f90ce1c684260fa9abd433c3fe1058f978e69cb91c6c30e13f90564168f923e5903a433a34272e86c67418f0a1c6634331983cd72dcd4a3648d363d09d3d6b1cc7231d8abd6afdcba734a36e10b8622747582b0888abd3a0d02247c90550bdcb8600d82f62e180363a091df06a863d43ad0ea72e91db09e85ea2d38bd274e85c674186c60fb51a31b1866143ac15e734827a43a83fe8f350eb2069d3a16e9cf20e59d2e0f0815e0d9a36e0c39cd217a8bca74c8c6635f83ce3f7d03a3e490561404fab3e4919630642ab31b9d31057c27a8ea9cf20aa9c468e5815d0d8d1f640f415f05783628e94e4b04d854d214c4522149cb933dcde632e486707f86f1214c42611ba381057c15e74e881b2f485eb09e82b90abc65e41b91f2428415f725827a05785ea74b838e0ab45eb8f49ce6176a3aa73c85e6747881a741826e2f9833217a8f0a3c09d3274f8bca3798cba3178c6e31e9d3672e845a0439c360329cb24098f9640f83da1c283d117ae3aa73c83322f98b920aa9c463f78c2221390ea39291da3e4902217a481b09ea37917ae3aa73c8b920aa9c460cc8be63f78c2221390ea39291e23e790f230685ee17a85e638d9ac66af9ac23869d261fc804a219885220689ee4548faa44a92228f68cf660a8ca274c4e1b1fd8bd62084cf746d91863528be62e4826e6b18bca32f8c5e31b8c7a2d19d3672e9cb63868d5e72c8f3233d88ca24150eb266899e74987f62f588253f7cb920aa9c4609e919a3e591de392899e43a466331e83ed057dc960aa9c468ea815e0c3838e74b8b922f98fde266899e74987f62f588262138c224688f9e42a86613f7dc9609e8fde43ae3427494fdf057838e74b8be62e4830e09b82aa711804a3f78d4a30691964668f923e590223f588c200481613f7c2aa711804a20087f2057838e74b8be68ea8b920c3826e3f78f9240882ce19890a642a8f963e790ee47791a22058e4a43a8c19198c66273c50eb38d82aa6b090ea74c8c9e8f6982943acbca32e8c6e31e9cb53f7c7f22e490ea46591da2068c1a3f78e49057c2aa711a3aa73c82b274987f22e9804a267a3de74b8be60cca3e2392815e4088f9243a91962068c1a3528fdf3268cc274c415f73c833209b88c20049c4673c865e8bf90ae0578fa73e98fdd8f8c3324778f96429865d8f7c27a0abcbbe0ab63db2b889c98f5d1f240e63d309b82aa711a3aa73c813638785e2155906e3e491da8f482b27498ba62678e418f4e3aa73c85e209b8e1e0aa9c4604d855641b8f92428830e198e2fe19842ab09e82aa8f3dd328f2cbca0ae63c70b385528f0d02647d90710aae3aa73c827a0ae8bd274e82aa72ea3c216ba3bd8f0dd3a0869d063c2840a60d63bf0869d050aac27a8bd82aa14483e98eeca4e8edcae227163b338985758ebc4820f863ab0e2a3a709e82a90acc27a2f582b18e8cba201182a58e7cc8e0fb639b1b19d058e5c5ba8e4dd3a2f482b98e3dc4671b9c9216c87ca73c638b31e8cc58e1c4428e0dd368dfcc860fa637b1aea37715b8b520ae5ccf2f88c19332cada2928b1d330ccc22d38cc972cc27201784560b44feb4868fe9724dc6e74185be7115c830a181fa07f857570cc05a2f982d170adc2a7209ca610e9cb170adc2a724842e7215c2b114842a7335c2770a9c2672c843270c5c27111842e7095c2b7339c2a1179ca58dcd5365fa8156600636f7259cd210a9cb974ac0ea8d85cb772d845a74d885e74a5cb772e885e72d636b0ca831271c63672be8a5a3e18b21713e366713859a71e6367168859e70e636307d82458cacafe8ca635f7c488de7c2635b227888a28a635732283e98d4e3523658d8a88e635384c8d7a84d634f3bd8ef22e148c32f982d522dc8c227e88b58d2c7f626e8bce20a634709ea3432f582b98cfcc8231f8abd8cec1fa00d633729981e58ccd17230ad20244f4c2730a8b2e309632f4809171239c8ca239632b20d89258c9ceee3d463233bb8e2e15d4d4332183f134fcd422d78d3d8c7c6828c6ca6a07946ef3fe918248a41eb0f883ea07f8c8a3238abd075c1ea28081d51bac6ee2ae86e98c5c4c60c2631308182498c3c18205581c98c2c7f2255895220463073588d5689f630307d82498bfdc4606f9cf18bedd3674c8d5a73462f72dd8b4e0ae62f309c84621a683cd8bbc14215c62eb09a829d) (ReplayFast.packedGroup 6 0x402a35a74191a2916a45f90a829d916c15e71b8baa9169d39468c2860579c6e0fd841272e91a274c645b0579c6e914cb9a8e4644b0579c6e90ac0468de635b0a1815e71b826a1bf840e90c9d3a389a42a8d69d322e8829a0a79c92013a2ee0509d2626ea31e05d635b0a18e2690a815e71b826a6b09aca2f0a4460a5829e7248bae2e6a2ee7499d2e18487f626ea35a20964472f0815e71b804e0119d2671187f626e882990cc26a2ea85c20a649177259cd224590da40e90220a1815e71b826a176a43218182ca2f78b2e2ce8bea7478002003805e74d9c36911829e0f4900e72e91f632184ba41683f21a484fe1d68d4a3c98d35911c2860579c6e10383f67419cba1b184ba0f849177259cd20a1815e71b891615a85722d48b6e3899d3a912815e71b8baa1a4903a09aa44e72e86c674185c20a6900e40491f647a905a43484fe9118d4a32e9d31913d03a40883ce0f28b3a00382d1911c6920579c6e09aa3421c7dcba1b1871e741491740e9c96734828605281460509c46245a44615b8b6e3899d3a91383ee0579c6e09a85ca40e902272ea41a0f383d22fa800e0329d360b2a45270d64573ac9d3d914daca5fa84ca74787320929639913c15e71b83f60fb9cb9911c15e71ba446912c40e0fd8f95911c6920579c6e711804609a83ce72e86c67419c929108295245c15e71b8142711804640e90227259cd209a8b322ce82ce0b4800e0179c36245869290d9cba1b19d06724840e0a8a44340491ea90fd0d21c4643709a83f60f24917317815e71b814271181460529cd20a19aca15b8b6238b8e2a3899d3a172a43674c89160ed97365d783ee72e8c6a74d84ca7478732092961590dcc5e319a43690ec3f272e49170579c6e1728c5e6b09aca90e83f272e8c6a74d8db234e8916903643b0579c6e09a8c5e6b283ee72e8c6a0fd9d360f284ca747869a1cc873674187ce3d3824a5aa64373198c6272e84ba74d64330579c6e09a85da1829c960c482cd90bc02215a642b183814615c64270c5a385908ca4e28a641338aa40f3ae8a298f3dcd20cea3873a99cf172dcea674e4ed302083053b0c60a09f8e263a2857200881460c18dd73038a29150c27e0579c6e7419c9216385c27399d3a18282af389a2ed057e38672e827a8f3815d0aacec227f8ed1057e3a6903836673c815e73482aa747a38672e842e3759d060ab85425fa82de60585de73987268dd42ab3759d0672d82aa903a3a60db82ae150815e60c87ba384a3cb2f285e972de40e8e9836e74b82ae150815e734827a5fa84c274d8d668f240170f480162d1519f41790cb47a919d3e4cc6e32e42ab903a38672e815e734843674d8c06109a3a60db9d2e35f82aa72d420b0828035375c15e734a40e1bfa38672e82ae150827a3759ce61a7981a1ba87621d9a4225fa4dd70579cd28e9a40e0db9d2e8e19cba09c82ae0c385429049d1e10b869a0f3903a2068f9274e905643291962e484fe1c58d6635f9d3674c8bca31b8dd5904e40e8e19cba0ab85420579cd209ea412188a42310d843274d9c3630180768c5640f8e9a40e0e59d2e0579cd20c382ae8e19cba725a36e2f9a4229068f9241584fe3599d3635f9d3231b8bca3528cb9908e38672e827a8f3cc668f3641f2ef85e9906c272408903a0b4a41700383d1904d7ea1dc87668dd640f05782bb8e9827a0ae83b9902dd361329c358fecc6a74d63c712a80760fa8b5e0c2638709ea3860aecbbe0ae63878e1a3fa0aba3a6150815e7349d2e0ee84ae74d8d6660c8f8a38363870aba3a6150815e09ea386725836e0fa8c7a321a2fa8f1640709b85e215463f7109a3f20179d1e8fd82d1900ce2674e63fb8e9839674b815e734a3fa74d8d660ab854209ea3cb60ca3ca38163fb8e9839674b83667258be609b82ae0c3815e7348c868fe9c36017843e0b490223e4905613f8d4a35f9d328ffcbca32e63fb321827a12e83e98e1c2ae150815e734827a8e197e98f1ce0660c5ccf74e871f3c2871d433c26e10982ce0b485f20179d1e12c9c350abe3a60c385420579cd209e85ea2d38bbe2f28bd274b9d3274e83fe1059cba74183ea0fb84261a490ce1af9ce6747827638782ae73c83667258be617ca3c50abc15e73485ea2f29d321059d060ff9cba2d3827a0fb86be74790ce73986920fa8bd274ea3a60c3854273385de0ab63f72fa84b674d63f3109826e17982ce0b28bea0179d3612e9c358fbcbe23598c19733c276387a3ee1544dd73c08cba74f8d4a36d8dd674d9cce74b63ef17785e274784a672563eb3a085098f9c216479dac63314fe7266899e8f49d253ebd1f241b4fa73eb8fe5391ce460588fa647963e31309d1d8f6cbfa0c1807e0208eae3a38a298f4c7f620a63ab3d08d3546bcbee31650f347091e132bccae13f90ea46b4f9f43c8f9e4788e41476c0760c050eb47d90591c6c2fe2d783f10adc27a0ad45438e991da1c6869209e854273c90ea739881a74e85ba8ea45432069d3a150a3d27394543)) (q (ReplayFast.packedGroup 6 0xb48b2e2ce829a9209c91916c26a408902647c91f6402903e0a68b3272464330a6a4320a58ba274ea44674c42af0ab9d39435d1c2435641b050a4130a185698f8c0161979cf18bcc65e40391f64295c9303284560f44ec30059cf20579c6e16987111d6c45a2faa4191d5cc5e0579c6e09a83d60f4869a1099d1e188a4711c8ce6e2988c563b246cb3a69d2d058c15e71b847e1209c9674783168fc40173b09aca05886061c8860e005a3121f59d3e19c86ca741860a7259d1e17686920a188527249cba8bc8f9640f91f643787561d6823a3ca9c361289d358bcd53658d825a6018ade2c95c930a181621829c961819d1e2148ec26b2872218380168c487d674f86121b98f4e8bc823a70d848690098123219c918bcd636598848a724cf2a74d4ec300586ca3b09d053e5c15e71b840209aa2f20f29d3603284a270d471f2ce82d91b3c23a1d546cb058860a725860674787221588692005815e71b826a91686c61b386ca72e84521c78f9674ca34241091ea404821a0579c6e09a9c46011a3a2172829e74e831e8e44f97086815e71b9ac26b29c46918804674e85ca904471f0588606747860a72587221b19cba11480161b286ce158860e0579c6e6b09aca1019d320869c469189d3a1729d1e6b2810e330a31270d852691f41631c8815e71b9c9274c816210684063e541637249d32058a47674e815e71b871e0119c460869d068f88f0a60d471f058a47674e815e71b871e8f8a4791c7dc9274c815e71b816291d9d3a2ea87221a4826a0a9901247a90d21c7900a47c903a7249d320579c6e1c88692005826a923cc660f5a48b032a4870439c35920e3d640264770a18e2615c646b0a18e2e15c50f745a90f5900c4860fa63e30a1815e71b85c29008571150ccb62d28bc234d9d3a3d085418f6cbb232d5ccf8e59009724c1623f6c28615c8f072d48b6e33141631c880160a1815e71b9ac26b280220528146050856671181623c19d061b186ba1b39cba74784068f69d329189d3a0438cc28c49c36149823a17296653c1c0163b0c2860579c6e100841a72e882b74c8c7a0fa8526330416305781427118722159813200c8ec27248f0674c816274e8bc20579c6e011826a8f841630579c6e011826a2ea82a640591c23f6882a0584f07050815e3b09c927419c461c8869271b826a8e8901247a90d273381420578ec27249c6e09a9c468e8901247a90d274187221a48e9e74f8f061c54ec30579c6e0509c460118722159814a0088692005828609a9ac26b2a45a1b186ba1b39cba747a3da90485ca74ea46274ca34241091ea404829e0c38ea63aa9d2e3b0831e72564632f08e562b88abe31d8cc5904c15e71b826a0a9900a47c903a0f383ca31a80ca74d9c3612897e920ac99a2679d262f188298f6c4261149c960dc82f9391c3720c147238f680161f287d674f867674182860579c6e15b856a3858e2604c814274e9c467248baa3c080461c88e458f8ce5626681623f691c2405a45a0a963db00582860579c6e4619cba100a3d9461d1868f6c7ca74151870579c6e10691858d6c4021069cba461c66274c491701782d91c8c99e749815e71b826a2ea80460a9901247a90d22458bc674c8f0a1c849172679d26266803220a481720f8035150cf0274f444b1fc899e2054017734815e71b80160c49c960c3860a0a1834274b8bfa0c1807e02080226b09aca9048571005dcd20a1815e71b826a245860a91a869211284261509cba0fda35a8f6a3e20c19d060e0a45a74ba4623858e2674ea47640291f240e918690d80160329d361319c3591dc15e71b826a91d8299918c15e71b83f6109828609aa2ee9219c4674d8046131829e70d900a03291f240e83c98f6c15e71b8b623018bfa74d9d2e2e6a4858d6c69201da48270d8e268d69d39150dcd2245a46a112842618282860579c6e6b09aca12b86c674d9d06103a4623598d6e74b9d3e0e0a3d9112c69218282860579c6e150a4820be830a0e08c0674b9d362e68d669219cba1b186d67419d1e103844a91864870a1815e71b826a0fd843631a83ce41091ea404829e011a2ee7116483182828600885711b8c0ca90d45431a4860a0a19aca2d88e260c29d3a01f807670da35a72e86c61b586e21509d1e095844691fc23a599635b0579c6e2ea826a10c83f603283ca41091ea404a35a0a6a47b741a477172a37990be42e0c264730a18b5e2db830a008857991adcd2245860a0fc82860579c6e09aa46a72e83f615b856a389814274e9c4601185ca0a5a46f40391f641684f9005cc6a2f880158f8c15e71b83f618282868d6900a47c903a8f880ca70da31612f9d36747a2f331aa2f191ac916182a4670a1856e2db83ed918e35a90ed00e43a84fd8f8c15e71b840e09a83d290d8c6a1a6a3e274d43f310982860fc830a008807615e9c362db843290e43f31098b5e30183f274d843672e491773482867258916109a36e110843a74d9d1e32186d60fc4917734815e71b826a24591f2) (ReplayFast.packedGroup 6 0x40891f2402816210384127419d321af8661058c016739815e71b845e163858274187b273c40170579c6e09a801673c8162734833a0f5a4823e5875640291f240883f2725856a3b09d1e3f99cba12ca3f670d4fe73b09d1e15a83f272583d69208f961d5900a47c801673c815e71b8162734833a1d69c929024ec315a84260fc9c960f5a4823e5875640291f240e90220059cf20579c6e0589cd20ce826a179a3f20b382ca72e8b3a905456b0059cf20579c6e0589cd20ce83f20eb856a8db83d692097350fcc01673c815e71b8162734833a0f58ec217683f23e5a48291b87553e5c162734815e71b840e4689d053b0c01673c816273483d6920815e71b833a0a1826a3e584263b09cba12b866274ca2fa2e8841213f85420a64ec30059cf20589cd20f5a4820579c6e0ce8ec13e5c01673c816273483d6920815e71b833a15a9cba3b0c3f68bc875515ac3d615a454343a900d0f5c01673c815e71b816273486920f59cba1b19d06169840e910854120acbfa92843d70059cf20589cd20f59d1e0579c6e0ce83f610b882a741a46e150482b0f59d1e0589cd210b815e71b83f60059cf21a4833a09a882a1d5900a40391f247d903a416a34213f9d323528cc120ac162734815e71b83f60059cf20ce826a16c85b67119d3a912882a0a7900a47c903a8d083ce74c8c5e390cbc2331482b057885271b47570059cf20579c6e0589cd20ce845d150c01673c815e71b8162734833a169a4310f5c6920059cf20579c6e0589cd20ce826a1b586ba72e9d060fd85a690c900a47c903a0f59d3610d8c6a0f343d70059cf20579c6e0589cd20ce9d061699cba0fda43240291f209a83d610984c29139c950f5c01673c815e71b9d0616981627349cba0fd833a90c901247a90d21c5900e47d919a40291f240e83d63178b322ce8c6674c85420059cf20579c6e0589cd20ce8d4a36c8c1a74b43d70589cd20579c6e72e83f60a1826a0f583ce032a36e6afa4a50f2cd5e306416305882860f287568d688291d5c1620a183ca8eb9cba1d5882b1ed9d051d5ce420f2a48290c900a47c903a0588756126c49e8fe84991d5c10e20a9d3239083ca920a43240291f240e81620a1815e71b826a70d80ca7249c9618887569189d363018dbe0c2802215e8b5232f482b39083ca920a43240291f240e8162319882a126c15e71b826a109849a0f480ca70d482b9218c6639083ca920a43240291f240e81620a1815e71b826a0329c920f49c96119862274d8c0690b43cb39081620059cf20579c6e09a86921b586ba72e9d06169840290c900a47c903a0f2a48e74c43cb05886d672e815e71b86ba74184021a4801673c85a6390a43240291f240e826a20aa48a0f24e43058801673c815e71b83160d29c9691f9d2d20ac1621b59cba0439c361199d3636f8cc10abcc7a0fa416305882ae0a1815e71b8e4272e86c6741841a20a4e4305882ae0579c6e1008e410abc1620059cf20579c6e0ab85a6390c7267414713109847e3e59cb90abc1620ab8692747801673c82860579c6e6b2872607f9d061c490d247a901211783160d29c9674b86269169c36095823a58e42af0588e420c386920ab845e404872647aa43e74142af0059cf20a1815e0ab9c6d390ce420059cf20a1815e71b82ae5c24e430059cf20a1815e71b9ac26b283160d29c9674b8bfa0bf83061488022020807e15c8b5238a8c5a385ca6228a48532eb86cf8d29d25117c15e71b826a90c82969129d050abc5b216d82ae711416374781621179d06920830e0a1a35a90c901247a90d21b39cba1a68ec11b3c51215ac2860f8445f747801673ca482058845e74b830e0579c6e2e686ce40391f6429865e176901647091e2920828615b856a2d48e16389814274e9c463f98e411b3c15e71b826a90a82a1117c30e920801673c82860579c6e0de9c961798852428a3e1058e49e747801673c82860579c6e09a81620c5834a9249c9674b9cba9169c3611780ca4bb9d068d6869a55083ca194903e47d90de1b352ef0059cf20579c6e0d29d2e925918b74c8ddf3778cc1058e49e9209d1e00582860589cba4629d06542821a8bf518b8d6869a5c441630059cf20a1918a05883e1462c2868e7a49e92080160579c6e40991f6462950a8bf81428e6857674e8b6e3858e2e38a8baa0f992ee0579c6e09a9aca11f84861229c9674d89222fa976a3d68b46337977d924c01673c82860579c6e0c5a49272564a73019c36928c0760c2635b057a35a71b649f0058286075814215aa49b065a31d428c26a42890aa47c91c240890160b382ca2cb80020a864970579c6e920801673c828609a8316725a45a70da4969249cba31980ca11783d241091ea404a3a38e8a379925c15e71b840672ea49311f83e1920c01673c815e71b85b216d9c468e69d3991fc2861888bfa0de848e0bf639b0a1a3991d6cc6a1d6647b74d9c36918cc6a11980ca0f4645b1248bfa0de91d990cc15e71b826a90c5c93017845609aa45a))) (q (q (ReplayFast.packedGroup 6 0x39cd20579c6e404845e121c3423ac9d2d0fcc00e73484260059ce60579c6e160833a13e854211740070fb800e734800a74784260059ce60579c6e001859e74e83f241591f240e90da1b89cba12b9d363ca823a1d740070fb800e734800a74784260059ce60579c6e09a848674d84ae72e80ca90d904240f91ea47d901241d905a0fc9d3a2ea8e1e0a98006156448709a8d6e3ca8506417905647a91f2404907646d84860a980061568b422cf8ced121cb2e2cc8ced0fcc00e73484260579c6e13e83428e443ef0029d1e0059ce61a89cba0fb84ae0a0869674186920039cd2109815e71b866274ca2fa10483f240391f641684fe734815e71b82821989d32104a2fa0ce848673c98321f38e090fcc00e734815e71b800a747801673986a272e82821a4866274c84121a59d0609a83f28e88487734815e71b834274b833a73c8016739859e72d43f30039cd20579c6e0029d1e0059ce61a89cba0a086921989d321048ba21a59d0609aa45d0fbc00a747801673986a272e82821a4800e73484260579c6e09a9c9617c83120fb9c3612e9d362fa82ce40891f2402866274c8ba210483f10fbc00e0059ce60029d1e1a89cba1a480ce0f6c4de058cc86006c2820fb400f0029d1e1098016739815e71b826a0589d3a1678baa387800e1a486a272e8282121847e1229c367259d3601785f22fa82da408902647c91f6402907215580060a982a20c5918673c400f0059ce60589d3a387815e71b8baa167800a747842609a9ac26b2849e72e800e725827e12584921239d3670d80ca0f6904247a9076463855215685da177801a73c8b462f78be23919d2e020807e3a5a40d003c49e72e8016739816274e8e1e0579c6e167800a747842609a85f2154907a470902e41184ca70d84a274d8c6a2fa800d132c0ca017871e0f6449f0059ce60589d3a387815e71b859e0029d1e109826a121847e1229c367259d3617c805e2fa85528f082d9058c15e71b849e0588b9a74b8ba246242932cd8b2e09a902a41d82ce0a48551127cc5e2ce849e74d84ca74c86cb2f0856b36f8cb9127cc5e3189d322f0852232e448f11f84968fe9cb9058c00a7478016739848e05885f21779c9673c849674d8be28e441630029d1e1098016739815e71b826a0589d3612284961289cba7259c361a88be601780ca74b83da41091ea40aa4260b241632cf800a74784260059ce60579c6e09a8bea2f89c9674b847e1249cba70d86a203283da41091ea41d8162154448f1239d32132849e74d44cb0029d1e1098016739815e71b826a12284961289cba7259c3615a85f201790423e682d9127c48e74c800a74784260059ce60579c6e09a849e47d900e40f907215a9cba121847e70d9c9601785f20b6902a47a91be1329d3e1b286961f49d051b2c016739800a747847e72585f20579c6e09a86ca1069d061b38e4a8de46cf057821a8e346cb11f9c961c48016739815e71b85820c5845d15ac26a1a884068d0449f1239d320029d1e10991ba1279d3e132cf2a3548ced127c6ca466848e74c8d4e0579c6e3a78c1a0d29cf1123c00a74784260059ce60579c6e09aa4462f08dde74b848e741849e72e86a215a9c96125849274d9c3603283da410903e47a91f640491ba1b39d3e132834a1c4ce9e73c46cf3ca8d5e33b44cb0059ce60579c6e09a84c915ac00a74780167398dde74ba4461239d06109815e71b826a17c831e0b3902247c900a132c4ca0a8449f0029d1e1098016739815e71b826a121847e1228c7a70d9c9674d8cba01785f20c78d4a37988c274f849b40a8f2a47a91be33b448f0029d1e0059ce60579c6e09a858e123840272e848611f9c36725805e17c831e2309cce0a8448f0059ce60579c6e163800a7478696109826a0a9900a47c902240e83ce1c49cba725848617c891670d4163160a385003c2da00383d9002c15e71b81621269cba00283f61019cd274c848e725831e3779d2d126c1620579c6e12084a67348312725400b058815e71b826a00291ea410849a734831272584c212fa479002c1620059ce60579c6e404918e15a86ce123849e7259d360c5831e31a8bea73c9d2e72d826a1678e1e00282a51b3c56a41d9012058815e71b9cd20ce834273c9d2e0059ce60579c6e09a8ea674e859e38782a600180461569c461a7a3bd15ad0760588016739815e71b826a2cd8baa2e6829274e9d2e15a9c4604d855a1a79d061eda3cd15ac15e71b8baa2149d39058c016739815e71b826a0589c9612384a613084be7349cba74d9c360fda46241091ea404845e167858274e9cf291483f30059ce60579c6e117859e74e859a711826a0a7804e1b343d709a901240a829e00082c9058c1620f59d05058c16272e8016739815e71b858e10083f10f5c016739815e71b83d60fc84cb166a3790fcc16272e815e71b845e724900a70d91f2132875a74d43d70589cba0579c6e0fd87b6734400b0028b45058c016739815e71b828212084b67349d362fa90ce) (ReplayFast.packedGroup 6 0x3dd8fe1128c4a2404960d128d0ea1ca80725cc8e662c087123de88c23d38f561f887e65c48aba19d824e5c384a21cb970543ad01258380725cc8e662c087124b68f7a23087865c48f4e1f88e2219d972e5c3970a15b870614fa1b5404c0725cc8e661c48e363de88c25c4972e096950229a868a3b387e21fb8bb65c2877a14d87065c3972a14f90123db8e2687250df33e8d062e150d329a81dd01cc0725cb50cf3358f3541ec64e17f507307980623fe407338d80725c490725c88cca5c98f663b88ad241e8f161c19709428cb061dd81a6092507b38d80725c490725c88cca5c98f6628c8ad22618ee22bc871247f920e480918245c921e4518b1a26a89a2054907a5838c5e096970e540909f19d871f29a871d41ec92e2c181f608a8a925c6880624d97165c780fa20d891d41ccae229487124b692de332972641c950240a81721a2907707e907607750732b892da4b7825a5838b0607d822a05b80363f9c1a274a4ed3439909d236ca623128ecd01cced25c88cca5c98a3201c960e2618e364b692de3f9825a5408a6a1a2907a05489aa41c88da44f507b077818a41dc19200d507301c960e332972609695021a28a6a3b487124b6972e3b68f66317970e1d88e6e06587da18d81e618f851e389806a0c08b4a3954ccb2be8a5a332506f45b90474869215410cc4a384503f0818b068c486f206681a615c40730818b064b692de1da824e8c4807240ec19a00d4ed32b881fe39387124b68ed25838b061da824e8c4819a06985721bc86ea3bda40240bc7e63a787d93b4c7123b4902b05c82293b4cae63b49725317caf2397874e3cc4b330f78b852b9cafa2cc49e33128e0d1c4c7125c8972e5c28e523938a521bf8e362788b062868afa2c08a162b98afe58397265cc971e2b28f663b68f1647f91fa480921a48790b21c9971207c874240486ae3cd970e14e8cea19d86361dc97052ccca522b68c5d278cb325838af61c497222b8972e5c28e523938a521bf8e364b692de1c98cca5c497263b781f22b290125c3902a5cc8f661d08f1647f91fa480921a3fb9172487915e3cd8f3233389ea27589e208f8b1a2a180ce23f892e23189225c7502b19d8e6e3938a523de877a3b38f4e3d58bee2ae86e1404caca07c8ede4b692de14f87321ab90b248691fa3c5825a3d78f663db95025cc972a1a28e661d58ecd2ccc7125c88ae25cb970a3938a5238d92da07d9012289818e06681a654085725c3864e1c98cca5c4972614f8b3240a97323d9873687787ce867502b5c2853e5cb8e4e4b692de3de8f561b88d0634a972a5c18f6e408c72e87750131c497222948e368c08b3233297252ccc72a5cb86fe2ba8aca1c987761e197125c397323b78f663978b323c54ffb05980353f9cad25cb4fe32b78b213e5c83622f4dd748091fd1c4c7125cb87265c4970a1bf8e363e58a6a29695025c9825a58381f637547135cb87265c48ede2b4970a26186fe38d8b062be8b0258397265cc871228c8f665408f1605592062cd89a93e5d72e1c997125c286fe38d8cca5c98ec258387123b4c25a5404ec3332972628c8ede2b4898607d8dd6540868a063a3020778786054973226a8f66392d1423c591ee4814dd728c8ede2b4898605589aa4519182421920e3c58f665cc878609281a65c3864e174c53e1744ccb2b78c5f3e38b21303c8822d0d13e48091012ceca6a1a288512cdd1ee450478f1e381a68c44b333cc891747f88db480921d230ceee3998b023de876e3d3485306381dd1d6e32e47f47573998b0230b8b863ba8cfa3d247131a286fe29a8e361c997121d5973239987111d5cede28c89862b28af61d08f663c591fe4839202460921e4518f3226a8e5e054970e1c7c19607747131c997123b781f25c28a3226689861bf8aca2bd8e362c08f7a3b38bb63958ee63d3872a1de970e14f86ae42c90c2486918244e91fa45989a23c78a8623697191b8c98a394a33e2e146cf4608ff9156c19639f8635141ceda3c544cb063a311127cafa33244932948ec50a7c04e0a7448f12ba37d121c09640891f23ec445f3218d350fcceee39f8f4d0fbcb9230643d791d8e2600c8b850f3c27e3038ed1052ce6a37541372db8b760528575003cb762d7806a0c040070059ce60579c6e09a800e73483ee00183f6104840e72e9d327418c7a0869c46011859a04d83ce0f582a240291f241b855a3878e4274e43d70039cd20579c6e001841274c83f672e8c7a2e28cc50f3c00e734815e71b80061049d320d09d2e0fd9cba0a4cc7a2ec8cc5002d1823f840070fb800e734800a74784260059ce60579c6e09a83f273c800670d829272584c612a9d3672e8c6a0f3903e47d905a13e85060d08d6e9159d2d0a4c5f20c484fa41791ea0a483d5001c00e734800a74784260059ce60579c6e09a800672585f20c4805e13e8e820b240070fc9cf20059ce60579c6e0019d3e12191ea117859e3a79d39121c3f273c800674f800e73484260579c6e417848613e445f)) (q (ReplayFast.packedGroup 6 0xa0848d3f9cb063f963632c1a3618ecc2868ec63570a0a3558c9cb028c963230a1a321350c28235048271fd882538cc99238c414f265814d0c1c27e0c1430b09f83090f8c2820f84b272be8b252c7cafa2c7430309f83010bfc27e0bf42fb09f82f9272c98a27249c326289c1234c7fe234481f1fd881d208c7f6208491f2bf891d2cacafa2ca484b1fe88490f9c2820f943eb0a083e9248cafe248491b2bf8919249cafe249492b2bf89293d6cb023d64f4b2c08f493d4cb023d45c6f0579c6d739c01673945770a1857515ec28615e45730a1857115bc28615b62ef0a1a2ed094cb0609442472c18245092cb060924f4f2c08f4d3d5cb023d5518739c9185198c28219863bf09fa4598e7c2828e763bb00d8ffa06281d9433cade43363b73d78fe1095cb0609563032c1a3018e8cb063f9810a00d819a8d863932548c9a8b5638f00881758e1cc4a3af637b03d82061e5824f2c1824d8dbcae208aa35b05b80358d0ca2607763372bf883628a632f07781d628980863b28c12220631f16e85ca7d0631307781e605a97298bfc89228a62fb483911b46091198bcd14648362b72d08879892c2c27f5510747b910581bc18e02f81d974fc93262852174868af24858f3174ecee22bc87363978f3174dce6e1a08ecd433cafa43349a726189a52c8cafa2c85d3320c887d3e8ce663b1401f007916a3e843f32c083f146fc83646f5147460914574bcafa2978b21448d21a44857fb33597f90abc2820ab5cbb1d29cb970ac08a70a5d2b3af91861d551d347591d1749ca02747ca263b15d0739a8c2e3af5cf37ffa0561679eb5734ca2a3af8c4a21244cb2c184c9733cb068c45cbb0b08601414c9668ca4633475905118bc62e289863172dc7063c55acb05c819629581dd5ccca962a686f11e3cb061e3479303b812d0fcc7920fc572f02fa3355cac0a600d572714d87ed5c8cb0607d82463f9811a3fe81d95c7c1f25c5571b262a3b95c5c5fe5c4c6ae42490b748090b55c3c98620189a15c2ceda317508f486908d41ccade07d8b060638a5e8c0a3622c887ba1f0907208a502b2b890295c1cd22540560f20c914f486914e27b550339c8e7a2e152ef2c091ba1e18a263d352db262a3b5463d22644bd1d644b50cf25f8b25425e09e1f2842a8454ec32c1879e8c4407301c8cca5c94b338d38b311c7caf21d490cd1c4c7621c987d901cc0725cb8aca3e2972a3d790963b097322bc918e5c391a2583825a54081968c7871e02f81725c5970a5c891fe38e91762cd8711468c1f6428518f01c972e2b28ec25cc8eda3e2972a3d78af2463960e5c191a24858a62486971645b91fd463c0725cb8aca3b097323b68f8a5ca8f5e4258af20968c5e5409216486913a45b91fe5c580be46381d547fca3e2558b19468c0725cb8aca3b097323b68f8a5ca8f5e2bc9706485921a44e916e46895022908b1a2549719468d72e2b2909606381de463c1721c4918e5c24b331e286f21bd85622cc4073468960e47f8cca5c9909601c92da096950229a8ec62898e6e39a8e6207781e65c38172029970a8bb97220c1972e38ea24a81b85e287c51a3332972672d95022908ec25cc81f6428970e3978b0647f90962bc80724688ec62808a522989abe8d8a3025c897165c480fa1ca8ac23b8971e3cc893e4bb51a3332972672d95022908b0647f807242582aa3b097322bc8a266b2a36248580fa486971e45b972e2b28b1a251893e4685cb707d90a25c391fe42580724b68a6a0638ec60779abe39881725c4970a8bb972214f972e38ea1f13f8cafa2968fe1725c9722495c9339b8ec55c1cb062bc8e5e3cc8f2e1ca87361d28cd25c497065c78206040824d6b2cec25cc8af23968e6e6b0970e5c48ee21cd8f316afcb066af5ac32858a266afc76a8c44fff4398ffd5dac0be31650973b097321a28676540970e33297264258f5e3e287c25ca972e3b68aca2908e5e2bc825a5838b0607d824e03d80fa5c1971e1d289463cc92ef41b8b19425ccca5c986765c3868a5408ec25cc825a5838b0607d90961ca874a09380f65c150973b0973201c867647f8cca5c9868a540825a583972e3b6970e0608e5e5c286462bc8f3248891ee42585fe14f97121da872689685968ad52df1709f3d47fccca5c98ec25cc8f665cb51e347b9095463ce3a5c84ec301c8e663de8ec23b18a0229a8a5a5409726404918d46fcd1224650132c090113b0cf7a3998b0201c868a5408ec23af8a022969726096960e404c7863d38aba0924ec35c2868a5408eba3328ec246397253b0c8c25c48f7a3998b0201c92da4b7878640497225cb870638e8ec146ecb021e1a301468d72a3129715463c25a583518b3ba8ee62e151872648ee638c517f119a159450cb023bb879e3d649c726289c526fc98a26f513f460917d440cc6e43acdb28f650132628b023d38f562a58eea3b98bee26f8bba2e1475730e87551c4c15205c97222618a3226a44a33488d2a2e1407301c97322c084a25c98a5a) (ReplayFast.packedGroup 6 0x993cede3c5664b3f9a60200d57073d397063d466472598d1238366431c987e598fc0fa98ee3a204b6637030812d98ccc1e98bd166407662b2519215989c76a1f9662303d8d41987cee2485661b1da82061bc661704b897a2076613081824d983c84603c891d982c4127b666075a489365a565a7030a5a5980c202066824997fc59617f64f793d87f18c5c2028c565fb0fda11197dc19a6af65f307d8229421c3f678045d326a908617465ef307809697acfc246965e73bb9ac23d365e32328909977c5721bc503b0689039974c0f60934b2725b8b253e0cf8297465db1d984dd975c77e03d8251974ca9a2c8a46f27f8a024044a9b2a68a961e1a46e973c7863d3560f2bb960d972cede3268f19040c10209365c707e88d22af65c314f87321c1a1b53fdc0da3fd823d96fc1fa08a65bb07f872608a65b71cb83c683b65b332a8f1996bd08695965ab1cb83c682765a7314897a22d65a35b295ca0969a3d967c3f6104840e835659b1008406855659704e81ad964c0fe04b658f478922274e4bf72b389a92fccbf62fc8a2995bcac226a45d31c085d109cc2720fd829d8a7c402103a0914b7e29e95b92de872656f165859e7df629f7eda56e8a752174858b193b4ced2452658b09695a5269c80626965878bc8505960c25a5a9657f44f8b1995ece2a8bb6577389a2ed95cc6f28d586e995bc58e87c656b3b4922d421d14642165671c185d1958c15679243630d89059957cd163d5655b2458af5955c67639ba541485d21645b65532988c4a22b654f2fe8309158c5623955c9319d9c91952c95662563ff31ea3fd3fdcff624365471ff8abd950cf8a236653f14887661f7653b344891994dce3a72d65331e08d2e3d5652f2fb918994ac2ea00d652719da5233d38f569448ece3ba8ee62fb8bb62e164571cfa45591ec15691e651f0b783b1946cbc2945cc6e2e165133de8fa172dcede72d650f3bb86f1347cd1e62d650b3158ecd941c3de1bd65031de918a3d364ff0cfa14193ee4fa5548a4263164fb28e8a3255564f743e901d93cca5e93a4d2731382a9347cd263478b8593bcbc620864eb2b78b21939c1865c28e5e4549221484c6ae431d0c648464e392181d9937ceee3d664db28788bd935c83624664d306581e5933c0be07564cb3448f49931ca6a1a3a34292f64c320c9c9592fca6a313868e3b364272b08a32252880690964bb03c8035155c07615564b71a3a4b302e81d592bcfe63fe64ab3998f49929c0ba0794e331588e31928ce5e902649f3118b852f5cbd68f46497063a361924ca26079648f44b9179922ca7e23b6487064a3b95c8c18e5c84c0f2018ace30389a5920c18219381c991fe2f23c3647b30a89a991bca2609264632b4815638e89a9917c79e916ceee3d34ff744b8ff5915ccd63cd644f91382a9914ceda3cb644f304887d912ca1e3b3644729f8f2d910c8ce33f891990fcef68f34b430818255220c8822d089a190dd5023d2643320d891d3e1ca5a3e18b2990bcc6e33151eb06a91e98cce332268642b243918e3cd64272698c2a45c8b19905cfe690562b72b388068ad89a504fc13e0916417044a40f40ea361902ceda2bd64032988c5670cdc3222e63c727089c68dfcbce208636b296a31f2b78b1d150e2ea150850d8c5c19a05363134539139007c01e2d1630f39f8f4d72ecbba20851df0b991dd725c8ca2405c332878ec9486ca520aa89be3118821480ccd61d28f391c7ceda1c751f72ee882547cc0c606a806f01b8a2947bcbc22f18ebe28788ad47ac19e00d51d724e8c9a2388902448910d1b8ce4e1b851c7295a31107ac28207a51c33979cb91d5cf721d543d70a183d546fca3a8c351b7171a31d46ac96646f51932bf9c950a7cbae0a7471b0a08719460c2828f14e4709f8e4545ac2828df50e731c8cb93ccc3268da48130cd9c310b2c26e0b2455709fa31509dc276155455309d8551153c27615342d309b82d10b6c26e0b642cf09b82cd0f4c2720f447f31fc88110a6c26a0a642a709a82a5241caee24149ab26189a9268c9862684b1b2ba8b192bdcaf23cc423f2bd823d3cdcaf23cd4f2f2bc8f2d3cfcaf23cf490f2bb890d240caee240490b2bb89090a8c26a0a8429709a8295413d0e641350c743990c5422d0e64224a874608a85456d182456510b46091093eed1ea3ee50ef47d90ed3f5d1f63f5500f47d900d445d1d6445504b4759049454d1ee454508347b9081455d2024555113480911141fd20241f515f486915d42cd21a42c50e343891c5459d0e246a5137438913543ed0e243e513345a9131401d16a4014fd345a8fd13f0d16a3f050ab47090a9458d1f246d50db47c90d93f2d1f23f24b474648b452a1d1662a1515f4578a85455d1622a149ef45589ed454d15227b515b45689ed8fecbe60b5c26e0b551ff2ba91fd8fdce26051860e15c63f307d818e0924f3b2bc8f3974dca6a74d606f299a06d20ac27e20a63e309ca4618f3c282900472319f8721476c27e476448f)))) (q (q (ReplayFast.packedGroup 6 0x502803252e8e5605d8e3a95867f71d987e5800cf5e1faa0021e0a7f3534a7ef3d894cd800c03200a93ba5338f6253488c21de94620f9857a50e830a800853e50267eb13ba089800d4ce3528cb65258c9a846a0a610aa0019f9c92a52a67e33dca4a99d3cf9232d8c723d2647f28c8b192a0cad291f89a9209c9ba20946ab1e6a4591a9c6aa2a086a5927cc369274f232fb8c7e2e14f133c48a723c85bab3278da56dccc869d35b5f1d3874260f5b2b6d79b2a6dc840e6c25b2b0fe9b296d7dbaa6c484026d767df0ab876619867db597955e8f0c25a6365bbb8f0a7da103841a6ee67db6c484166cd67d72f1a3d1343cd0e3408b854f0d3c24f18b859f4dc22700841a6d15ab70a182821be48136c49bba1019b5d09bc26e2045aaf6ab9ab59f3cb5e0fa67cb98b8c199f1c2820068b7200d5b2b0fd9b298f0dbee6ea84126ca42db8f082d99f0c6169efcbfa0bf67b32ef839a0ad5adb0e19ad96f4e7b26c89aba0d39bd16cbcfc24065acf2d78cbd6abdaae6b3833e6cb5aaf0d09aad6ebc7721f65ab76c49ab60d39bad8f8cbfa0c15b53402a3d68f85b036b79ba26c483166d35adf6b79b020ce9b516b7c3220c49b216b6cbfa319c06a0c143d331983d16abc35a6ab5ad330182fd6aac30e6b69ad20d283466b7a7a66aa67bb01d82f99ede7b666056835a08cd259c67b73d98f6265c4cb33188cb19ece7b20d783466cb67b36b3834a6ab5d23748a7ba9ed9ba20c583469ec67bb748830e6c49b220c883526c0a7a66ab67b70c383120ce833e6d4a7a66ae67b30c39d226d3a7a66ad67af01a83019eac06a0be67a701aa7a32fe83015d1cafe2c097465d58afe2c0974633697cd5d1ccd633497459e7cafe2c097e25d38cea5f1561b58696321d19789586c7521d296199e6d6125d2825a5414e3f2ea8e1e38f6797016a7759e4cc060c0678f01682d598ccb9a3598be298c82999e2cd669e1cbe2307678301784729dd677f5cf97561d096119dec1c602367772fa82d10d8c0ca0d867733ee905d9dbc2d29dacc1e9d9d16640d4afb2be8b065e4961e09695119d8cc064765d237489bd26e883426c8675f29a8ecd9d6c5aa16c9f797e0ca6a54d5d237489bae0d29b11748c33a0d59b2d71adc6a0d283467485c6b7e0835e71a45fb1ae862215b45f717e89ea17d67572988a6a031675312a83e98f3c3f68bac03e8ba4c6b31ea3cd0d8cc6a10d85020d883d19d2c05e9d2674f12e83e99d2cbe610f85023a082d143ec09643e8fc59d1e74678d85be7c86747164858e77367431dfa5d19cfccea3cd490720c893e241673b3368946242673714787d99ccca263d28f4e30184c218a83099cae72a7969f4a166a1a169ec2421fa5a5f6979a5624f9a799cbc5b21619ef59cae72a79085b27cb672b16085867775a5369485b21619f31694df52166a1a5692c952692494324e89426945a4b25189566925a5f24d894a69763933dba3919c9de8e7e685b288c672301981ce03148a722991f570cca6270c671f2ec8bc23af671b28f893e2c6671728fa7132b28b19915cee2915670f0698776094670b2518cd29c18f2e27589e62c6a48e2406707489922a44b913e24089d22c664e305c8ae229589c22718bce20880be938670328f895648566b32ee88a6208622f88ca12e35fa22d96ac2c21d2a00d122c48a0fa5cf705c89c171cdcf67d39ebe0cb9c7173ddcf60c583467265cf773d831a805609f50e946296a93b981cd1d245e5fbf0a0827e0a1a6b28279fbe10ea0719b0c85e6955c8772183420ca835a7145c879b0834e0c79c859b0e6c271666ff9bfa0d27db83f685466ff9bf83fa1039ee19bfdf0e100a085812c72e0b0a0499bec91e34e66f7043812a24766f314d87e59bbc31e0ca9efd9bad52a0969629520d4829ba9f861059f619bac40e104a24d520df02859841a851547f51fa6ea520895251d66eb255894a526547f531947e25094a99b9d3364cf853e4d166e31cc872e5996123848a1421628582865881a7c766df843a12a1a8a0759b6d14a42285d59afc3c69af5eef7bb9faa0ff9f197a8c59e7a866d71228d419b4e0ee85b83f60ff9f928f2a2ad9b3cb1680466cb64083c666666c70ff9ea59b0c3367aa66bf13a9ec99aee1227cf841287b66b79ada6ba84683f67cc66bb0ff84067bd66b7829a0721049ecd9ace6b210b84527f466b3845842a7ff66af0a3a6ab1929f219a8e6a29a99f3a16e9dc99a9c5b616c9e499a8e1ae78d85ca7c84adb2f282b5155cc061554a4b2b68a4a2c8643f08186f21baa43e093669f3f9a64a1eca6599a6cac62c666971e1a6499a4cac62548b199a3cb662dc8d399a2cb4e34e66872b889bd9a0caca2b199c199fe67e3278c9a608667f6708ca260d667b2b8a5b999dc2860a086ea4f5667329f890199bc56e38b8e2a3d3666b29388bd999c3ea3218c7a38266631c299dd997dca606e9dfd996e33a8db6653980a65209455035408f55995c0ee00d6653068803507ec1fa02a8035) (ReplayFast.packedGroup 6 0xef68231498972964681f0a1827e18e65e3282899215d86394aac8be22c8bba8f440a348790b61ab409f0278002028518f3348f3a463a5e119ec19602e867a07952a74a992aa00d681b4b392d200d40b306480b2076681705c92d9733c796733681303fa79f25aa43139cce7e39c85719d6cc9a32a96591e8c1a61e8a30198dc97a98d674b2ad8245269cace269413b068813a00d66330d0a6319c2c32a9d263533daa70988be35288b65cb2b5a5c9303ca3630362b728da2b547bcbb247b66ab1a1a6a95d1d7469e75a5f6929a5d250c946250520339792018f3c33e8f3673316ea7599a9c5829a965e71e7a5e5966c3f6966471f3d8871d46fc64e46f62f32c0a2f12c9cade2c9647f2b0a47d209cbce209646301fa731122cc8612251ab28ea4610a7cb0246a426b09a829d8ebc2828eb680f0639abd99cccd299c8f35a02c926211803536bd1fe255917a4748dad39ece7a39c918a4378f51908c98a908490324f883224051d72328ad647568070818245974c18e5ca81e592cc8ca24162f326387fa29a8e6628a60033b8a709747c1f69745bab07da7414f6e0f685e83fa89c42231fd9cf62de8b662d58e5629a9baa088a4ce92c93da0778c5a2898ec96eac7266ea9c1b14d8f8a1fb5bab1c99c1a1fd9cf62de8b56395a7fa332a0023d78b560ad8b7a39587fe2dc87fa32d935a530933a4fe941a4fa92f25049422502a68228c895213d8b1a45e91d26ea8cce3348cd64fc938e03f8929530d4c274785ae1709f51747e2068a485b67dc5c1b1c98b562d9802a02e852a92687da1d9830a6f2c5ea0eb535b4d6937e5278ca253554c38909faa169a2914f6ca6a3e29d1d088c7f673d87fe2dc8b7a26380322d5857617a93da1a28cca29aa7fa3be8cc65308222083821e2af935a6f29b361679c19800ca6a2d98b560aa8ec6289972e07980ba31642231ff898e14d8f8a1fb8ec608482222858abd530e7fa29a868a0548b722de8b822d98b5653094ce5378a329fc949e8bc8f5e80082aa3b194d63048c4a2899486079894a0218c0d8bccac290994868709c8625a94d6a0194b1392ce3a392576b8bc89a94f6e80a1fd9cf64f693fa506870a3b7976a3d7941a2b48f8a3329412502a67e28c93ea3c6895295fe57e483576b1a28a6a0aa8ec628981e65da821a1fb4e4b39289a9a02c1521fd9cf6a0393664d2933a4df8ede38e8706a02680f93c81521fd9cf64d9934a4ce936e4df8ac228c8e3a26a8b364819cb63d9a7fa4e1680b2b48f5e3c5920e45189aa28c8f8e4db6687294a6854d6d35a3268caa4dd535b5268c9e4d6650f1c981fe1dba50da01c8ca9c25cf72b89cf59fbc7fe2dc87fa2d9896e9fb891d747dd1e43468031a28e663dea75d9ffcefa2af67fb1a28a6a94467f33b88eda51b62cb8b1a176356a2c99fbc0fe34d89199f9e6a2798858277a5cd734d8929726cb722d58cbd26cc9b228a5c8725ea1c13ccdc867358f327af833e726576b0e98b662d585365da66af26387fa3aa8e8a28a66ab14b8c4e0ee46db1b68abd97ee55282e841281d65530fd840684d653b97e9f25882c68614b87ed522c6861fb547b52289362529479522d48a24f947573dca5673d61d74459179870c7f61fe80be29988b17bac9721ff87fa94e5cd77219cd67c3831a7f95e371fd87fa9544e470e3a3dd2a6ce463da8f6e2e18d4a3d787f600ca0025379eea46e8a9a4bb91a207d8a02063a5ba506a322512822a270928251b853e193801a530815678d85ea4df8cba1f2a6b57bacb021fd8e667baa09f2948ae22705eeb4b48e567ba8a6a09692817badeea82761ab29489c1827c98e00c87fa00a8a2a3b1868a06b60033da8f6e3528f5e2e180325378e6680081724a0825a4b4878607d8f56093a74203ea68d800ce5605d868a29a8fa17d5c68a4345eeb19d8ec5391cb863919409439c8c21de8579391e0022e18f5e00c802a17aa1c2518857639187b61f290e67ba9f5650e853e9f1936e82785129ab93157d5c7fe1fe862e39b86363d58a025348ece334a3be9f950e71f287b617a8d4a7d593ba34d8e665338f4e2ae90e686aa1d6874a21a1609f85875cc9e4db61ab1ce872e4b190a250e5f5714484964db931618b828e50e9f3714fa6a97bad46200c802a7d5a1aa4ee85129f1936e4c5828e7ba86a27cd61ab1cb873e50e94d27e2ce6e3d55f578879f8a160a1d5391c03215d946217a8d4a39187be9fb943a1dc877a4ee8d365348cd686aa7f27d5858e88267f3160857e7dd67ef518803200a853e9f1936e1c0a19a826864a0f1931614493b952ec64a0b09ff5391c5ea3d787f600a87e21a186761a28e464c5943a14fa7ee5348e6653394ba3d387062948a967fe9f2626f831e3a9a1b9870c8c29fc61ab7cda1aa169a1c1800cb8600c802a800868619d868a15c940a0ad93160c1943a9fe93ba0b084f27aa828e4db67fb5028f5e1fd94ce3d894d239988c21e094623d387e614f8a9652ea563294821a27054bb5339272)) (ReplayFast.packedGroup 5 0x29572319155a54c806567694f3bba94b1bda94732388d1205c7fa20569432f18bb222b693f0558e49a4ec3f67df65b32b5a5b1431cede2b590c50b7c2de14584cda4dc96a8ca49df232912245789de725693347a8a6da4be20e16f9f59484e7467d0a19a1669e51270d21272d42e78df82e6270692b05283056b3cb4a6b367ff2de8b721ffa7fd735cb661fe8b721ff9cd5685da161d19979a49c78295769230f18ca29fa691f13c9fd5a46cb4e2d48ef9a45c14215d69130be82fe01f8149a43e292863840e7ea489b2268821a42c20e2af5dbb08e9db929bc83e90848f31039fad23ac8ea29b88f1690da421d087326855a43690874e67c68cf712a8cda41c9fe28086391adc1f23b786b5a40c0863cc68ff1d095ad225c89672e68fb14487d90b9ca0227f863aa0782e5a3dde9a06fa241a3ccede3b6979d712c1be0719c49a3bc62e18f819e15d68eb2f3a3d1a39da527979de6a38c58279168df27d8abda36cb028e78abe3ba8019a35cbc22f189c9a34c70661c68cf79781ba73e68cb568870657068c7232893633aa8c39c18f39a2fc83e22f68bb31e83e5a2dd13ea2cc9369a6429f3df829da2bc726a2acf7e1dba6f103cc0f204b68a714da8a33df87e994ac2825d4932294a689f0ac88b5175c31a175689ba2687421d49939a26da421ce9979a17cae25c6a85d0a7cd120a76897837a0921039ef1a24cae22af688f14d87d9a22cd1a03f8921991cafe20da42190dc77a3df87e50b9c2e600d4c3f1db87e50a7c29e9918ab22338c3e90d68871dba325239c936239688347e90465c264cb3dfa4c9a1fce762df8b623dfa501431e5b21c283c6431687b42c86b196ccede96c50c743186b196cc70a96c6877033a79da1cd53e096963da1bc76e916606f92ba06da1ac13a8c0686703ea361a18c78603e824d8ccc94a201a3322c6685f38689c902cc0be29980b28ee6817295a815a16c7729cd685720f92a9a14c3c61ac684f1d0a61d19bc66e14a8711473e2d27a3899e8ae4af747291ce41191122bda48b29ca489a12cca232a9a45a11c17608a68437c4a59a822683f7689d5e1009d751a6c69a839a1d21a7a24d1a6c69a8358696829469b1a8869a86f683b8bd8019a0dc7fa2638a29971c9969714de337b8de28606487280a485a0cc8462605eef7bba08f82384120fda101823e18e101a08d9b6e6da2fd682f062814d7c1e14a7c1841a85c682b27c8a0e077634327fa341a09e3ca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,219929),(3,16172475043465),(5,14317711826952),(6,61437099),(7,276136600307031751799606276),(27,4439367835568378503),(28,44062760),(39,18151616032777),(40,6903811391202550810),(44,13838695608980),(60,14321480437895),(64,14250479009434),(77,31590016667),(78,13353363517077),(79,10946568595086),(82,8142874722520726),(83,12252775786643),(87,14315832778760),(88,62747819),(117,24736245896),(122,15285306875051),(126,13354303829641),(130,13356719748742),(136,51212441),(143,10066995192540174),(145,21381065870),(146,25543128214),(147,25543128206),(148,25543126158),(149,13078081645710),(154,20075359784997),(155,20217631100425),(156,10278584881795109),(157,10774259140945426),(164,62247595),(165,10277415978813956),(166,10280715588489253),(167,4602165305551708322),(168,10280715587439108),(169,10280715588487684),(170,34423820472),(171,62217387),(172,51728549),(173,59855013),(174,12668049640072),(178,10347922430381574),(179,10351222040580135),(180,10351220965264902),(181,10351222039006726),(182,10808618877734406),(183,6697629893874318),(185,303828244697785142627445057682),(189,1144975072032787951076498),(190,12530342776454),(191,15829952975015),(192,15828877659782),(193,15829951401606),(194,15829952974470),(216,2021521471535075343),(242,6489729889394542632),(243,26757124263),(244,10492439491008010),(245,8636282449259699),(246,3429292128171019406),(248,48848043),(249,31455796395),(250,61430955),(251,12674429190720552),(252,34426681015),(274,5840788570236004868),(279,8953355323399339),(289,10384342939601924),(290,62743211),(291,62740135),(292,17625267677880),(294,2723222556571671756334),(295,59091664),(296,4602202692570930850),(306,25550470809),(321,6849983777411741756),(336,2021134443441310212),(339,10770410850248210),(340,10774259678341171),(341,32125832847),(342,8985096327357593),(344,8635867705732787),(346,16455826000049),(347,32529542323),(348,32528492178),(349,32529540754),(350,16655125669522),(372,280906061057060826057562644),(373,1455559870718008931133449),(378,116901),(381,10911423485731878),(382,16655798593191),(395,13081444705446),(396,217903),(408,62223531),(411,49114793),(414,29039088281),(422,4258096022131628091),(425,11052161512006698),(426,17626476148399),(429,5660923447027979295),(434,16868412085425),(435,219935),(438,2309849960702910756523),(440,1159188325357606077547674),(442,13081982624938),(443,196383),(452,25147043504),(454,6556823552086183),(455,13449174318341663),(456,32801910441),(469,8988677403673762),(470,195425),(483,49114783),(484,14317319426183),(488,48062111),(508,11406618723912196),(516,4259256280701493293),(517,27030013074),(518,125605),(519,55677125),(520,59871429),(521,32935873173),(522,16036111404687),(530,15833181032070),(532,14868144796308),(537,17205419931314),(544,548755403131451269744648),(549,61186757),(550,30656531081),(553,31328406153),(557,15970888681608),(560,130747),(564,61447371),(566,17625266885304),(569,11687889691515460),(570,22829382801988),(572,2365440418530687476269),(576,11759152459977801),(577,11758256689549838),(578,11759150178276366),(579,11759150178274318),(581,196477),(582,16383207118022),(583,14321487285390),(584,16383207117966),(585,16383207115918),(586,16383071587470),(592,15420035998287),(616,11970670340647492),(617,11968745252885012),(618,11970670340647444),(620,2273370874297187904661),(623,16797136956100),(624,158759133683713909077677728794),(625,16797136956052),(626,16797136160916),(631,1951464593711159725300250),(632,9023792647082672),(635,7642263195390348310),(658,67224277),(667,8670639898832007),(672,1182847721010469317140),(673,7732475925962986522),(678,2236279510273802961521),(694,62214309),(697,115413),(701,3405734601147296029246),(702,7858919386936360),(710,12393708111573072),(711,30256771280),(712,34418833624),(713,67224271),(714,34418831568),(716,1088250721305269230191770),(717,215893),(718,41759380),(720,13081841052814),(721,7281835314229838882),(757,55675557),(764,8213862748890262),(765,11970669802986004),(771,1876493624525727752),(777,24754071572520),(778,213845),(783,17626460944048),(791,13449243308617247),(793,15829951401609),(794,31856088719),(811,586608428849823252764712),(812,6561189349643294764),(816,123117),(818,225),(829,17692776581297),(835,4367980327575576226),(839,617697189193409654390037548),(841,17624998441129),(847,17487022103726),(848,32126885035),(875,1182631054821037216304),(885,213885),(887,62247601),(888,4638194236631601200),(901,8670639496203414),(902,52529829),(908,8813030826407607),(911,13097123349292581),(912,64346858),(913,61170341),(914,605618032311560561519124),(924,34290362002),(926,2365785620186692943010),(928,156455),(944,34274623126),(948,174903),(961,124653),(964,13378874294458428),(968,4530145099213014178),(971,13449243308649582),(972,8174891275718697),(973,13449243308645438),(974,13449243307596862),(975,13449173917031486),(978,17626477227246),(979,17626477227198),(980,17626477223102),(981,17626476174526),(982,17557085609150),(992,66962079),(993,63292112),(996,32275028708),(997,8177645703238280),(998,203559),(999,11442976434726964),(1000,17626475638968),(1001,221977),(1002,10387100467251240),(1003,199475),(1006,203529),(1008,207625),(1010,199439),(1012,207631),(1013,201493),(1014,31857403538),(1015,10527830424705064),(1016,131297),(1017,81543),(1018,211743),(1021,520199608483264574796822),(1022,13353361943174),(1023,221983),(1024,204577),(1025,207649),(1027,201509),(1028,17626476134038),(1032,2364612248773882307631),(1034,28637738137),(1035,32933247152),(1038,26080788119),(1039,4512127327398610079),(1040,9023792378647216),(1041,211839),(1042,217901),(1043,221997),(1044,16593392079502),(1051,196449),(1052,15487963053721),(1053,3897948512401044116),(1054,2861373215666866762262),(1055,213813),(1056,215861),(1057,1644827881036393499156),(1058,222005),(1059,211767),(1061,898996187998431274884647),(1063,48050836),(1064,48053914),(1066,204601),(1068,211771),(1069,213819),(1073,1182846133996286138906),(1074,203625),(1075,67232481),(1076,24736246932),(1077,204605),(1078,199487),(1079,4602202831495201954),(1080,208751),(1081,17555997419154),(1082,32140285161),(1083,201541),(1084,204661),(1085,207685),(1086,11439874102266884),(1088,62773993),(1089,215881),(1090,219977),(1092,213837),(1093,217933),(1094,219981),(1096,211791),(1099,217935),(1100,207697),(1101,208721),(1103,220001),(1104,17556546614943),(1105,219989),(1107,7444104811786046486),(1108,7588219999861902358),(1109,7516303143849202714),(1110,7732335187937758230),(1111,7444245549811274778),(1112,199535),(1113,208745),(1114,62741675),(1119,2198555448270330287631),(1120,24472538767),(1121,34289608370),(1122,8989294401258658),(1123,605636407736361490349070),(1124,16593392077966),(1127,185137),(1128,93855),(1130,23381421615641),(1131,8460704588861608),(1133,6627328378825237),(1134,66928278),(1135,9857472736277000),(1136,5588935808879710742),(1137,7507627572015766),(1139,2254761506879107541584),(1140,217969),(1141,2255783217497148484),(1142,15828877659791),(1143,8668436978553479),(1144,215863),(1145,8354394079863962),(1146,26086294679),(1147,9023516563316937),(1148,1163753641890679170871433),(1149,31328407749),(1151,12393710260369481),(1152,13449243306257967),(1156,3393193098364350517),(1157,605636479971047367548990),(1158,4620286152142844073),(1193,6414433028434974),(1194,7614420870335624),(1206,32805857940),(1207,4620283948412502069),(1211,34426713247),(1238,63014509),(1264,4367733418490394670),(1270,2180469422367125315629),(1310,14183106921041),(1311,8459670165489233),(1312,4258096021861596205),(1314,34409111721),(1326,1700312862108431179305),(1328,4403829692127303733),(1344,2365785303046307806370),(1411,7444104398663094806),(1414,4582072343223623208),(1440,2346453596407682849822),(1473,2365785724841891552930),(1474,13449243309403679),(1475,6128983214411520585),(1476,5606774698519847962),(1477,295535712162958065967576086),(1478,32805065364),(1479,295535712162958065967578646),(1480,7614212822613657),(1481,34423011512),(1482,13353361941641),(1483,27026076310),(1484,15212555105970),(1489,8459597142613544),(1498,13413229596289556),(1534,6130823312742444),(1546,4511425016225936533),(1669,2346778138157082770975),(1680,4583551327031819807),(1682,14183085425233),(1684,4257884226808998421),(1687,16520375747153),(1694,9019867302538895),(1706,2060132747123304714766),(1707,8178122433302569),(1709,17205151221402),(1711,49102486),(1712,64845471),(1713,8354875116201114),(1714,28636704409),(1715,63036135),(1716,16448428265639),(1718,31320526473),(1719,7858781682688553),(1728,7858783025449001),(1738,7859057904404525),(1739,150281),(1748,20149716407823),(1751,6556817215477791),(1756,62740111),(1770,89759),(1771,12944005750959),(1774,8318861535430701),(1778,8034704886680712),(1780,8178123507044393),(1798,63273144),(1801,3428939867694849544),(1802,898876013521427068899865),(1804,8600956737515656),(1810,8313700577473049),(1811,4401293662086260232),(1818,4186036773160776233),(1819,14311925762056),(1820,4185825808144715817),(1824,63530651),(1825,32399263385),(1828,34423812279),(1829,11759150178277958),(1830,63036099),(1836,10351220562611727),(1837,6849983638758520373),(1838,61182149),(1843,25144671894),(1844,162564401174893243629053812485254),(1845,8953351019256974),(1849,14311925769224),(1852,2253931786957059811878),(1853,55937177),(1857,17624998465240),(1863,49897119),(1864,7858783027546153),(1865,34423795863),(1866,1211282219627637700650146),(1867,34418833561),(1868,5912387943879447048),(1869,34420649625),(1870,26268053304887),(1871,7887907310047788),(1902,4619999305614261791),(1933,32401101507),(1960,2365583970761425308180),(1978,34288803523),(1979,4403828865614538797),(1985,2180253249584195723309),(1997,1700312792014834127396),(2005,40184980),(2016,14935492417560),(2018,17626474052791),(2031,13080365655087),(2048,1182883431840319575099),(2066,2143250896027635179049),(2075,13838695612057),(2076,189281),(2083,4403828865601919525),(2087,55937172),(2120,4618172198614493744),(2154,29583837332),(2160,27970078361),(2165,181069),(2178,34423011497),(2187,4259575140955775544),(2194,1700276833380399603241),(2215,4617890167421950501),(2221,1876493624525753364),(2226,2199422119911302156368),(2234,10280714513697289),(2235,32528492181),(2236,34276717206),(2237,120485),(2238,195405),(2239,2273154701721233337481),(2240,49888918),(2241,4259573757019726396),(2242,5840647836106263044),(2243,17626477198519),(2244,6147068119103343638),(2245,23932512403),(2246,24736246920),(2247,59093200),(2248,34291410578),(2249,17626474052795),(2250,16383207117454),(2251,794209590657419609659970116),(2252,1182684710162629171785),(2253,8670227180917398),(2254,26080786054),(2255,8425243860378778),(2256,33200091796),(2257,101029),(2258,64326293),(2259,8847113526539938),(2260,2292128882443198026),(2261,65887403),(2262,14663329327750),(2263,2180468999317534040100),(2264,41757838),(2265,63292124),(2266,115408),(2267,7507628108887174),(2268,7471064484960277),(2269,25012299429),(2270,49110687),(2271,64327877),(2272,64311461),(2273,9024137058431177),(2274,62245035),(2275,28494080647),(2276,4620003840698401357),(2277,199463),(2278,32932193941),(2279,53310635),(2280,26080788105),(2281,86181),(2282,4638161121660468910),(2283,25684435627),(2284,32932193938),(2285,115329),(2286,7613177733124230),(2287,31319215759),(2288,15409817337369),(2289,15147331850388),(2290,121509),(2291,10280715185572361),(2292,59877573),(2293,199467),(2294,32274502889),(2295,61165733),(2296,16036109831814),(2297,8354394079863997),(2298,20287290891304),(2299,12674015932998184),(2300,49888921),(2301,32931931799),(2302,10351428197436934),(2303,32274470565),(2304,8598825759494792),(2305,5516420955713332775),(2306,13449243309435966),(2307,13353363512454),(2308,25012299410),(2309,28102444191),(2310,25012299413),(2311,119461),(2312,8670639898856598),(2313,4510276845343252),(2314,605636479688402410175502),(2315,62773988),(2316,14321487286926),(2317,17555862417072),(2318,10316724192172072),(2319,6697975103971999),(2320,16592989691590),(2321,13449243307596875),(2322,17623381282488),(2323,1551301791615897301191688),(2324,13449243309436014),(2325,13449243306260015),(2326,17626476149947),(2327,17626476148383),(2328,17626477186711),(2329,25012299435),(2330,33736451730),(2331,34426696351),(2332,8281133738187943),(2333,32931145362),(2334,7516091899641621017),(2335,24206461151824),(2336,5047131594090096648),(2337,13353361944200),(2338,22831403409485),(2339,181071),(2340,17002750096008),(2341,41759374),(2342,48050824),(2343,8530729726726818),(2344,13449243309407287),(2345,14868147417750),(2346,34426713326),(2347,13353363518101),(2348,11758256690336270),(2349,44380820),(2350,14251012465807),(2351,17625266868889),(2352,11759150178277961),(2353,17624576897684),(2354,17557085610703),(2355,27026076308),(2356,14868151087752),(2357,16383207118025),(2358,8706511870202504),(2359,17556546616507),(2360,28639315097),(2361,605636533169198143663647),(2362,67224280),(2363,62230725),(2364,67224217),(2365,10315903189158404),(2366,15421656838700),(2367,2364504092013674908169),(2368,2365785584246406606498),(2369,4511881036793994906),(2370,9024133289832617),(2371,66942642),(2372,34289594552),(2373,4367909821669803170),(2374,4422058708693517474),(2375,4185826977996690084),(2376,2365785583279769481378),(2377,2365785583279769480866),(2378,1690963467359837248552),(2379,4602519352599741602),(2380,17626476158639),(2381,6849983635535459893),(2382,1737206709590933658155),(2383,9023785930682543),(2384,33080840888),(2385,8811378329093786),(2386,4582702769672331820),(2387,16036111404678),(2388,4257884074858010149),(2389,63279799),(2390,13414058936560702),(2391,9024755802143919),(2392,29583837373),(2393,2843054472614098266644),(2394,196407),(2395,11970671011736084),(2396,6697975103970458),(2397,32931145365),(2398,33199580821),(2399,13414054902149200),(2400,10874345777177),(2401,6147422235541944380),(2402,8454709719623711),(2403,21388970456631),(2404,14321480457864),(2405,6414433838246534),(2406,8316454708729381),(2407,8316453904472613),(2408,7894102416881722),(2409,32399263913),(2410,1755761185668823014953),(2411,3147425749830305868308),(2412,13378874284209709),(2413,2364611967298905595437),(2414,57767572),(2415,29577259155),(2416,1755833665338289711647),(2417,8812203233877139),(2418,6849983638351935547),(2419,17626477227167),(2420,3897948512402092690),(2421,45956758),(2422,8386754767572110),(2423,2310209191628093600914),(2424,3807595047698377874),(2425,34426680991),(2426,185097),(2427,529875341137308364835844),(2428,29577264788),(2429,49102483),(2430,4257884090161715749),(2431,1465024077460194977409558),(2432,49888915),(2433,7258851368003614),(2434,1755508912484799240746),(2435,27971654791),(2436,25550470798),(2437,8494028689579144),(2438,17205151229087),(2439,605636407174237379394619),(2440,16448964345487),(2441,17617468088479),(2442,310085877745739546274864702),(2443,185125),(2444,2003297548416342053),(2445,16588417880718),(2446,7331704637832846),(2447,7332600410621087),(2448,34409641648),(2449,16933634019990),(2450,26088129695),(2451,6849983638758520891),(2452,13357122403982),(2453,13355109131407),(2454,14663336150150),(2455,3176525669672703001),(2456,7887904620439597),(2457,9023788612148395),(2458,8177439543233672),(2459,9024748271529139),(2460,1807026913035714494762046),(2461,13081976271924),(2462,55932564),(2463,29678132),(2464,25475636),(2465,64072388),(2466,8460704186473646),(2467,16524806555310),(2468,12393710260367437),(2469,34276459679),(2470,12393708110520397),(2471,14663335363743),(2472,4401999414895340082),(2473,8597238735727141),(2474,32390859912),(2475,16866119348886),(2476,61180553),(2477,4257672983957496877),(2478,2365440914417965360173),(2479,1626381700530844226084),(2480,4330500227388971077),(2481,1570969414151919914020),(2482,4041781529419995691),(2483,3753480239209279526),(2484,4618383166602771501),(2485,32126886571),(2486,548607702689322720577556),(2487,1755761611263844315184),(2488,6132946891992628),(2489,12806293055020),(2490,4329377494894428712),(2491,3392910653373043239),(2492,34423012540),(2493,27836124337),(2494,1135576565281500757056654),(2495,4185967233640484909),(2496,605636479972147551310398),(2497,3534861210083680886346),(2498,3947871807229455),(2499,48053902),(2500,12393711870980176),(2501,12393711870976073),(2502,12393708111568457),(2503,17625265851096),(2504,13766483585673),(2505,2180469280802050449461),(2506,3753481068554002485),(2507,3212766661833941013),(2508,8597928077978133),(2509,25550745775),(2510,6020791612624887310),(2511,6886012574018337839),(2512,45956762),(2513,3320923433850925109),(2514,27287956622),(2515,9024755801905892),(2516,31451860623),(2517,29169357446),(2518,8455123784473118),(2519,17625264517273),(2520,16447352950415),(2521,185127),(2522,5318195439232651304),(2523,529875341137309178285574),(2524,156425),(2525,10351839440555526),(2526,9292596612697092),(2527,2346093309130715192360),(2528,20218434833935),(2529,6489131755068493864),(2530,6489096157701104168),(2531,10351222039006729),(2532,16447352950406),(2533,10351839440555529),(2534,4041358912985783336),(2535,27836125838),(2536,16035036089990),(2537,16035036089993),(2538,12530342776457),(2539,15828877659785),(2540,61164169),(2541,2347067846277272494126),(2542,12530342776463),(2543,16036111405223),(2544,8211108992733351),(2545,25009398918),(2546,10316731723073576),(2547,60644523),(2548,4620004879959654445),(2549,62236869),(2550,15414409099308),(2551,62226091),(2552,34291180270),(2553,2253823700426430638612),(2554,2179892323958459750954),(2555,17487018434243),(2556,26221280891),(2557,17617468088495),(2558,66971801),(2559,4583483298533962906),(2560,66965657),(2561,25140472974),(2562,4294759445663655054),(2563,49102489),(2564,27836125871),(2565,64072345),(2566,10877308303390),(2567,16929735394966),(2568,32400825992),(2569,8354663845941896),(2570,28368253588),(2571,12252776573075),(2572,8459670568144519),(2573,16934844335766),(2574,48846501),(2575,2180108500249846241806),(2576,2180108711771348426797),(2577,7755155661992082),(2578,8457045773939757),(2579,605636407174237379393055),(2580,2898338761752725707290),(2581,7614420870303879),(2582,25281261231),(2583,32805046932),(2584,34279866010),(2585,54345366),(2586,13357122403989),(2587,34426711227),(2588,6414433824042028),(2589,27836125711),(2590,7444243346487006234),(2591,8988746121839799),(2592,13414058937314847),(2593,34426707131),(2594,16589365548207),(2595,32396376248),(2596,8811377389573274),(2597,2364576152508449184298),(2598,4583551325958077983),(2599,8177094997658248),(2600,17555862941872),(2601,34288794808),(2602,34288793787),(2603,66970299),(2604,12393708110519885),(2605,15102904761359949),(2606,31858449579),(2607,8177645701632135),(2608,310085840707572915616126014),(2609,605636407174236170648623),(2610,4041780021495364120),(2611,8316176096614425),(2612,4041778162167999020),(2613,16317309627028),(2614,8987161402103450),(2615,8811240487490714),(2616,2179927578348851841556),(2617,4257884226819512373),(2618,64334021),(2619,4440069733091471014),(2620,8949634914645544),(2621,4403829412404975641),(2622,13081981836969),(2623,4581009583225454104),(2624,8174891275670025),(2625,14936870577318),(2626,8811378329097365),(2627,2254760801819425822765),(2628,4006810749039628455),(2629,32529540757),(2630,34157218490),(2631,1700276837297543729702),(2632,2179892323954302148141),(2633,17626476176047),(2634,2051487103507484191878),(2635,2253895969122390403605),(2636,2272956225645335889031),(2637,31998186126),(2638,2364575727395786742315),(2639,605618032311560561519129),(2640,8354461990884038),(2641,54105771),(2642,4510861583625320090),(2643,4600933576172730010),(2644,3824405809783400472),(2645,7519155002404807706)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35005,get4 s35005 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35005 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a9805794c596a914e2b1f187be0aa99021edab02391a20eac49e5238aab07ac1858a16d9f25ac1df42167a199794c7b61efab067946b131ef87b6640a20e79eaa4638ace2aac2620f9cc91b68836aff194aafdac3c7026406b031c3997538ad90238987be38a87c6a8e957a0aa8b52ac0ab0e0e382b5ac3c7be1f18e2a3898492659aa3a55e81561eda9fe05081b21248175ac2c1428bb876215d6b071f187beac0957a075909e8d0991e9d7864a0e99749ac0c656abfc52a5d263231de8e7e156a3223d348832018881abee9fa2eda7f9a27c97a312a89e3cc6af729a868e9426af3371aab58f8c3828f86aef1b18575a01c18ea016aeb448904672589e63cb6ae719d8e6e18d58cb32a8c9a6326ae319c8711ab7c76a1f86adb889a25a16982b67e46ad70dea7a13fdc8323fd62fb8be8f1dab4d21e42da851ab3ca3e252a5b2ab2c75a9a64d2b3de8f569448f4e3b38d2a2ed9189ab1c77214887e9028c53e0289d39a14cede1c2a851ab0eac2ab187b61eca141ab1eac288987ca85b6ac31f387ba1f4a129aafe21285887be896651f33a88ca9c1a73d146c51a206a51daaec0820c06ab71d58ee69f849c33b7853e1c189c1aaccf7693c631f297a31daabc90a45b6aab8a59f7e101a0ddaa9cbb20aa6aa33b68f623cb6a9f0fa87660066a9b35d83eda35ce663d549c7a3589ca2718a4e2086a9712a8bfa47662ff23788621fc4b2b2978b293e7c99e3e78449256cd5623f8959871ca021869e497cec8aa8bf5e4b0f3830601f8a2916fdf3a16fa1c6170858e7925f3baa59f3a7de85a27c95f3b16485c67ce6a977729dd21659de9871c5be78e859e79e45bf17285be166a1c532ccd5632c461f1879ad9aa4cbaa17280460a85b2f0109b2e0256a8f2e682a1aa2c3160a841031df8101aa1cc2a054a471aa0ce5e06181f21c08ee214f971599cd0464488cd2242823a99c4bcf06381e6974811a080c202091449fa059cf62f38172075889a1276a7f05ca679463c93a4635e6779985b2166a1b1799de661609e4da9ec31a0cf9ff179fde7ea9e9dee1649f3da9ec5be1639e4d79fdf7e79f859a8726a77746886e89a4e4b1c18e49800c8ca8005b2f6cb826903cc96a03c6a73335aa0d8c9c3be0ec806a0c242571e78206916a3262899b720956a6f8a887ca8966a6b483913e91f6a6706391b98a8e16e816832a0c4a2a28f79f91a98c2c25dc6a5f02e9bc9a96ce2615b6a57063824604b82025ca6a5307c81861cc823da93cb8e2f9887235e8c1da92cc8a0066a47a919f3a87185a686b6a47a919f7a160a20da91c57e1639f599e9c7721d8a7a5951cb0607da545a90c64a0b0853e7fd5f370a39f3597cc70214f828e7c9490b44890462425acb19c9ac9949c77a39f8f7a294a525214e3f297c87b22144a5b2968b29a8fcc7a31c86f5a8eca6a3b161ab86a8e55a8dc05e10f82d1a8cc06a0da80c57d3defa7d3832a7ab6a2f77385a27d66a2b07d824da89ce5e1806a2332283e5a46ce22a468e55a87c98a2648e55a86c76a992490b243890a279a445a85ca220916a1319c972da83c74a0b0a051a82ceee3d26a072db8575a80c86e1fc69ff7949e621709dcda7ec68a9d767a71a28a6a065a49a4278e6e74d9c928e683a69e986393e1c97e3e169f72968f762c869bf3998f7292f692732383e9a07c25a54d670303e97fd93aca5a3dda4e995bc196310ce6e1a0a81d30ccc4230c9189940caca3dba981378cdfa37851ef29891ed91cca3295b4e7728ca9bd38cce7638c49a728d89a5188c62212986d691c83e5734dd0673464e73daa7012bccaf2939488328d8881937ce7e940503fa65903d800cf6a800644b3998f7aa49560b27ea449338cce2582479b1e6a4dda7ccc1636b4e4b2b28a3239269ef00c8175a7ae49e0ef69e72f08e55a78cef23bda49e8d38e6a3b269df3c385ae3c669db3b68f19a75cc4e0ef69d3265899215c66733ce89e699c69cfa7399ee3db99e9a73cf6a3d999e5875cce25818f6e5824ce33da8f665804b3319491c11e2cc4a22d42ef1e282ee2cc40d387588e9007c0d2338801d922c95292269cb3bb81fe2c086f607a916a282a4dd951c98e95169c724f98bda70caca14169bf2b089a1a60cede327a9810bbc2ee13769bb43b9199a6dce7e1de8f55a6cc842464479320da991145c5161e469af33384d51bbc6ee08f68c72b1a8c5924c28e7d749ff27fa49139ece7a3d35ab707f9ab5a6ac03e2e882a1675d9c690999d5a69d0e240d4dab81c8da9a68c3269e5699f8d6971998dc53298d699b54180da54769970a182821ba699303f8d1a464698f01d8305a62cbc62f089bd69cc93e69c69871de87e9a5cc70ea5c69831c28f19a4fcad2a4f697f483913e47f4da34748da1a5ec06200d4a872a190c1a5dccaa3269855a5ccc9e3c464c324ca4c1a5bc3928e96933a4ca359a5ac97a384694fa538abda59e9663448d1665769676a58d2e65c69633248e09a57dcf61fda4e1a56c83625a92a9) (ReplayFast.packedGroup 6 0x96953d002eb321a2800aad2d5623d9955d002eb32002a71eacc800aa27cf66ac6400bacc868a6eaab4a3d9955e3d986766168f661a18072060a89e0029099a27c646470980d002c6863d98f6a638800a4de86763f982fa4df85369a798cea2791be60d689f01c8086022a89e6246b4b6ea86761a2868601c864661793864e09812558983a0b0ab4a61f872e14f85f64248c2a9a798d246a98e9ad2cf5e1da98ea3db98e6ad0c5369906b3f616873661e6b3319d8f5e61498deacc872a1d2873640a98726368f6263585229906b3363698deacc9656ad0ab3dad1c7269fd6b434db936aa866b3f19d98521a2955606098de397982e4db936a191987214f85fe4248c2a46aa69e6315fff980a4127ff6b3b1dfa649accc676614868a5558182397982e1a180721918f5e1d398da3b68f62635ab3261cab3714f81f21c19715accd556191a80b1d387263b68182397ab32631a7f640a8b3247892223cf8cce33a98b64db936a99e816e25ca4baa026b3306091aa44e8726423a7f6ac86b2f07c97135c485f5302c2fe6b48c0a3d54253094824e2898aba97366530bfa7ba2d9a651acac53eac9c72e7ff67f7148a7f5ac8d1c240a6b1f54f8186539571f14f971dac6c25a5976aaf597825a5576973635825a59668a3055a76f96b91a974fe76e24f9d3d9dbd88a24d98819d9d5629c7c25a59865d39c78cc5951c05621b809697a8c253f4cfd240c46cb31b86c915acc6e15a645b5658caa56a5f8b7e28e7e125a8ed911cd7a21c835e309642b125a791903cbe6307a76672c63671a48579112c04a112631f0c78be6017a76d8bcc4960c0571b208971a8f45d2b070959d687cbe63ea59d73af8e6e39885715cae9ba309572302e8905507cfe600d53e720c93e54fdcf8a1fa53ef19c8e7e18f490729a8905076c782a2840630768b3a018940a500a4ad4f9ccea90a518f063a2f1269eaae91f4063018818e46389a64f7518f0188b3a46393e292b518f06389a71a2972d018cb3a12780624fc93ee92b49071a381e5018e3f2241878601841673999d29018ca6a2ce8166063a3621a281e60188222269972a41ccf665074c4392f8c4e14b8e6a0aa8963206a325241cb3a05c8962054818e8d880ce8fc872a9c6916e44890462418a7e46e877e31099ee9cf9909310d1a2675a4a29cf98ed297ce663dcaab63af49632b08961295c56e2db8e2e97149a7505941a3fe49632b299d1214cae205c8a56214449f063a865076c1da505941a41c41db2b7a366aaca4f2258941e076849e4fd496325889a51b0c1f62c1898e95186c29ff49a7063a36229781e6046a31d258e31e93c8a5e0638b063a4a8365c841db93c8f5e8c78a5e063a362033a3f21ca940e31093d2258815204681d9258ce5e928921e30a89624fb918e4f9496325893e626993dd686e71a33a916e4489046683e4462405a0b399a459681c2aaa8e8c12a5c59f714787e9648c68a29aa5d15acc7821a28a6a34a55bb3938e5212848d332088d1127e8163a7849d510eb1a56e943e5ac8cca0969a0d50fd92250f944299259231e19a1e3329a0e686943e3f994423329a0e1da877e1e19a1e68199f63b899221caa51e68280fa903651f2b189369475a1b3d99a19ac6d43e510ab171a290d329aa486029972a3fe818a434648792181e558cc73e33a8ee23cf48bf29888bd587d61e1ce873e58c561f58787525e76b0f0a1827e18b6aff3da8f625f56a032e5aa011e7c2063bb879e1bd6af72cf82d53eacfaa0b469738d089fe0548086303429f14d829da4bd68e2019699966c99215d655b1cc89c18cfd6a25b1853e5ac6307064806d601c27e0a084d55dae33e24488d15bad76a5ba8cda5bf576b33a8cd65b950773358cea62e502b3329805385cc5a39b8e153c4cf128c1a26e353a2713c4e2768a08d7a8a34e2b04382450e9c3a6967a59a81e43a77bf9f720ff9ed504fd80665d813e1c3990104fd07604f993a1d883a65d2976a64743a704f993a1d8991e1db997a38a8e361ca852e65c99763d8a4a24878dd6a5c990104fc52a04f991e1de997a0e999763d8ab150e9d806ac3974a04f991e1f1a7a655e87b61efa212195990104fd9760e9997a3b88e5e38a8e361ca813e14b980665c870a3278f629568f1104fc13e55e83a665e87b61f187be5d2865214d99723d8a92e884413f0e985da1a487ae38a87be06390d28e699020e9997a1ed87c61ef870614fa19a872864a3d8974a14b9971045c18e079a5d2045813d0e9d976a4b8edeabf957a39987beac687b64ee93b640a99660e9974a5dac64a64043a72b487be1f1a75e38a8e3614baaf60e9980665c994a0758c9e28d81525da8f1dabfeafeac6d976a4b907741dab1714d9971aafcdcaaad692f1c1990141dce2a1ed87c61ef872a139aabe35299766018c9e8818bc2a4b502b295817241d9029ac4c76a1dd8579ac0c3460cb9eb1a7fcf6265d692f65c997632e8f6231c8c6e92a997946de9fe46da92d883c5c27c84e2b)) (q (ReplayFast.packedGroup 6 0x1b2c87e01c86e240a800a3d7982e23098721b287e21de98520bf986d1b2c87e23080721b8902a43a98d613c983261c8906555982e195936e4da800a3d787b6a3586ca9929656628873a326a21960cd82e01c890655586561b8902a0028f5e1fa877a61482fe89250eb21fa3822308072241955660b86561b8902a0028f5e14d87ea1de98520bf981a0b08ea27ab8d1f80583427f5487f1b8800a3d7852a21f87ea1de896121fc8c261c8ede14a890655586e240a936e4da8e660028f5e3048ea22ed8c4e3159012462a4de635988a1ca878692a98525958d4207c87ee34786fe021982e07c8186291864e14f97161ab89e642e90c244191e21b3887e17daa52366845681d4d1f5958f5e4da936e937852a0029bca6148186333936e4da918a40a8b02155a4620c2812e020892e28a8ff62648d1d241c00a3d790ea4da936e399aa3a9d78bb660c8c364629eb602eaa5e91889057adc52a60c59f728d89a960cd0ea3d7800a399a75e4da936ea8e8bb6404877a2308a6a1b89819609eb02723581b01c985261c902a0028f5e60baa5a52ec5da0b0864a14f9eb67fd50eb1b88f6e230981a43a93724cba9be01c802e09f82860028f5e8c893369b994ba4cf581b0028221449c00a60698165fb984a610984e036883224f890e9caaa86449581b00298265fc986a60698620b0864a24fa011609c00a2c581f206196b25fa98263fd981d5acc53e192a1a143ac00a4345013399a8d694b8f4d3b4ce66aada75d348ce665ac46e30028f5e076c78267d416714881d9002e3b60028e663d781661a287823d38aba1b8955e8f0a74259746e30028f5e39981661e08f4e2aea8d634886761aaa66e912868a1b8a3b63b4ab6a3db985214fa742595a5c21cc87ca8458d86364a1d243aa1cd3b4d55a6eaa9711b8e3b60028e663d781661aa987261e8f6e91298750f5dfda75f845681e4167002a4ea19d800a1a180723d781660f58a6a91b8a5e1b8a7d9297d83260b46e329aa46e23086461b8954254f94e63b7872e14f87060b0ab2d1b8c8c229486461b8985261c98c60b0872e14f91aa3b485f51b8ca5291bab5238e8a6228b825a404808a59143d72948a6228b800a1a180723d7902a6039f825fd980202297ea38e9011059c3d60028e661a180721918f5e7ad81664cc902a4cb980e60297ee1a288c254d97f25fa8a5e1b8a5ce09696351b8cd065fa95364cb93323998b022a58aba3b987563af8e361b898028dca76d297c70614f88c292aa8d6aad8a5e3b987b21efa38215b91869bba1b97adcb026b4a912615caaa92a41670028e663d7a86e059800a1a180721a287b21e1985661498da61c982e61bc2c24615857a1c868601c82c261595420969641615eaae4619833ad39539461c53e1c19ffa15ba41a8dd8e2677d9eb2172a041059c3d6002868601c8f5ea359a0a3509a0a99b816660b9852aca9871059da0a99b868a3998f4e3b98aba2a5a8d62c091864d2934661d95426068d061d590de0598a421b88bd238d986e4048536a405187682a66e461983261591be60587067fea1b6114a099615dcf29bc985573cc2c21cb9fc61a7a02960cda0a99b8e663d38ee6a3587ca8cda6e673c82c214f872e4ce98327f7875643781668128bd20d09eb573cda0a99b868a3998f4e3b98aba2a5a8d62c09cf18cdda0a99b868a3998f4e3b98aba2a5a8d62c09fbe46f9cf3510953e60593423418756437816629086e22f48e366138f32021901146fc2c2ac95187616ab2a60d43d70028b021a180722308676ad984f2ada83d62aa8ee6a88856e4618eaaa449cf28cd87ca46f8f6e616987aacac2c2aca6337ad9800a0f58ee6230aa222c08aaa19d86864618eaaa449cf215b8abaadca336043824d8cdeb6a19d800a230868a8cd98526369872970965573cc7b21efab71461c67600288c20f58ee615baa222aaab6aad9868a2c086863d79186a3587b21efab72a4482fa294a38e8e985bd461d18619d800a23083d63b9856e3ba8a96adaab66399868601c8f5e6b48f46adb8ebe2fb8a9a2ef8bba26fab763db985a61e82c21cb9cf1addd85263198da61c82c238e872e8156b6f19d800a230856eada868601c84f21a28f5e91ba33661491be636987259587ca97063373dbaaad461d36a3db93790f5eb66352867600288c2399868601c8f5e92a8f4ead58d421ec87beadc8b522d889922db82b634e91860f5a41200881468cda7563ae8f318cdcebe8cd8c59461c686adc8b520adab6a01c84f219d800a230868a4618e363a98e4e3cca4fa021ab76614ab6e61c6b770028f5e3db955e40498cdadceb6a1a1807213c867600288c215b91be3db985a61eab6f0b09fd1adad82e3db9835ad9d02a3db980d7f4dfba7f6869e7f46b63265898a2aba845ad7c4c26b46b5b48f825a4a46b571859ad1ad4c25a5946b4f096963946fc8c219d856e61c985214f82c27f450130558e66191825a91c914a3e991be072817a404867658f400b3d78fe20026b33) (ReplayFast.packedGroup 6 0x60e8f6660d451b1b281caad2955261b97166f2851a01c985e60482c21958a420028f5e2c58ff63f9872a1da82fa61fa01214f897a25c85f67fd9896630909aa96808a20c910a9135bcb468a71d5c5d716ad2586f1b281caad2971661b5ac31dc87e961bc6ca072ab4a5548f6661b8c4a6b091a2ac65ac30728f6660386caad28072624808a4de937e195800a616a7be0b09c8a8e8ab1961bcf66ad2955201c8656290800a3d782aa38da3825c5980e61b98ce2b0815626a825a44e965e42391a26169abb0608b3161bcf6660380720028f5e2628a523b38a1639b985aa4482c28059eae0d085367f557173d7800a6068519554eb4a554971661fa71e63a8f5e0028d2638d8c4e14b91a2606985e60c864e294a8a263457173d7800a3498e36313852e2908f6661e851a3b891a2606a20a616ab3e60c86fe0608e5e193853e29485fe5c598ce4248a7691e55533d78726882451ba27a71d072c6ca0028f5e63798da5558eda3d898d6554965605f81ca01c8d26313982e61b862a14698726149a4207c870614f8e5e193971561bd55259586ca637902a1d48f5e00298da3d898d607280723498e36313852e555817e3b6983229498c68828ad246a86fe1c9913a2cd98723fa920607c823e3c780da32498b625c8e1160ccece39b8e6a258462b1c9a53d072d55660b8656554965605f98da1b298de3d898d63b6800a3d781ca14887ee1fa86fe1c9872a1dc987261481f214f8e5e5c541cb60b9556554965605f98da1b298de3d898d640a862a93e81ca631462b55496561b298de40a8752555982e195830e6368f62635936e4da800a3d78a5260c9bca6b084923b3a3823938e5230b8b8661b9aba1d8a8d218a5abb6f39cc673b462b262830e7ad862a0c0800e0209aba28a5eb70c39c2673185366c05c2773a87b67095cc726291f1709dcc67228312718586f40a86560c396561b298de3d898d60028f5e614a7be61b5ac31b28a52262902a195830e59598da6378f62635800a3d78a1639b9ac16f2c6ca294898a40a86560c3965663698de3d898d60028f5e236a5562859ac3614a91261be80a1eba5a960cc00a3d78086022988a2368c4a25ea4d9072c65646a815644e914a4238fa647081ca614808a9559889554d8da1b298de3d898d6555800a3d791a26069832554807160cc6ca63791a26148f5e00298da3d898d6606902a1d28e5e0608eda14b8d2688286fe1c9982ea969872193853e17fa10e42491e242d92221a984363cf581b148877e1fa555360b9852194830e1b298de39781822c198da3b6800a40a874a0b08b3242491e242d8c2a48891aa3cf98c62628a52554a91261ca5aa1c1853e46186a61ed84367f555531b2876a08198da6378f62635800a3d7878e6b087ea09398523b3852e148a3be193807296a902952ec74a1cd97f1449c57618d4ff714d87e9311c25a5544a2f95298e51b2c6ca28b937a4df800a3d78e66311965e1e1a46e9484c474de937e002825a434955d28bc6ca6364907010aa011b8c7861f846cb0028f5e39986ca3db86e22418a2e311a5ce1e1a8d63728bee4dc93764628bb691b8fa1311d2924a5aabe5964a2f399800a3d78ece91b853659649071b886ca241825a3db853655646e31b288c22b28e66241800a3d786e20aa8ece38d8a2e2988a5291b87ee1fa86fe1ca877a311825a5509546554953e3b781f254e853e1ab90ba2cd89a22019549311d4e6590963e594981a58e46e31b28f6e39989061b8800a3d78c463a88ff660c912661b94ba009827e0a093724cb92922368c4e1e1934e0319c2a01c54bb2ed8ea2230800a3d790121e19636596964258f8c4e1d5807258e8e2652e586f2308e662c0800a3d7802a4dd93324a5a8360f888da313878669e935203180720229c2560cc00a3d7a985449c6ca1b88906311825a3fd50eb00a803206ba8353fdcbb638d88c23db8e660028f5e490923e5568756404aab6abc88da3138e4e389a87e1ca87863339ad234480728e091265394c471b288c23db89061b8800a3d78fa2298a46e1fa872a1de8c4643a924248f953655094e6ac79546aad81f23338d12553893e3fd50eb1b886ca0028f5e24187ea1de8f6e3e8a46e3118c4e9ef807209696364a4929658faaf219482c29b34c47a5c95591b2ce66241800a3d7936a4db95561b284920aa98c643a8c4630d88c29379872614982e38e981b05591aa193a5ad43ac00a3d786ca3e88a626228e6674982aa24195561b8902a01c808a60698d613c88c291b9872595873a43a9832195982d60cc0721b8800a60c8bfa0bf83021de806a73b58331b8902a00298320b098521de863d60ce0228038f021eda00943ac07240a800a3d787ea1de98529ef90e9606c0720028f5e1b282aa24195561b8902a4db936aaad8c3a30b8db293798526b486520b0a01a3bfa02143ac2c21949fd530cca523b3487f3998a6230c8ecd1b2d36e4da8e661b8800a3d786ca2d28b623958a523b38c362fbaa0a9499819))) (q (q (ReplayFast.packedGroup 6 0x3164827063a5d6176868a29a81e69ea972ea999f561b2a80e01ca3a620981172d58b5a2f381168da971644e8a2e6374827063868a5cbaa667d58a6a975a80e176a41a2098f8e44e98de4e0938661f8a2e60e8bce5ac513b063972e39794ba3b6937a4db937644e93514dec18e5cb8e5e92b8eda4da93724d3913b2b2a4e5209c68a063972e7d5a9fa0aa8e622099cf6395512b0eba54e0ef510b0639721426ccd2aba508b2db8d4541ec736276507714c8c4e38449db39789da74e4c0f1d2a8c52fdd22644ba4c12cdc31684c49ff6ad803526ade7e60847ab39b8c4e19f8ecd1b2c7aa61686ca468965d1b2c6ca26a955d1eac6ca55787aa59789ab09689a9276e56a23347ab1ea89ab33298d91eac00a07da74260387aa63a8786980983626a88c261e49ab17686921cba41214f8f7a87747ab07da74260386ca557800a397874a1ea987a74e92224789836233c18214f90791eac1f69d0980e002876a98498aa03ea8c662f46cb4df937aac5462b92b9f55175ca524b6451b0639ccd072d10e23b418b1ea9d1d05ac8f641d8cda639400b8ed8009029ce62a8e400b303807214680a663686ca6378f626358eda0728a6a0028f5e276816aa8e9c923968e628d089fe614a7b260ba2ee192818a595874e073987218aa0227ab859e7fd41cf061ab35062c6ca072800a3d7816aa8e8e628d08a6a724a2ee029982e6148c0e01c851a63698de3d898d6a03981a61caa4240a416b1b280a663781ca05a909e6149f5606396561d38e5e276800a075a7b2062817a303807214698da3d898d63b68f5e60ba476192a74648481ce5c79872175862b0b0862a40a45d77ab859a7fd41cf7739df279583121ed9e2105ac6ca2768e8638d80a663698de3d898d6312988a30380721468f5e00281ca29a9c8a054881a2fd87ee1fa9b021bf872a60b8c426148e5e192816a0799c2605e81ce175817263145d72b499f5073c64a44e914a423908a175aa2505acc3aa8781523a18e36312988a6368eda4db936a29a81ce8c18a2a212897205a8e4e6318ad228d89aa44e8b3641192063cf8f1e333a96105ac9722e18e562338cfe05aa4ba2484c43065863a1d8a3992fdc6ca02998da6378f62635881a3a18c0e01c851a3d7800a0728522554902a614982e95d8bf5276cc0e01c851a02998da1b298de3d898d6072800a3d7a9fa74d82aa398a342614881a8bb89da148902a60b8bf70b0864a96a9eae7fd87b6163a009276c1ca00286ca3d7a9fa8d081520aa8e360299d366148e623968c0e01c98da6378f626358eda1fa872a60b864a2fd8e522f098c63808ad23338f3e487922241f8c2a478a56626a98722768766ac84c0f14680a663686ca6378f62635800a3d7852e3498c4e20683b1146c0a663686ca6378f6263581ca0028f5e146852e92f8d263138e6e398a4c61fa8c421308e022f08bf705c8e55146cf5e00286ca0728a6a02998da6378f626359c8a146887b06581e6ab1a7ad146c51a3d7800a1b281ca29a80a663698de3d898d67229891146cf5e00286ca0728a6a02998da6378f626359c8a2fd40a71b281ca29a800a3d7909a14698ea303910a722887a0298bf7a7e9d36289830601a81e5029c0a621e8f5e0028a6a7228bf644a9ac2624c3066b68192079512b3d7800a29a9c8a0bfa7ae9344bf71488df674d82fd21ec53662480a624b98aa21e800a3d79a06a0598cd21ec97262f88320028f5e1fa98aa4df937a29a8bce59787ee24b8a3e38d8bf63048dc6638980e33aa4c244a910621e88022019cf663358e320c872a1bf892e1d9987a3b881f263881d6021811a74c84d643f83c2a1e58e3054a2b605c98cd2fdcaea0028f5ea7e9d36396a3426168152061817263389868c48bf5029cf5e0028a6a722989201c85362c587ea63880a68e09715722ce6a30b8ecd029c0a69269bcb1dca7ad029c2fe0c184be029812d638cf5e002937a4df8a6aa8e82aa7249d062878e6227f8c3a2e185ea6b6a442a71971561bce6a39888815c5d71684ba0120c49f495c5d7167c283227ae57170c5833a7f85553065a7a618f510b146937a4df86ca426800a3d788da3128e6a39882aa4428536220510b1b2897a4264c0f07286ca426800a29a8f5e2c4451b1b2909a0728a6a0028f5e1468b1392f8a269294883384a51a383451b1b28f6642681ca3d7851a9559d366258c12220894a62b48839559896427a49a054817202198d230398ad146c0721b28f662b2909a072800a3d7985e1468e362c588820548172634983a2c489aa192914a14d908a1fba5661c9987d220c6ca0728f664e08aca4268a6a0028f5e8d081d62368ece0219896304a95e62b8882634451b072800a3d7aa3a8d086ca4268f6601c851a1b281ca0028f5ea8e8e62617817218a98d260ea2ee61f8e3a192853e86b451b1b28f66072800a3d782aa6178072604a7be0b08172634983a38e864a80841cb1b281ca146909b4268f663db98e5426d8ea3da98e1146c6ca072851a) (ReplayFast.packedGroup 6 0xe4a3811b0cacaa9aa535072caee232915e07245d31a29a05173ce3a91c413b3759cb5046c76a1dd877e1e1872a173811a1b08cca64793b664e93ba65e813e39785d23e29902233909230a91aa6598a529a7813a313983234945d31e1877e1738cca65e876a64e877664786c2046872a65c8f6217446c3173877e3329975174c9da640411b1df811a1738cca55e45cf046876a1df87861ca86c217385d255b95863d9913a54d45d31e1877e1da811a1b085ce41f99422f3910a3d78f6e660908a1ec813a0028c4e34985d22949831442c7861df907e17386c21da9942643864e3f9870614f8ede4f393ca2908776a4f996e294a69e99687ba86ca41aa9692d941fca421df86c21ca85ce2b28e5e3d98eda928921648a892e44f907e4e2938e2f3a63e63fa8b263e507f1b085ce3d9872a928922a44f8e5e3b68a422b2921624b877e1da89da4e7939a2f3a63e64ba8b264c45cf046877e560877e64287861df99861df876a1b085ce1ca89da64f45cf173907e422cf5e1fb868604e86c141fcbce1b045cf1b081821df86fe1ec87b6642864e3d786c21da87761df87861ca993e661853e3978f6a17f997e002813a4248d2641f90b638daa5a1a985ce0fda10d2f3c52a04e46c31dd877e1e1992a1b08f6664946c304687761df956a290876a6448bce64597ee1b0875a96c4bcf1dd877e64946c34e59392a2c908a646411b063811a1a29f56088a4ad046c77e4e2876a4e687764e48286063910a1a28a6a4b886c25ac81e6046a3611b0c18e5cb877e1278bce1b0994a6578e2b24c99551b0c49e063972e1df86c214d8e2a65189466534e2b255893e65846c3063877e5cb849e1b08e2a24baa56042a31938ad3a224f93ad2f3c92e8da46c34e9893e4ec462b71983267ac413b1da877e045862a04e828609e92e24e686c297c93891b0c27a0a187b27cd938918ac77e1e181162d592e60ad862a08986c1209da52797462b1df876a4e780322deab1297c938d04ec13a063862904ec8261df876a64f8826176877e3f982fa045a3a604e87b21ed95826429752193828e7ab9efa0c9a3a2718413b8e988263f981f61df81168db813a560990a5d4996a1c0828e0559dd104ec1f68e98826176877e1da8116906813a0f8990a1c0853e7c9a09a0fd8e2a84448273f9876a1df87861ca81161768b062f387ba1ec87b68e9918620991be561990e5d585d2193853e0a3898a2b89f22656856e32a8b528f99f5146fc5da0be8f623d98cca55e974a65c9902194828e7be9f4e7ab832631280c671851874618e5e902922247891be5599506192a49146fce5e06091be5cd86527d786020c4aac146fc64e2769f5e0a3973d461d58664397560a3864e7d74bcf3f981f61da877e1e1872a045a36e2f391861749941461ce5e902921e30a913a55b993646a98f144ece5e902921e375a5b255d89da63e4bcf209870a1748f66332990255e9966655974a0a3864e28e815638ea6d9174d96e561990e2b48a3a0558e3a19385d1209d9423d98cca64e416b28c9215045c00a045816a209872a1e1877e1da981254d8bce5fc508b40ea865209c16a20985da0f693329924db795c83ea2db85710f6cb0603da37a9d0a5d614783da2ab8a022899e4a2d78c0600684d92f3c9da5fa43db03da37a14783da133416b209811601c85da1098bce994816a4718f7a0b0918680387d67f784f21f3a6021098db644e908a75984320f89fc5422c2c210985da03e83e27f19cf210d91be814857a2d8908936de00e1f59fde1f3a02a109800a0819abe1b2a57214ea3f617da0564788f0a488a04e928aa3e63983ea36d9fc610da051471c16a2f388261d28f7a4e1a64905ac0722f385da209842699482c2002a05a1cb874a471987e98480fa6308726989853605a8d3e81a51c7979934a9924bcf01c81161ca87861da913a2f39187194864a54e513b002954261f81822cc91e2488a4a21b24bcf1e18bce1b2876a01c82c2109800a176913a461a0263e287c6a4798e5461c5da1ec918660e513b3f982f92f3c72a01c82c2045800a3979d3a48891e217d860214f818254e482701c811648f865209f828600285da44e8bce147932e0b0882680982061da87ca95c4bcf01c811644e923e194828209f85da2f38a2647188260b0932e03d877e13351c709f8072002a37a917876a989932e4e087ea1bf874aa9b513b2dd827e2da8f8a3de93724e0913a8de876a4cb8d36a9c513b48f8182002934674e92226ea91e22cc932d2f3c28209f828600285da6afa5d64d1932e1cb82c22098f8a4dc84f2ab09fd1209c27e0a1800a9b9a005045c07200285da063a5d604585361a28a6a7d58f8a079a7aa209913a92b827a2f3932d44ec0720028b564cc82b62f3c2c27b18a2f0ce9ff1209c072002a026850832a0c4a23e8f79f5d045c18e2c1868a29a81162d28b622d98b6a39a992247189963958bf23b24117063a5d6176868a29a81e69ea972ea999f561b2a80e01c88269ec8116)) (q (ReplayFast.packedGroup 6 0x85883fe8a547df298868694246e3468943d1a7ca328cc42130c292b9069cb722d987eaa29851e34e413b04e91be33281a64a194d208494de2dc8b564e18cc65288caa1a48b7a00c8576508869e51491a209692d51a7c64e14fa1a5084c6922dc8b7a00c8b5619d868615e94524ca82b6508853e006938697c87ca06bccc69ad41a72dc869233291be06983e63de8b662d5802a084869e19d86860c282b606b8536452a6f203187861f7469f2dc8b563318e663de8b0246f8cca2de80321fb86e21f885361de90e64d690ea298947e260a0f689c869e87842132dc8b56331869233291be06983e62de80322d9802a15d85ea06b85364528212a2986761a1830a03188ce22b92524e393e270a92f122bc68619d88ae1f748cf00a80c62d9830a495939650a9c2a4be48af14fa6b604547df3998b0243a8eba3cc923a4a3825a4c542133998b022de80322d587861de87b243a8a5205d8e5608486332b9a6a2162859ea8b42134a89252096940906bcb722d58cc63998f7a2c087f62de80322e08b6634e935aa6d8f561e190ea2948a6205d8e5651f89828b591ce2a694bd069ce663de8b021fd80322d98b5600aa44a1e0851e6eaa74e1fa86761a1935a17a81ae43a83069d5a6ae2948a623ae817651f89823cc91ce4c3413b088803200a813a084863206987de22b929a4a9851e19d87eaa068f8a2b292ca80092b522bdbaa46893951f7c03200a811a4a687724a941a704e821206986321cd8e5e2908ee246f8cca0888b722de8b822d98b5622b88ce6ea93be2a687de2768aca50648cf2dc8b7a2e08b662d592ca1f78aca31048af1cd8e5e3b8803200a88ae4ad89362b192163d9a81922bcf8a1cd811a6ea8ff61a193c60458f6644e47df2a6a62918cc21204e8cca4b19baa4ee42130698cca08486320968e5e05f87423b894ce502864eacd4633332825a50e421319d8742069813a33286922de80322d5825a4eea85a147877253387ea4db85ea15d940a3e29c9a5258caa694821a7a041a704e8f2646f8b722d9924a14781a634c8f8a6ea9232084925611ec6766b041a746f924a06992560849baa48c421346f8cca49c8ee208881f24a08aca3d9970a487922a44f92662bb88ca273a8b1069c51e46f822219d87720698cd24fd9279069d1be1e892321d0877219d851e46f8cca49c908a1dc8ee23cda2b24878f8a375928249ea502490413b3c991be33282222dc8b661098cea351813a49c87de2c188ae033821219d81a64df91863e98a623d7926e498893e269421333a873e1a48b7a00c857a4958e5e58c922618c82122dc869210983e611ea0aa0b085e248e868682f48af2dc869210983e62de80329c3857a495821282a853e49447df2d98b721098d461a483e646f822200a923204180da75e82130f1924104ecf262d98b721098d461a4822233a873e46f8cca00a88ae041813a2dc84260f98b6600a830a1eb9dae814845683a413b33a8b721a484260f9867604e81be764a0be115843280787de84e413b33a88ae2dc869210983e604e9e1675283c6036929504ec8aea7b8cea3c986922dc8b7a3be813a4b194ce0369ae2084940a1c19da504ec73e3b887f60968c422b28f669a1a73e4a88e3604e921d22bd1a222b81824b948af1cf8ee24b98e5e58c922248a91e244f88ce2cc940a290941a2b28f661fd87fa947a71a48594764c1892e2988c5622b52e750e873e3b8944a3d9a51e50b52bb7619d921789d6d49aea4649aa20eac1526ba9185aeac142131ff898e0849829273c9ce45551c73dea8d52c4cf8a3fd467b29a867a2c49441310c03200aa81921ecf8a1a28a6a39b909e21e8c427244b133e2868a29a8b11452c97a78d4fa72948e6ea0d4ae79a8a7e6161859a7d647df2d9802a1478ae5088cfa650c86761f7914a088a9ed452cfa650c914a4279269452cb562de87de39594a64fc94b238e815645285ea77a514b3e9943219d87de52993f252c8e3a2d58b7a39581567988032169a6a679e872615d4fa74fc87de5298b7a00c8b662d5802a17691be49a81760558a3a19394b23958e3a46a9e6245286863e9930a0c182b69209dfa0c69de91b8cf7a1b851872d9802a39b81a61dd87a218f87ea2b9c52a0c047df1fd9cf600c8b7a46185722b994aa1fd87de517937a49aa68609692ba1daa43e40b51871fd9cf62948e6e4d492ba2b992e51f7cae652a93f252c8a521f794b64718f664ae918650c937f39b9351461c7f61cd89da73d92691f7c0322de869215d93f252c87064de8ae652a8a522dc8b822d98b562c08f7a399a8361f7943214fa1ca4df8a9a4ae94ae1e1918686d872e4ec537f1fd803200a822e73d81ad1f7ce663de8b722de8b6619d877aa6d87de3b39f8a3728d394dec7f62b8a5614d4cb06069a8354b9d2e652a5333054909d4b9c25a49a51c7096926a46fc68a08851873d9a44a52d510b31ea751424dd8a756834670d508b3d787e941fe0ba1a8a1a52e4cbb6385444b2e4886e1124bcf) (ReplayFast.packedGroup 6 0xabcaab6aaf8d120bf973663d98fe24f97167f8a12e9ec832e057419334a87824e2938e29a868a9448e363de8e66abea8022c08da23d28aaa3b58ee621f918a6428e5663d8bf22b28f6e47f819245c8dd63c586fe9964da334a87823688f6e6424da3a008cce34a8e661e0877a63b8b2a23098f2304990a5faa5023278da24824d2b3de8e66abeaa66a0088c21a28a6a3d3a8d62a59d2e371a55e34b813a34a828609fab0e4f594024a793d250394161cc8f6e889a05a178a1dd371d38e4e290112cac4e63de868a1fb87824e2938e23098f229a868a9448e36a008f7a1bf8b2a3d2aab62a5887e6429906a7d98f66408f6e2b2a97e9934b2b1e084e63deaafaa00868a1768f4638c990631388da371a4caad7973663d8b2a63f990224f82b65c54e333d1878238c973613d97e938cca6a1a28f7a139a4a6918aa5d34ecbfa0e19bca6b64d1f2d28b6239a8c3630ccc323954cb73e290412e9cef238c4b432b8a3d109acbae93d82692cdc06a90a4a7f04687ad29ee7d699aa4ed131c4c69d843d310c80ca0f44a7316685a27ed49e703d83e1274cba63e749a727489a67d383220cc9f0d274c9d2347833a0d29fe5274deae7aa83567af49a70c4831e2cd490f17c9f21242cb062af8a0e09249032db8b4e39547972e8a2e9146c51aa92a39e2c181f68c08a0e0898abd146c77e0f844ff13fa0621139d6913fc44210f9db1132deaa7c5847275444bb06f85de562424f12e8d4108dc4fe3a082cd088c76a03ea611084ca1e22f41a7263a7fd05ed1422898ec104eccca05e813a51881a623094d1069c17a06992c604e94622dc8b662d58f2608d8726093851a5318d3208482229cd949632d8676326943a1d3a2a5088c2122dc8f262d9851a34c824e05e81a64b1822200a93ba04180da13242132de8b822d58b722d9817a14694c62a68f2634c824e06992c604e9462088802a1d987624ee81060369dbe1f08211146c24e05e813a51887263c981a64b182222dc8b6600a8f8a14687661d893ba0418d4650e830a0369d6e0b0a20a4c5451b05e8f8a04eab4251844cb1d49dad093c17a04e94621c982223348cea53193ba3e2a7f5084cb7a00c8b6600a943a15c821108dc17a53341a705e813a0888b722d9802a3329462081a80e1da88c2428a74249c94d250e93ba351830a33a874aa8393161a1a21e193940905ec236240817a069820608888ca2c28b722de8b822d98b56132851a5368a9aa03876a9d0824e4a193ce0338a429cea48e9a4451b8de8d39132c76a14d8f8a99041a704e802a51c918e49787863dea8d6069825298886761a180f615593024e7a68e452853651580c670a417b08d890205e822204e84ca24d851a9fc8f2d146cb062638b663338cd233a94664e7811a14d8f8a03da5d660684de289868687144cb3d9946d05ecf2608d8902088817a14684ca1e38f55146cf6633aa37a4f144cb1768f662de8b822d58b0a2dc8b662a68f5e3c9802a8de8d460c293c61daaa0e53593221a18ff505ec9362b188ca132890a397a8c239784ca24389362b18aee334817a29081822c6921645b8a7a45388328de89a505ec4ca243851a28f883224d8ac62bb8b1a485916e45d8a7a448a4b245480ce05ea8062d08796492451b274851a49e914a49849d349293be72193a5242c90e1e3a37a4e544cb1ca890e24d8ac68dea612132924a0338a422c6916e448890a92c8cd2269d08a4e9490f24d8ac633a8f2e3b6890ea319a1a1ca874a98480ce242916e521a8b22988a424df84ca495490f24d8ac627589e62c6a48e725490304e822251689a61e3a37a50b8d3a4ea94a233a874a3978a722408f3a489922a44b913e2c689d2290890e49980cea014a733d9949d269c222251947a4529499240cb0a29c8aca269423708d890229f825a4944a7f08d890204e923a08d88c22408a7e09691be49e51871d987269cd4a7f24091860968a7d461c22244e825a4a0490304e82224ad92ae4b288c2461423704e8222452947a49b890208d92ae47392d633a929a3e2ab4508dc22204e914a51e926e240825a48c823614d8f8a19d87621fa423709691ce29f914a09692b24948cea08d525346f926508dca3e20c825a2bb8f8a4a892a645b912292c8236494ab464e552534118e5e3178a7a45349034529252473928e0968a7e24092b346f926129fd1be4a1490309692a24a9916e4489046242890208e8a7e3cd52a728fa69a9c5949d4a8cf664a0d1be4a0528f45292b64ac92d62b1a4c2448916e4a3a71949bc13a49b92514a3cf664b4526f2dc8b663e288c2ad18d45494d2ae48ec25a48cd1be49751cf3998f72a824f2f2b188ca9c1aaea3cb916e2758b19461d2d64b4913b2b188ca3b6a351439ce5e3349a0d422d14a4ef46ab39986a93e9c68a1fa4f575128f665144d3b3998d3a9a3914134ece663dca45d310c9163c64b330f189cd2b9d172a2c49db19ca321273c2c213a9fb9269d4ce527a51e53748cf833a0821039edd22be0de)))) (q (q (q (ReplayFast.packedGroup 6 0x479b963018b366ac803e0d1813e31b8b862e282a240590aa071866904fc0126d2811e6e58b366ac834600f851e0269b6e09d914a0a5901642a82460de813e9ef424702680126d2811e6e58b366ac803e0d19b6e45282760a5901643c90d642a9b8a26489966e082466de824a6e68f0a38f865e6d8424b262a8e9091c0126d2811e6e58b366ac803e09d83460269b6e452829640690f66e2886e2e79b7e0449ad60159b2d04fc5da1ae411f04f811e333851e02682760049b4a2ab8aaa28287c66dd8f5a1bd823a6b5a3be6e0834a14a822e587973504fc11e333851e0049b4a1918aa62818a0e27c9b9e04f8f2a6dd82460dea3be34e9ad624a9ab20798346071a99904fca0a19189f23b38cce0049b4a2a98a060dea3be24a83c9047ca062a98cce047813e14783760f2824a6ac834622997ce5d58ce633697e21798df26e048a704f83760f28cce2aa8a0a229424b04f83760f28cce147809a0049b4a2aa8a0a9eb8bfa6e0834a09288a71f18f59092db6e5f39756336824a5f843cb14780126d2864628289f20f2a7ae2fe8ecd0f2ccce2aa8a0a3d2851e6ac83465f3975633685365f8437709d80126d2830e0dd837a6ac9b8200f8b9a2f8aa8e407916622983ca6e748a70049b4a0dd9ab204f8cce1918aae2aa8aa62828a0e2a389f207981c61f18f5a24294fd1aec1c619645e72e682766ac803e9f2aa8d092cde64528071091c64628289f23b3413f33380126d286462a98a0628289f20929b761f1813e179892904fc24a6dd87c60049b4a1918aae2828a0e27c813e09185e78ef8ecd04fc24a6dd89f22a387c62c89b9e3c9851e0269b6e191813e33a96ea5b88b160029b7e37a914904fc9f22a387c62c89b9e282813e2c58f6a6df967a37d8ecd092ccce147809a6db8aae2aa8a0e1ca8f2a1bd9b9e09285e61cf86ba59c8cd259e8de645296351aecaa6281811f24a811e24645e73338aa6281966e33a8cd65af96c637e891915edab200f9b5a0ce82761799b8aa6a8412406857a3f0805202345e700f8276262a7d66de8bae0a8901642a866915ec33a191828a0a5901640390aa416865a13e85da1099129154c84e21b881e6de443b00f82760ce82964068fc20049b4a98c82ce6e584c66b542cf0158095026c21a6bb81be0868646a0a80126d282ce6ac821a6bb8276262959e10e8376542834a6e088a66de899e0269b9910ec2760049b4a0b39ab26d6833a54283860b58ff66e2841254e42cf0869aee09d86462628a0e27c80860d181c2078959e0b39b9aaa4899e4069b7a3f082d626291f6213809d0b5c64628289f23b242cf09d821a6bb81c20d180460049b4a3fd9b8aa6a901a3f082ce6b5805602342cf09f898e265807600d427716985b22cb9b6d026cbb6a87401319182be0b58012169858246288da6db86ba6d8401326285e600485e26d889921768579004c43a0269b7a013901a3f0900a3eba3960c580126ac805a0b282ce6b5843e6d6812a09d42cf6ac9b7a044827702588626df40130489b5a004843e15440130b382ca2cf801201782766b59b620a191512eacc6e8ea409b40791664068fc20c5898a3089b7e2ea9b8222991f66ac884e00f805a0718099308c98a2259b822078be62138c212eac98a9f59b8a2f98d7a3064b2f0869aed10ec316262843a2e28baaa879b990b5c98a0b585e72eb8ba26dea7d66e242d70b590264038a0a1918a0e0af863e4628316262843baa2829a01380466de9aee9f5914a0869b6d0b5ca0a1918a0e0af863e4629b761798316262843a3eb900a463a3fa0b59b822cbaa8a013803e6de88a66ac518f0c5898a000805aaa2aa8e6ac8bae6e088a66de518b160a9d26d8443b6dd85e60c5843a0b3a78e11a9ab2154c10a6b5443b1549b6e6dd85e6282864628382be18f83162ab8aaa2a98a8e2cf918a6d8827690180120b2843a1cf873a6d687d23d3890a5ad518b282864628382be18fa9d115ec99615c45536dd85e6282864628382be18f83162ab8aaa26489961bf85a61bd857a6d886961538552004aaf5454c98e265a979452c41a1009b89450c9f2a37512f0c69041422c21a00d821605350432faa782a698cf12a0ca3a2a04ff72f0aa1d3e7cb4a2d38d353d5c98aa244f4728d970d16bd1b616ba73277485b679e4f2f3cbab06a914f2f794926916bd1b69cc85a616b9de91b6c6de1b64b370dd8b353c5c11a8fc4717676828e5f4465f1978716176a3653bcca268714ed71ccaa8109ac04e09a4ec31daa641094c7860944e8306593ed39ac726ab74b9f2e7a2fd38fc59e38f4e33399aaf903cc0ae03c4dc73e2a2091a7cac61a748db26588d90f4c3fe0f44da3130ab5534ac3829f04cdf73581392fce7ee04e4b2b7ba81392bbc4aa4768b5e9d4401f337801d2b4c13a73442ef60182ed0bdeb0e0bd49df2bb89dd236ca0e978487f3d9a9c1145cad294d419302a8515057ce66a008f7a1a28a6a34a87821de938e4e298ee2caaab264081926418c4e72288da) (ReplayFast.packedGroup 6 0xdaa3a5489d226781a0c2168a095489d226786858682b522716e858a78051f717a8b52a4551db20689bd473c81a0aa51bf39b9d2618f51b70fd83fe7eb50174059f01462e5fa462518f1d0990d462ded20ff9f51454cf4a0ff9de5452cf6a51051271049a52209e8e22094697799869677b50f339b863d437ce26a3b50d71049e9d425ea4a2af50270d49f51408d0224099e22166a10d409c5b21609e1d408defa9cb9dc5405e166101a07d3ebcfae84a4fdf3f79f860fda0e53f7c3fe9824faf85a858a8454fab1019e293d6e55281d4f4b7849dfe1049dc13c8c6860ef4ce33db8ce13a0cf6e1b04e3f292a4f205d4df71baa46a1bd4de787d9f6237985b616ca2568e69e69379e1f67d8858286d41ab06aa30d34ece663d34ce7587a77d308cc225ce973e1cd9755308cc221cf872e5e24c235e0874a5e74bcf3db97e5079d61a07997392ead51a20195211bbc91a2478cce03386ee3cf4ae730a8ae5112c44a5dc4b3f2cf8baa84785827c64bab16d858a7bd4b3f84f9efa167a10d2cdca623998f728e14b2f1a1a49e0aa4b232c08afe34f4aaf2948a292aaca6222c49f30ff84323f783d11a3cf6e1a349db0e98009265cee63ba84a2540482b9b8882a5a14993ab09f92160a1dd06acee63bb8e7ea3ba9b6301830200881aa449498f1cb9675236e0de114a0451d6e25a1d6a1c922ec27e0a084d1229cee63ba90de54046bb192853e1ae482b1cc873a63b475b1a8a0dd1aec72e0b097111a5df5e1619f3d1a3c952ab2a5c915eca5215e8e523af455b1de855aa6d465f1cba19e86d90967ff465b193a56518ec53e40845e71d68f0d165c67612f9c91164cee6a35a80238c8f2115ecbba2ed89bd156c6723a089da15687ea0508b360754553065aa11140c05e2f9843e3ea44bf2ed8ecd112d78614f9791111c556811443b115846680f43cb732833685442d7265a5990a8c96e964429b12c83e108dc4aa0f841e75d5874e58441e31138501070c32a0a5413f18584be9ee411f30184c20c2409b0daa7ad004c0126c1809a9ec80126c1809a2068a0a27ca3a60e48ec9026c0126c1813e6d983766e0829a6d69ab20d680126c1809a04f9b66047a3a68f2821a17a881a8d183666e29aee2e29b9a6de9b4a35f844a2f9a9ba307413f6ac80126c18a0e27c86460799aee07881c208d9b8204f811e206959216e9b9908dc0129079b05026caae2aa8992265809a1bd86fa1d88571026db6e26489962828a0e15d9b6208d9b761a5809a0a89b6618d857e17799890a8dab20049b060a69b5a0dd9b8204f835a04786865e34237264899615d82a26d89b6e0049b062828a0e0269ab20b59b6618e857e08d838f0dba3dd0b5c0126c1a3ca6e285da0a69b5a0dd86166e09b4a0d68d7e2e3811e0168be69daa3f90a8c99226585766d89b6e26282d615f85920a89b660f29aed0b5c99226585766d8809a0049b066db82d66d982360ddc3968f742d70269ab20049b060a69b5a0d482d68f7838d0b5db6e0a69b5a02680126c1a3ca6e2841608d836e6d285e20dd42376ac829a6d680126c1a3ca6e284166e0811e607813f2628a0627c8bd622e409b0a69b5a6db80126c1a3ca6e2841609ea7b24549b826b58d7e10e809a6d9835604f836a6d28be610f85e208d413f0049b068e082d5026db8a6db80126c1898a0e48bce02682b26e69aee6de8f0a04f443b0049b0615f82a20e49b65079c98a2658a0e27c81e605d43cb1a381750e3db8202180126c18a0627c82b26de88ba21b97610ddc57e60542a30049b06165a3826e6429b0049b0620680126c18a0a27c829a0e2838e3b2429b004a3a66c142972f9aa3509dcb9a0c78be6307424b3588c1d091c442a68411f2628551026c98a26581d205d4013047809a0049b662ab8aaa2a98a0a2a387be1f587ca6dd8f4e1bd890a6e79b6e3c085c25a999ee1d099a1047db9a3fd811e0049b664529b6e1f28099047db9a004811e6d9409b0049b666d6809a6e68ff66e28412047c00a3a79b9d026db5a0049b6604784126e2809a0c383420c4833e6e09b4a6ac827e2fe9ada9eb91520a58616136409b0268246262a7d66de80126d98686262976e086899e6bb42471728b2d04fc99e674411f6d6809a0049b6600287ce6e7409b0269b820d09b6e10380126d9868601c409b6db840e0029b9e0048eb26d940130049b4a09d809a6db811e6d6840e0ce824604f901640390aa41684fa109824a6b584466dd807234e9ab207185790a5c9922638bb2945424b2fe882a47685da0e1865a0719ab104fc11e6d6833a0269b6e10382760a5829a04f8ba26e242470479b5a0ce809a6db840e09d9b822e6829a403905a0919b8a35f850d091c11e6d6833a09d809a6db840e6e08b9a0a6900e41680126d2827e0919ab24549ad614384fa3528d6636484261119b966e79b763018ba904fc98a013813d091db820479b5a0269b6e10386460a2898a02183be10e886e04fe7d66de411f09d80126d2827e264898e)) (q (ReplayFast.packedGroup 6 0x746806a031541b312897aa5a8e0e47ba42d2a1ccca5b096f61c6852211e87ee5ab868a50694f51c6ccca405a25a1adc7ae19d9c19112ccca4fc871a9129bf66ff853638ca6f285887ee1ca8dc650b8da25f597925d297ba5f0844a2b58ede07c84462328a861ad4da385893be8118da234aa7aa3808ada12753bf0ca83120c9a28a4ef9f7d50bc5363998972344a4ca3828e0e3ba942b30e8cc51c6d3f2912967650a96ae14da1623718446589a0de0b0871a811542b1dea6f1508d5b602895a1506d07a5a7444710a843210d8445502cad6a7653f33f89303330a296454d1526a893026a451534fc98d632698a13eacc8a3be4f4b4548f4a0fd8fa94fdc93aaba53f33278caa6a3537ba6293794fbceda28e53e30c99ec53f6ccd265746fb0e98fda1be4917245a4a14f3c74a92853c74f1960232a95e54f1cc9e32895e94d4d22247891c11eacf8a1ea49d7275935247e53bf9ec9d194eec7c21f1a1254ecd1ea99144478a6844676a53af04e80fa4628cdd29bd9f20b09791274c98a29ba83228a44e333383c213841cf1cc81cd012c04a27440a33b880a12a9caa64eb459739b85950f6c77e0f64a8f2a3ab613bcca0e3bc51930cdaa4d341cf7a4644b9f0108b9d33ecd0633e8d1204e8b8545fd8320aa43f30fc9f89439d17ea7a4f733da90e53b4cf723b441cf3b781cd028c73602853af2a497691e8c30e8a843db1e883d94eac27e99453a72e6a31d28eca3aa4f504323f847241046033978ee242390b241186021ac93a63cf499726597054e9c2be0f0a9ad4e8c13a25c89194e7ca523948c3a3af52fb4be98ca1b24bf733a8bf69cf539751099720b097d14e3c91e04e4a673268a654dfd98a63c82c25d7537b6b18cb94d4d046902532b04ea655080c20200953235d69d3a5d75317309a5ea027467f19f83bd052ca2a052aab945fc27e09e83ad34bdd7e45fa079128cd2e04e84a14c3e19a80285f287d530ba98998d299c952369479b34b879909be39609b480f0c49f69202ca6602fa959035c972a22401f035880e202801d4c1c916915530332886c94bed8ca3289a9d464ce6694c509f03fa39e1364c0f3978c0d2adcab22ad86f11bbc1f23b887421bb4e7b88184127d048a72298e7938cc6763de877a1fa851e14a81a921ecf8a21e46831a08e6ea8e487b74d8c4e1a28a6a7228879348c5223e284790c8c322269487b21e909d28fc406864492b24a8139155d86e0aa43e71a29c19093c686a3e418f0f996d234895e20939a8a4689a023978cca69f9a862b28f668fc872a063824e6a2855668a8ee23329a7e524948e28fa06ea1991924854d230939a8a1559a2a0f996d24689a023329a7e6a18f664c0465f1d081f23b892f9155d4920f98d0a5b443e73329a7e0f99492523ab150f9c25a578424f09388c268a424f09396d215595e2a008f7a524948e38c90121de9a0234899521cea7fa38d8cca69f9a862b281f21a4989e0f199b6a968e5614f89c22db8f6e2c583e66a0aaf2828455709396d2332825a69f424f4689a021e18f7aa9995e26a191c62309a2a09499b699b824e155864e1c1853e197818a654530341e99b54bec7060284a3f524948e28f8a42693a06e578519369c9a4d2eacbaa5454c5f3b68e5e061874e317921e4888dd64788f0e3c6a9de97f4d0ba8687261daa99533fcd0aa6c4a270c7a009127dd1a7df834e8a2402725c80fa289918a4be919214d8b5a0098cfe12793023318cb54c0c53637180c604b4a2703e918a25c92fa289919303e897224891922adaa154bec0fa00d903a9d2a60d289c21a2df8b5a33f897203e853604b8226a19aa2a3318a0228987ba1ec8e129aca1aa3b152a349c83120c692b9171ddc61719f194a6d7725d8894a5d948cf23392a210092994a8d2a27da52f3172a11d4b9dae66c585a26ce52d76c69aea1689b3d4b4c0be299a3baa57a8554b2c32a0a5c43e8fa82954b1c05a2f9a5ed4aedcca1009ca54adde260fd9e094ace0da1139d714a9c042951518b1ff918928bd19e14243230c892a66b68a2e85083128094a2f0c58a2d0c8df5e7c783520c89c7e6b69ec54abd2a67d79f1e0d49c7d4a9d2a673f833a73852a70d1a4fd4a8c8ce0fe9f094a6e0ce0fda14d4a3e8964a3a93a858528f8a783fa7c7491b1fe87fe24681390e9c3a64a3929a0fe84167b9529b7c4840a7b2528f0e9a59e106a8413d1c7fa1ff813a25c8f454a1da425ab96c21cd96f53d1c91a6dc8d1aa49891d2b3cace3d1528374f98b6626894a621527b7a99eaa0fe9eb149cd2727f083f67f6527310384027ee518b1fe918a04e4d0f346813a3435017405a89a59d873e5bd526f3848e022d28b4e25c8d45454d152771526b10f9fc1499d50a498d7720969615497e092104a105495def246d9f1d462c9722474f5b4628f59057c15e559509f29a9c92065909e8e6aae5405e89a5b04f5b3d69ef93f7cfde4055253253880623a524b49281ba06f9ca9492dc3e0719e0548ee7b24735233) (ReplayFast.packedGroup 6 0x43b82d200087f1092cbb20a082ae01a9ada092866208282ed092c386aa541c30ca8501047d72a24140530478052092812207042733658295092e3ca85881c27df812689e810a76a824a21380c209c91028a28d960d083d24a3807109cc0c20429daa89e9f7e858a29a8ca8d7223f82728a28e0e0d097c509cc91a02b9f7e8589bfa700889222a82720ce8312884a046187a3e209f91ea28a424b070810a76a812689e9f7e858a4ee89a8362440a28a365834221783d2837928e10c82490f4c2ae12384264e9a0450d8c3623838cc10d8c91a7dfa16209c830e0ce8312884a04609f806a6b68036031a33a18281d2a0b427389ea1628a68d720429daa0a4a162837928e0d8424b90e8271070e3ca0709d1a7df803e0f4a27a112a28a12788722e6810e76a80560258fb63f190ee459848689a8bc615aa29a2f88249121c8728c28c25112cdde07043d30708dea33042c781ca691070e3ca070426b0108b96078c2ce97aa789070e1627469bfa7009f7e00f833e0f4a27a078a28a36588722e692c6811827e07088b61fda7d62f18a7a2d08a2220e883e205a33a8d6a99e6b1814e3898b85070c1e28a29d1a7df803e0f4a27a21ca1620cf8b9a36592c6811a4ee89a81c209a9daa442928d078c3d27dfa1627468bb211281e22eca27a0b18cbe3e48c768a6a4d635c8485112cbb20f49f7e7469cba89a81e209acbae89e844a858833e00f826a25485410f4dd1a8589f7e0cf803e0449daa0f4a28a2e681c22f1a4ee213897a0b38f922798fc5070df7e2e69d1a015a1620cf803e89aaa760b39b2e3ec8fc64a3a39645981c29e2a046123a2990f4df7e8588bb2376889632f8f9289a8c7a8a68bae837928e6d4a3cd0b1c33e3148071078e38a4a34053014812201481e2143a1628a5812689e8d8a9eca28a38483d203082b20b197bd0f4ce1a89a88de9b041e385880528a59bfa7009f7e10481e20c3833a0d08312884a28a811a6b201a9ada187a26a182861a049a27a2379f3a03181d226a41e38a5a1627df84122e88052047812601ca27a0308d8a0788e12623894a62941e3858a6b289a804e150405301481e20f4850f0c3a3a50f4ce4609e9d1a8a583d204a88b61fd8bd6293a8be99643d304a810e89e9daa01583d1078c052746811e85881e20c3835a8f7a289078e1628a581e222ba41e8a28d7e2e3850e21387968d188b51e5e1620449daa1e5a29a45a888b12d87e51e5e78a1138a2d143e2968a28b8e8588d7e22b9d1a386a26aa9d80424b1a0461238e026958caa69b43d3386844a89a804243e8b9d078e162746a296907a28a35f81e289e8e120f488b62f58a4e3e58487629893662e41e38a5a28a2e3a16235f8486213811276aa70a27ca046837848e8a6a78a46781e1121e1628a5a28a35f8e1aa9d811276aa70a27ca046837848e380988d0f4ce1a112a26a23798810dcc05a1218245014dd1a0149f7e858833e8a584121e5900e4168372402a3d6143a0de0f4811276a450f85884120cf8796403905a2e8803e15084fa356842645aa2990dce1628a5a27a362850d014df7e746a2966fe9c02014840683783720c3849e0c68346811a2122fe847e34a83e207a82fe125c60a5cc43738a59f7e01484068379d1a12583722138406837848a8a68ba200f892e0439daa8ca805623f80963ec8fc68e59136459a78225682a68118caa8a2837a5f244970dc848a8a682828a5892e355844a246849689a88222079cba2d38dfe0fa97ae064a659125c44a8a6a29635588de5e885326954053014837304aa2790a9cd4e9e140537df9d1a700892e0a9a26a014830e127831a0d19cba227888a811a2124aa8bfa3bc8e9690840532e89d1a00f8796406901e3f091661258b4a2eea28a21c8d7a4648c1e91180968118be288480528a683728bc449774688222138096015810e76a42a77df8ba2746803e6fe9c0221888de2e7826a43d830e127831a0d191b2406a0468848cb20a98bfa8a68ef237284969ef830218280822e492dd279d1669e2a299253ce3a1b2444b21c88628a29cba89a444732696490b1c8de89a42633bba94d047cfe204782624c085363b04263047930235285369bca8ae9fd87ee85887620988dc636897d65e197ba5f697722b58c5e32a8071098c72a04792c24af96d659d82625bd96f25ab844640090062b5a4a2837906248786d6375a1ca50285063878caa3298c962d1850e2f782c60c382fe811411f1129baa112811e4fc43a335083a1047d1a206885369bca16229f844604789e683741a31e1a6f1047ddaa8d881a2113843e8a6811e81143a3a88a7e10e7c942696894e69d43730c383a20e7838a0dca28a7469f7e8118b9a8baa62e09d4a872a18cd63f64a876a68cda65e471b25e92d1112c44a4fc871a148a1622a18cca11e8dc61fb868a50694225709a264ef9791508c1f250b942250c93be5e180a25dc53bf4ef808a8119d1a6b6aa328a283427df543367f80a266b542f5f69a6a57f93be022a046))) (q (q (ReplayFast.packedGroup 6 0x34d8f9e320a43246b46ab0118122014800a2e88046043812a14a86de2ab848a1aa86f227c892a3608b167dca0d60c684565d246df011852a04a810e014800a2e88a2e2eb848a0f88496a2183ba1b78b161c54baf1aa86f22c593965f486762e34ba314780452e7e0b288184067d04b9380ca0ce116a2752e3cb8e609a0092e3cb8e0c6ab027d04b8f719831673a4aef2bba27235da26d2bbcd82363a27d2abcaae89d8d5289c4aaf35a8d828a342ef5ea82ee5ec489f2ab8aed047c86e047486772b889e7444797219879688083167db46df1b7a0312d1caae8988aef21c9d012abc85e2189d0928bc536011495b256a27d27cdc66743840672b49e72769f261619dd1276c58216c9e391e5c79621946f31bca27126be0c67d8840689347970cc831e7d044731e5831e8a0847276749ab3d58e55257e7ce0bf46ab1aaa039256df6e101a0d10b4c2d254b492b7688907755840675c489f1169c8d222c98a2ab4463222846280f8452836488b831a252116a029219e0367ac834a802446311b84627f047f3a928f511e5df7611c9d5510ec43a80f9fc21199d6110ec79610e845a7694797836847275c46f383384067da46df89d847276646ab7ac84067f0467f4be818d18adcca4a99d7d188c31a732450f3938491127c3fe82c43ef0fb83120ca9f6d0fbdeb20d0a035011c49e01180520fb89da321916a1aa8019127c49e01180520fb850e22289d9143d48a1438f9e0ad461b34782a9127c05201183ee127460b1a1a3a5127c9da321849d15acb4a17a454340ea361143d16a27645032ff8d4513fc4fe75c842a75844ff10c9269127ea9e9bc449b21b82cd121ce221b78fa90fbd48a8e943bb9ed997d0a9d7de0a997d1011c0468e983ba0fb80460e491cd10dc2aa92a8e663b98c310eec0460fba3a610d86860ee44370d991cd0fbe41e01143630d6832680d42ef3d997b50b4d5263d995310a9cf665f8425f4ac843610c9da5011c04609782ee0144047014825e2769efe0119cca0c69fda0d3a1520d18362849425f01180520a9825e0c389da0498e0a29684960c484860fb82d1125df721279f69121c342112c41289f43ef2fe84869eb425f01482a6276804608283d2097833e0d49f420d8c3621f943d30f49c660d69f6d0f4c3420cf9d090d8c4a634a420b18a833e0c49c8d011c052082804673282ef855812638283d285340470118e0a014849608282a60d8825e04282ee7dc9f6a0f4cb1629691510bbc05210482ee89c844e23f8b16142905e41890663e6900244ca782099895e0b481b2213806a031837e1fb42a70028051013c4429dd404708280460499d11011c052125820a044812670b9c66743844e1048c622e88cae1508efe01380467459d028d29c41097dc661049d0d08dc7fa24a420b0218052276825e00283d22468f1208da14e7bfa156856a15221c803e2e882a64698fc24b180960b480560829d7d08dcf1224680860d883ee7dc9f6e7da8c622e38be221ca78a465a39645882460b4820a755844e23f8cf1082c2822bb82369d4918201d83be0828c8a18286161bc43ef021803e104a27289f88722e6a78a4b191a60b48fc20b3844a0bb43d30fb9efe855a15a854803e2e8811275f80560f4919a469900e3f0aa8e025808e213886e06ea14a789a37e20789ae857816e16799d684443d32f882a6aa6884e21b83d285743ef00289da12583620fb9f727db8b8e0449d56113826a7d9850a1f9905eaa790ca2d382a62138821112caee19f91810fbc00a104a27e2e68be20449da2113826a899850a41790ca9e283ee213a37e8a4426b21b82690f4e37e852425f01489da0978e0a112800a6ee849a853a1566e9a15a3558c624109d7e0f481ea2b7849f2c59151126c052112800a125833a0d8444b014825e276800a0b4844a021812d112d18208d866e2bb43638a384127dd425f097805a01489da0029bba0d89efe8559ba6856803e3548c622fa811275fa78211c912e40c903623d8fc2438a94633b8f2a851808e06e9e26083821e1b690950f4cbea10984b29e5849a520436312581120af836276884fe8a3a3ea9e0436300284127dd833b09184428fa425f014825e002833a0f4a1568568d520d897bd0f4c052125833a014800a0b4825e5ef844a7dc836332a97dd0cec05200282d222589da0e081120ce9efe0f49d7d0cec4960d89f667dd9d567d080420ce436300283620bb42d30b49eb1125cd8635ba28d097c052276800a0979efe7dc9f767ac8c4e2bb9d5611384862fea7be0c097420088caa94a433b0158339097c0520029bba35289da0b48c4e2bb82ee112a1561219ba69ef83e2097a12607a8d2a125444b014800a2768aee0bb8362112848712987e5112e3569ef8d2a0f8860a21943d3855a126097c05600f81c60238fb63ef900e400a9aa097858208ea112188a1450d8c05600f800a104a2068a3833b11382970a585090bbdd7e1049da10b4dfda104a0390a5d05e3eea779000d196466a396) (ReplayFast.packedGroup 5 0x22782ed116c046001843b36f8dba04b43cb5de977e3d997710d8c3f683242931fe87fe4e340070a480460018e66a8286610a4c04600182920d8a3fd0a4c3ca0a4820a0a483ca0fb83620a943cb0d88292001804631aa3fe14a851e0a980ea1e58ba211c87be80d9d6280a8d5e12843630d880450eecf6267843630d880050a4c0060a480450d8c6629fd82ad0b4e3ca01140f70f29fda0f283627234007011a3ca00180f652242470498e0d090cc4e082c6860ec40f700180ef011853233040eb0ee80ea3daa9fd03ad97a3db9985001c20a10e80ea00186fa0f5845a04480ee2e4400703a843a082842613584d203d811204287821dc87661fb86460b4824213e905e3e680ee001a032091a27503bcd9a03b4243090a14d0b4c8ce0908d9a58a97e251097963b59775090c71685640ef2c597d103ac43a08280464e880ee0f980eaa3587869e683d60448e0e2e4aab62c5931103ac20a10e804603b83e61fc82d20f5846211681120428a7e3838b921fb88662ec8c4a3a98eba3a58b1606e97aa21887ee19d80460029b2a03a87ae07fa4ee3319ac60879e6d03ac24203e80ea2b440ef13584d203d80fe03b81121dc876638387ee2ec8c4a30b8ea63ae8e961a2884a2a3800a3319b2a2338b6e28a929a15ba59616f4a7f6d584426fc480f2f0aaa510ec20a14d851e1be810e10e47172c58d6a5f446fb1c5974d082c20a188ccc2011420b011853608283ee2ec8dda246862204283d613587e61fb8b164edaab60f98c4a30b867629f80c607fa34e00886fa002445b7f6a07a116a159188e14e203a0310fbc3ee7f6a6ee854420b188820a7f64ba380fa2820c79f752bbcbbe1aac6aa9ef425f0978d2d0f4c3d27bf9cca0d3a1512abc4c21f946ab2fea7a202086a9128c4761284a2f1e08995256cfca3ec44ff019806d0f5c4fe0f543cb0f2832a0c99d09188c20a1889efd128cf2a66042a712882a51fcd74a5d48f665d546df1ef867697746ab01f8e15128eafe2f397d906ac77a06a437b122a8868eb83790e2cce257e8f6257f437ba2187f108dcb7a1ff84a208d40470de80468e98e460e291cd0dec04604a8379125c17616f437b014804628b86aa147837a002852a04884961b7895e9ef86f227c895a2c5834e5f446df014800a011852a0488a2e38c86760a987e21d883e227c83462e7437b2ab8aee8ef837a1b78c061319ad20c0877a39f80823d38ab231fa6f924ae09e39547175d28f6e5d446df2fb8d3e)) (q (ReplayFast.packedGroup 4 0x18590d10dfcdda6b6812d041c622011807a0018c0636e81060b4e7ae04b40ef2d78cc501ec0ee01e420b9bf82d2082916641a850a18a407b1a1807a18880060df8386091437f011a82618880460d8cdda04b42d37d98362852420b2e58c26306886e2f89d1101ec622001804636e807a0118c6e2038cc5041caae001407b0df812d001c20a0018622345804636c8dbe0b4807a2b682ae04283ee0f580f709487ee1a2a79901ec43a08280061888d1601182ae0b48ada36f8db203d8d1236e87e61e1810601e8a7a22d800a2338b462c597a910ec006188843a01142d308280061888d160118dba36f8d4a0ab845a04280c20f582d200288ce2c5a96638a9949116cdb236f8459125da5e6999a8e24c9a95118c146904420b118948a082445b8f283b5082c20a11682a511ce6ea5f4439f692839d116c0461258bca11c8462116449711c846208283ee0a9447308280460018c6e8f6446308280460018c6e1479ace34d445b0ad83ed0bbd31e4c98f664c4420b011a3ca011800631b8dbe36c8dba0bb83ee331820a2f08bc62d482aa47b868a19d83ca03180229a1857212542ef011a3ca001804636c8dbe0ed80f60028dba31b8cc62f191ee1169b729bf88ce) (ReplayFast.packedGroup 2 0x1ecb4a03b404701185361884047011807a2b68622041820a0ab825e0928e0e04983d203d87f1092c07a082800618880463768bfa0b4420b092804601e8ada188810638381260f4897a93b842635287e69f7820a002424b0418622462804601e800609f8c4a0df82ea0d8824a13680c6))))) (ReplayFast.packedGroup 1 0x3bcc9a50240534878dd650240470148007001810e0114007001804652287ee04f87e5))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,1705716888382521411653671),(1,17622300164668),(2,66092),(4,55399466),(7,80637207034281524070948651410447),(9,32400817810),(17,34418554940),(18,4124415236532245),(19,10351839843208710),(20,6904026972938082876),(24,41759284),(30,121575),(38,15828877396617),(40,2310315555570870810),(41,17624998965401),(52,24272491813444),(53,32400839855),(58,8953353295430190),(59,6849983777410947644),(60,27835850887),(64,27829026458),(69,22590287404),(70,50150958),(71,3947875437662217),(78,105667),(82,2272956331814239162006),(87,17546834107416),(89,34288791727),(90,605636479971047366762558),(94,34288006815),(98,66936479),(99,55617612),(100,27963249287),(104,17626474838175),(105,8952115813512346),(106,9024747465432232),(107,2162382614419899180077),(112,3947878653644303),(114,1127200186143294134810),(115,2255955631571495455),(118,34426679471),(120,525152937638898735780356),(121,4582072756907572776),(128,16589218720910),(132,17004903895688),(136,54359711),(141,8987709141763214),(144,16585060600996),(145,9023792653361289),(147,25550741161),(148,34426666638),(149,17626460673695),(152,1206255012294513277367962),(154,2003297341852884489),(155,26745981390345),(156,3699931934117391),(157,12674084645129765),(164,54625934),(165,1034046216043474717700),(166,25684432527),(167,8988604112405666),(168,15489711562376),(169,8953353293857320),(177,12991844585877581),(179,9293627406422532),(181,55407795),(187,8952246264726056),(189,2236279437564038966930),(200,2364504306433238564905),(206,3948284123041289),(220,2002134881976193540),(221,61174437),(222,34426675883),(226,4584116884307501592),(227,61165221),(231,15420864127569),(232,17555861888171),(233,8316454741559341),(238,4583547402375708724),(242,8952246255773736),(244,4185967232827815977),(246,45961375),(249,63273113),(252,2365785440754230715055),(269,9024754726062264),(273,5567735919826974),(274,2180901762968771123749),(280,25012299415),(284,4331348507741970472),(286,34407801007),(289,17488500063915),(293,8459670165446737),(294,4759500312589111812),(295,1737314581096188371501),(302,3283972890274326037),(303,9024137189503160),(305,32122162831),(306,2198338930803937926692),(312,6697078922731051),(319,8670640303837831),(320,8953836360801454),(323,17625267415736),(325,13378874286306869),(326,25415997087),(336,26080788110),(340,52784793),(341,1211208342154867151823010),(342,34426678937),(346,118437),(350,17625263749333),(356,4620675307986830489),(357,34419880119),(363,8597930790430773),(367,8597929985124405),(369,2253679091545940451364),(371,11971289486223892),(372,4620281530726521417),(373,64072340),(377,6363594879814129756),(384,261988150189828991281664674771990),(386,94885),(390,17623385206953),(391,17005032066697),(396,8597655107217461),(398,2364612248773882309167),(406,2843054472613963510292),(407,2310320022336858655),(414,22722961462),(415,32267885140),(416,34423795353),(419,2255782325351905339),(421,4618172197009162293),(423,4511584128113225),(426,2217814681018647007399),(429,4584149805783669918),(430,1126334332071501910554),(432,2310247732943550005),(434,63532),(438,4006951489216804523),(439,2310209121190360200338),(440,32253993014),(443,984165112332262958710294),(444,2180469421953995798573),(454,16588422595737),(470,2364612604068494342203),(482,16589363972232),(484,32400839343),(486,17556538488495),(487,17548748608671),(488,4618383166065900585),(490,32403189417),(503,34424328873),(508,4583550500527692840),(514,28508525209),(515,34421983928),(521,1116178802755374251526676),(522,6415534132065844),(532,55918233),(542,32395325081),(543,13378805574976060),(544,620129235836674767940313250),(546,16934843550870),(553,4620674625356528802),(555,2365441266262491559981),(558,16380783058595),(559,15970888682632),(563,3753621669412905005),(564,62758091),(566,2364575941122489874479),(576,64345812),(577,1737062170685143538190),(578,8811238468959898),(579,1700312792289846775332),(581,13414058937318455),(582,62496963),(586,16868812359828),(595,15725783596),(598,139017),(599,12530343563431),(600,2263913594558057897129),(611,2069175407332450659870),(612,1210681671297055296350768),(613,4620673727438872226),(617,8175442374248489),(618,4512236459305571482),(619,2180145162780820404269),(624,605617924223379307260442),(625,16799419706004),(627,1626381770624710497321),(628,1163919807125846646664327),(629,13414058937332286),(630,3392979916565015077),(631,3811454284453059009050),(633,3392981027888591413),(636,2180108500249028352520),(639,8809449882723462),(649,1737314440083822105125),(651,9024753373896354),(654,2310249450925222425),(655,2365440840735095281189),(661,4006951212189050515),(662,67224272),(663,15414409062444),(665,3396511158398372583984),(667,2069392429491725819431),(668,4620282292405036565),(672,1182847721010468499988),(673,4583552700352093792),(675,55408792),(681,16453806167706),(682,14320680929416),(685,13975604524722),(691,23380213668425),(697,12006680017542733),(699,2217814469082947341989),(700,1182883853432964804127),(708,63274168),(712,32275021486),(714,66970307),(715,4620287666788324002),(716,1626381770900662671913),(717,34289607369),(719,4401999416510147120),(720,59882181),(739,3393192273727485993),(743,2180108993246312558637),(745,32812922551),(746,3826100923719241752),(764,34154332867),(765,1182883747260702948399),(770,4620671114483945639),(771,2310318100881632815),(776,4582214044959669800),(784,6904026835096483900),(785,7469545284458527),(791,1182883854808692582943),(813,16593123906224),(823,17487010552974),(825,4582213494395928104),(830,8988677405264034),(831,32407133838),(833,66952879),(834,50951839),(835,8531211577286306),(840,63270575),(846,34426713278),(874,6363594053566636080),(877,1755833985930114184338),(881,63273129),(888,9058973100593200),(889,1755833950881810249781),(893,3429363253768696978),(908,130743),(911,34418797202),(914,1182847719701704632852),(922,34408853663),(925,23380216818244),(926,2180108992820036002349),(928,2255782324950038069),(944,34408849567),(948,4602167434913334425),(965,41759278),(968,15966585309320),(971,8597930794108981),(977,63276715),(978,4257602202086955540),(981,17209721459866),(982,4257884090190032941),(988,3529349403374287360567),(993,123617),(1001,34409635993),(1002,17488499274923),(1003,2253931998889536678448),(1012,151311),(1015,4258095196422569005),(1021,64346835),(1028,4620674075600714914),(1029,4583551325974347839),(1032,3320924260654934576),(1033,2180036227688785266697),(1034,23379074092),(1039,8812748686325407),(1052,8948049132175924),(1053,17624594489513),(1054,4512334934207001),(1055,2180036724538526692920),(1058,6838780099636358),(1060,1921781813005000921614),(1061,4006951489215485594),(1062,3811562971044455161421),(1063,4294723985883095215),(1076,26086556825),(1077,2365439855572811008532),(1079,2273369746538361611942),(1081,2236278240606310189192),(1082,4439367833563511960),(1084,13081444699286),(1097,1116178802755366868507173),(1098,1700385279739406913670),(1102,4477020381945421),(1104,17209454072986),(1106,8456773593514550),(1108,32271030880),(1119,4619863660901260457),(1121,49115311),(1123,4581783639411416095),(1133,4620000817427274283),(1135,9023992356761254),(1137,66968766),(1142,15147331848357),(1147,17624055783625),(1149,25011505813),(1161,4401999415700646442),(1164,43862665),(1166,34408057481),(1170,6485626675287065),(1172,11688991352199753),(1173,2365440843636904319524),(1175,2365440843632050721829),(1176,7892865440043033),(1177,7892865466263592),(1179,2365767394338899583150),(1180,3392911073873251365),(1182,1737170469839078444068),(1184,15420864111148),(1185,4583551327048089663),(1187,4618312797868064813),(1192,1737170469835320349221),(1195,4618172059567063081),(1197,1737170468588169218580),(1198,1737170467761924885000),(1201,1034912703361620644356),(1202,7710687120911),(1204,14320679863449),(1205,4403371605406804516),(1209,4402949392941738532),(1212,2253715536025596480021),(1217,13414058934171183),(1218,4041640379614780967),(1219,1755833880101017120823),(1221,3947874893180937),(1224,3526685211319093454888),(1226,14179742852239),(1228,48050709),(1236,6903986900071895574),(1246,2217886527369829000346),(1247,3357093658236577831),(1255,17625266899669),(1258,6697561039654559),(1259,34142510239),(1260,4439050556547886754),(1262,9055534295576624),(1265,16513104108056),(1267,13449243309403695),(1272,2364179410627099641865),(1273,605636478632801720622606),(1275,2310320025827830297),(1277,3811562971044463025741),(1282,6849983777409636924),(1287,26080788114),(1290,32408720617),(1296,32260022326),(1326,6556267459669548),(1390,4602308243673931426),(1410,34420657848),(1478,32808995476),(1557,34426707155),(1666,34426682555),(1671,2021313870263504390),(1710,10915890115400217),(1714,55930521),(1801,903672094852627027743240),(1826,17624593182904),(1866,3824406288667781641),(1938,2273100658525699920039),(1945,4618172194856397349),(2154,8636831934548116),(2165,8953343619940888),(2238,6003201149542381628),(2241,4439367835569164935),(2249,2143972110662565974692),(2255,4330012463664752158),(2307,1034912703362023575055),(2322,66970287),(2326,10460003850776),(2332,23380216818196),(2337,7613180688282248),(2338,11689679224095309),(2362,130785),(2368,13378666520409645),(2377,17552105893538),(2390,605617924223172611423770),(2395,48055961),(2420,17625265853656),(2445,32399250062),(2460,7444458926604590623),(2496,6133026353863724),(2521,8947708622062124),(2557,17624581895855),(2567,6132539135121439),(2580,5660923447027194394),(2613,34426707134),(2630,17488500074682),(2633,53304491),(2635,3826100226458150942),(2636,2272956225645335889045),(2647,55919769),(2650,9023792384938672),(2651,48581257),(2653,8456773051914806),(2656,6849983638355867181),(2658,16317309628629),(2659,15829951401615),(2660,32400837807),(2674,8987158718281390),(2675,17486993211956),(2677,8492101723834504),(2678,6849983777409644604),(2680,1187568604873314772538018),(2681,32946903764),(2684,1182631054339324796969),(2686,34424344729),(2689,31590016658),(2695,64342227),(2696,33737497771),(2697,5588936221332884502),(2698,49888910),(2700,13766353039497),(2706,65893547),(2708,19661703626254),(2710,32932195507),(2713,66928281),(2718,4617889892538796553),(2719,55932569),(2725,16034633436815),(2727,61439659),(2728,13449174319686254),(2730,2365441265849369393197),(2736,13005177253936),(2739,2310247731867973165),(2740,6903916944181451290),(2741,16035440316038),(2742,1211032177802077783751733),(2744,25146777753),(2747,16655527532178),(2754,32530851477),(2755,25549696675),(2757,50939033),(2764,6414014113929247),(2766,26084197535),(2769,34423010991),(2774,11222521004588)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x583810262e410733281050c7c00a5908a3a58e41071b28506595831e14e98de230987207c8106614982e14f87323de8e66555864e4da936e0028a3a3b7870606386ae2b890ba430857a47886ce17daa52163aac210f8a2e40a458f31a8c9514ec31e555982e04198521938506595800a41e98721c986ca6288ad631791523e2a7f6371902a3058071041c31e141965638c81066374507468831e555982e614864e0608fe64da936e002a64a1ca803614198de1b28e5e928921e4888c2a47891aa17f818e14e816e8c5450746e936a4db9039136cbae30c431f4da936eac5424b07ca559065c19619c90f1041c6ca0928106063955600293ee60b424b1bf824a61c86ca1c1982d092c10619d955606387621f886ca3e298d6461902a1c7921e30a91aa60b4107555982e04186761b2870661c8762092866e01c8656461807239486fe2948ae2338800a40a87526f39f46ab686fa1638e9a867a216189831e803424b555810660b86ca1c198721d886761bf8a522b88e6e4da936e4b689be3b2816e2ee824a1958072a7891de27f424b2b88a5226f810619d8e6e3b28bba4b6816e60b86ca1c198722e9876207f86fe338936e092875240a8a7e0bd424b7d185c2888410755584da1c98106827850632c81fe2bf867660b8a522b8824a1c99152881865619b8071141c4da1d8867639b936a4db850695587264548cc26fba931141c726a2391523309282260a271041d55613687261b2880214198b6041988a276883233491d662841071b28eda002a5566358106628450755584da1c981fe19d8a522b88ce260b8afe141a55609291525309f7288189ba16c9e75276ccb2635450755584da19d8a5239b9cba3b289ba99e44db19d8a522b88e6e05f987213689be7248eca3e28c122ee98d61b28eda4da936e00298a2208915227693b262d44db1b28e361d08eda00284da3cd921e3758505136c74207c8cce35691fa3fa90b208f825e03384660f0902a1dc851e1364d5b00285071418ad66284c473f9a659063c18e3114d571da872697d91a207da37a1e74d5392ba4b60454c4733298c5063c18e59493664d8ab16311418f06393664d8800a6ea91a29a58542600984e63480fa30398b134bc4e634b8d41353c8ae0fe841684148a322388a228a4d47aaa8d467eb840a7bc4d47100841a8414a7b29ea1768608d568614a7b29e8d7a358a18929eca7a85e4d438b28d72362a2d934bcd66365a2cd34ac40a7534d1f13a9f027b284527aa4d1316a84d933cc3e20e94cef39ea125338e3464764cdb0c8a7aa4ab4bff290a7110b4c2d29289441169ceda169a691276c93a2768cd24728d9d16ac0fe4ca45a741b8bfd15fd21216985aa15f9dc91eaca521ea46f707f86f532ccf8a0114a8338e81562a049d703b89d61a345e732685e69a44caf35ea15102dc0b6a2f49a70aaa382269498f26396c2263993a1d199f10e2c38a57d4ca7329874a1d39675329da165bd43bb0ee99d91aecede55e95b6a3286ba5684c9714f87068724c8358b8c7b5f5825a54b4a3b3b78a3931ae41a96fa41128ec70628e4c3796385fd263c98e5ab873a647498f1cc898d117c91e24888421174c3330d8c32a9e93e1318cdda3cc4c3730c9c7e0c49ca130cdce2a9e9f1d306daba1d2a56a9284c1706193525c24c0715c8f2d1bece6e1be863d08dc13a03f8235259d14a688455725985552ffcf369288cd659a4bdf2f797023da96f92fed6a63d988c25aa4be3230a9cd08dcb5608d45573e2a54231285552f7cf6e3d996fd2f3caa68844bcb335aaa1246cb662dc8d362464bc7252a7152ebceb23cc4ba347f89563058da92e4d9a23d999a52bbd0725054a7b353a17d258cd26313852e2584203080895229e42035798946577419b312a969009c2020668025080c0fa080479f36d8df513cd17a13c91d228d420b6b4a7be38041a33df81a105ec17a082879d219c526219425709583e1276c93a426438b3528389186c36e2bb449730d86190a4c29298e439f0e78495169c5a6276426b0d682692a9c7ba4ee4a9f2a78aa5143ce621434b47049810a0a48541180c7361804ad30cd92c51e9e1c24b445933de85910fcc7a60fc4aaf49c927929fcef69414a7b24d95ed299c52a0454a373db8a650b4ccd60b44007001a16121ecf5e00143cf14d887a3e287ae3e940bba0880d6a6480fe34680ba8e783ce13549a3a64a82221180c5245c74a24548e32529649227c32231992ad219cd1a42780d51e5c0fea4d471778aa172267a18d13ecf6e13e46fb2628a52052462b0b083c67f3445b07c8459188cc9e9fa4617a2d920d13ecaca940894695f44d332a8ad63c744a30f184ea9afa0760c59fb9116c73aa14443b86483ef46da1050f5c15668d40ef3d880ed0d8cad60d8437f2b5a2fa23843632018a3638ea58626842eb3278caa5b642d33cd8f3a3b68ee239799f9097cee21ac424b2629379082db72984413f41fa219041c0ee33493f647e40f771b9c461669ce5) (ReplayFast.packedGroup 6 0x2f80ba041800a14d86caab88eda39298610d8c36215480bd0d8c0be39b867695080fe54e955a1b281060028eda38e954a060ca322b085e503fc18202e80be468964615494e603f921e30a86ca46a963903fc6ca02f91a202e96460418a3203f836295596590d8d1a2041800a335a456590866e592807213ca69103fceda02f91a202e964615494e600280fe14e963a1118a8103fc0be4688d2258d40bf00280be1c9836239783ce45b90460f986ca5c2a4a24f3a4521ca8cce03f8506334853a189cf8a9bc453b5969baa60245075939baa5ff40ff088a93603f96350f9c3ce45b90460d880ba00283e6591970a1b243e70029baa1b293ce5fd43cf02f80ba0418b0a002a47e0f3825a0f9964608892810f9c00a04183ce096a47e02f8a320f985069a4894659282226264507041800a59698a608885050f9c36204183ce09680be1c98a320f9853a1da81161a1a88d14ec106002964a58da8b21e4964d0f9c6ca266800a306862601c43cf02e83ce19e83e614e467b002810691f8a329a48946620899a202989914ec10628c899a002988e20298a6141e8b262e43e70f380be1c983e50f3c0ba02f800a041a47e28c95465528952a2c955a5538792088953614194e50d8d3424cf80ba61080be0d894421c686ca54f83ce45c8c2a46a98150f3d8460418a32002a8b2096984a088963d0d8c36261180ba610810628c800a9a4916e41186ca041800a44ea4522f2984a33387965fb436361180ba610810628c8ac20028e5a1b28eda0739442a5da69245c8dd63c38e3a60541cf298853625e8f8a312819a3838c6e97440bf02e800a07380be610944260f86ca0f383623968f8a3129816a7e8a3a54f43cf1d0873e58f9baa5fb436307380be1b2983e002a40a4878dd6145981502fc10628c8ac20028e5e02f836261d87369878936629436339780ba0418a322b0899a2618aea00286ca0d89d3a1cd921e48aa61e37583ce145963a045862660743631b28eda397810628c8ac20028362485893661943631d394ba6ea964102fc0ba0418a322b0800a02f8b1a45b904674e9876618853625e853902fc0ba0418ac22618aea002892e02f93724dd988e61d98ba74e883648783625968a6698f43633b88e5e0d840bf24b80ba2668f2600285361b2853a74e921e375851602f963a6ea93ae0458626621934e98f462714da5a631480c22f58f2102fc00a74e922a1b3921e3b6892e397810628c8ac22618b0a2ba818609681f22bcaa52455882e03388c604b86ee4a080be553453b041934a4d1986261aa63e590825a1e995410f3c6ce06181f208f88fa456436306181f2a5586ed073c1ce60f93424cf80ba610800a0d8963e81b86ca54f8a3a605436360f8ee20418a322b089862ba800a14e9b5e07c83622c6a84e45b89ea3fa915e99c823e231a87661243634cf83cd073c0ba0418a322b0800a39781ce4d198621b28eda0d896421d3825a48595420f3c92e1e943630738e5e0418a322b0800a6ea94ba485895261941cf397810628c8ac20029d3a1cd921e9878dd625486ca002851660840bb0418ac200280ba47f916e41189561b281ce46886760d886260f3871e9159641189c1062b080ba1b281ce19d8eda00291fe45c8dd6a1686fe21f8f1a38ea67d0f3c1065fc8e825fa4363041800a1c4866e46184e601ca9f22e88c9a5fe41cf1b281062b0800a02e91fe45c8c2a45b904644881ce0d883ce5c29d3a58d9642461868a58e91aa53943cf0418ac200291fe45b90460d889565fb83ce60f8e8260543cf041800a46198461a2a426605815654f4363002871e480963d073c10600281ce915920260f8222611913a61241cf6ea81065fb811a3dca702a8a41031da879d02ec1ce040853602e81060028f8a0d88726989964a539963a055a4250d8c1023e286ca14d80ba00283ce07d90a23f99baa0d885fe1a187b201c81160be97ee60f873e1e845ff3e2853617484971258961174c00a01c82fa336a3de269436307d90a23e2a6f237183610f3c31e53943631ca86ca3b6800a009811a045984a2fd9845073c1021b280ba0418f8a0f38d22ad1836214e9c1a397825a191954207395390f3c10208b86ca02e8f263e283ce14183621ada6f10d8c00a1bf818254e8362552453bacc8105141cf8a1b2810600287269bc9c1a37187621918072305ab310f3e81e04140bb0408f26141822e1a280ba0f987260f340bb04086ca3b68536141884e0418a322b08b0a002918614e85da1d38e5e02e9282485453b14d800a3e28a6a19e8d22722a3a62278071141c50692580ce8fc877e1ca80623c58f26041800a1b280264eb8eda38e869e14e935e24f93e514ec1f64288d526114507041800a592894a1a78e363e285d1040c1020028106054a42662941030418a322b0800a629894a201869e2c68e3645d9106040965a060955a29a868a8cb41830968105040c1062b0800a28c98a62528b1a45b904626181f61b88b3a39786ca55693ce060980a)) (q (ReplayFast.packedGroup 6 0x434410739781863b881f23fa908e42c9046a94aa2647086b23cf80ce0af84e264040fb21ea259012c02a505ab1500cc2c628d402b0418b722d5800a32f802a3d7804a00c87e6aa780f900cc04a2d98b822de81162d58b7200a8a9a0418cbe00287f600c8726089821a00685ea15d941286a80733d2a6b61689eed012c13a1ff87fa9bd402b04e87fe1fea6f60418b722d58cbe002802a0fa804a02c8f7a3378112246404b2dc802a0fa81062d58cbe002813a2bf87f62de80321c98216089821a17a85764d681a686aa09e3d2a6b63dea2e61688e1e8b0804a4fe88064fa402b04e8afe2e08236054807200a8032054a7c60418b722d58cbe03e8009054dbaa04e8afe46187261d9868a19d87e63ad8e9243a4117041813a25b8bf23dd8a59041cb2a04e8afe2dc8b5600285363d18cc617a83a61c9807103fc41a7c740fb17a83a502edef67c685a277140b335388ae824840a86440730858226069400b1b280b201ca81638d9acaa9f80baa5781062b281820029346092933d02ec07203f80b101cc11601c8e6604580b201c80ba05494e65508ae204186ca2b28182002817203e8f7a294953e906858e092853e1cc8e3687787b23b141730418aca060800a03e8a5254f92da38d824902ecb022b8898a07f872699ea50e1db816e0988e7202e41530458106096929601c818a02c86ca05ca5262b88072041825a590818e0028aca0609cb648190824a5818a58f865a0548f7a29491c699b92da56e863a58d418f00281062b2818272d920642091fa42c908e1c1825a1ca87821de963658f864e14f865a27085f61a9815207b842aab0822905cc116590929601c818a02c8ae21b281820028e363998f7a38c8a5215e8fa23af963e40487b2163407301ca766041411702c8ae201c91a235581720949382617818e311a64a9a7811638d87ba0aa8c56486425305c91a207da7421e1a6964cfa6e64cb8a667ef418f1b28182355818e0418aca01c800a558987e6308a4272d861662b418f07d818201c8106009a862639956261f8a421c1868e62b417307d807204ea8624e140b31b281820638e3a094817201c93824e181060638a3200298ae1a7989602c880a05498c22b9a47105cc25205c82521b281820638e3a0418a322b2800a0b488c20c7824a4d1934a619869e61883629a4a8b261d829e61a4363060810645c8c2a17381521a2a4cd0c7c18238e89860418aca2ba800a60f85161b08ede07c91fa483915e4518e7623598450b4ea664a49296ac542531b281820638e3a0418aca00282d22308f7a38c8252490923e54f9542092a69653942530638182041800a0968a3a0c7983e46e82520458a661a19a790b4c18201c810600295620968a3a5988d5661f422f1c9a5f6040418bad68105060c0720418b0a60e93364ce8f7a0608a5e46892ee91b98163ba8ee6045a49e299818a1a1917d060d3364ceab1505ccf7a15640fb01c8e3255840d3294a3c502fc97a1e240bb1e6a9c901cc6ca02e818e04180be0968a4200280fa0608172590964a08b80721d9851e40b87e69a18f8a200965a9d6a69225480d101cc10602f825a58f8a4200296361d28c1a1698072371965908bd64a58e92924a586ca19d876219b91ea4619c1a01c86fa330a75a1959bd905cc10602f825a060963a290800a41e870658f86767068171060c0ba06380be2b88f2600281f64288fe66ea822a4eba35a34293364d1907a4cf40fb1b28726060822e07d90a203e872602e818e2b89baa3f986fe1b28a523388106002872a04687b61ec85d217f912a0b480c24878dd621f8e36486422f1c98eda0418aca02e818e29480be096800a4a596424a4963a41e963e19d9c9238d9cb647e920e411913e2ff822e1ca87721ed8f3658d8cea915964e5968556238964508bc10602f825a58e800a590907a58f86762c4965a2549649060c7261bf86ca04180be0968a423e287ba03e964205cd65a1a3964903ec0ba0638ae23c981060028b0607d90a26eaaa2a06980fa992935e4cf9356303932d02fc0be55286ca02f953a05c80be08b95421d0818254f810602e818e2b8898a002870619d8e6e2948ce2275955a1ea85369558f8a34880724ab9d2247c422f02f818254f810648f924202e818e1c9876219b91ea19d8b121c4a85a1be955a330812a54d8b222548cd6326a2cd060c1062b180be05c822e48f924202e818e2c2800a5c2921e48a911244f8bc65518a4e06095421c9a65a29780ae20f8c5e326955a14d897a03c88b25538802239418302f800a05c865e54e417302f923e49080ba063800a53981f6428ab3a54f953a342954274e921e37586ca3f9a69e1c1954a03b85fe55640bf02e818e6b280be02e818ea9f9aca0609b5e0618e5e02e818ea9f9aca05c800a92d8072a5793369b993461928c35060c0ba06380ff2149292a5740bf4cf934293840bb02e8362607836202e80be03f954502fc0be4cc80ba0d883ce6238106002894e1b28eda06098810f3c362) (ReplayFast.packedGroup 6 0x6b7a95e1f78d8611c42d30b487b206342d30b482ed0c7d6fa0c2cca25b742f719da33d0bbc21a0b9d2d64b982410b4c02a0028cc20b4818e1f3802e332828e08683e20068b4e26586860a9a6ba29c9ea10b4c7ca06342631c98241094c3e2144a3a5090e39e085822642541ef14b8686a7541af29c9ea277b41a715f89e503ec3a6002402f2dd81a62d6825200a8b7600b80fa06987ce2d68b7e1ee82f61f4800a0a0827a0a18f5a9ad8fde177821a4f485863d241a703e8cca069940250581ae1ed87ca07b8f6e2c4813907bc02a0698b7600b80fa06b87ca2d68b7e1ed82f64f4941600282820a187264f5a5b64e2852204e8cba32782368ab41af03e81a606b92ea07b82421c980fa1ec8cca500800a4f582624f48672468924e096929d098c27e09e92ea30c828218a938a04284cd090d4163329402002828209f8aee3db813a19d88c291293d24f58b324e241ef06981ae4ba94163329402002828209e827e09083222bb8f6e04e88c291281ed090c00a0a0827a09fab0e1dc876207bd38a12893d506bccca06994025058aca0028b760a0827a09f8b5a1a183b23048c4e315813a32e93de3db8c9e0fb8dad069c1ae1a181ee06987e907bc1ae06980fa1ec80fa09e827e0ec8b7e2d68286089821a18ca1aa315a37d06bc1ee06980fa332800a2dd828209e8b5a09881ae1ec87820b482420bb41af07b81a603e800a2dd828209e8b5a0a181ae1c9830a4bf41af002828e0028b762d681ae331828209e827e3f785f27b0a6c67aa41af0028b760a0827a2d6828606b426307b81a603e800a2dd828209e827e2d6828609882e60a38d1e1c9939a0c2c53e06b42e709881ee06980fa4b89fbe14f87264bf426307b81a603e8cca00287b209892e20b9830a0fd84121c98b760a08b5a0a192fe14f8cc6829430b03e8cca4c487b20698b7e09e8b5a0a1a1222cf90220bb8e5626e87864a2825a73d92350b9c27a09f82860b99eaa7bd85e27be42e70a0827a09f82860b9830a7b385e27a9430b002827a09f83c610a92fe7b1876e0bb42e70a0827a09f9eae10a9ed1098cb760a0827a2d682431928cc63d641ef069800a2df8b760a0827a2da8b5a09081ee09894464c787721d8828e4f0a6be51a426307b80fa09087b20698cca002828209e827e09894364bd828e0c88f6651387821db93929af9425098c1ee03e82421ec81a6332800a0a0827a1dc81aa1d8a56e0b482ee098828e7be8656491a6be49642d309e82860b1c21a1a542630bb84ea4ed8f664f241ef03e82421ec81a607b802a09f8286a41827a0ec80fa2df802e2d69c923158e562b8821a0b941ef09e80fa09087b2069827e0ec8cca0028b762d68c4e32e81ed090c1a6332827a09f82c609894365118242002828209e827e4bd828e347939213388ba345944e3d9810a30c42c70698cca0028b762d68cba07b826319dab0d08bc21a3d241ef0a0827a51181ee5108c9e10e41a700a80fa332800a2df8b7609e802e2d682861ed87ca0bd81a6511853632e81ee5108c9e87ba2461609fad069c53603e87b609e84e60a181a6264800a1f2822e2d68b7632e82360988c9e14a9319098c0fa1f2800a1ed822e14a931d08de1ee177a245069c00a03e87b61f2822e2d68b7e0698e562948cca08d8ece14a82ee4c79312a358f6e372931908dccca399852a0bb422f09e827e0a1828e1929f462439ead069c1a603e41ef50d94423db9445069c27a1f28286063c21a18c40fb2df827a00b8b5a0a181a603e818e2928e3e39585bd063cf8e03ec00a06982820a1818e1ba829e2dd827a2d6887a09880fa08b82361d69f261018cf61a640fb00a82820a186ea2df8b7609e802e09f8b5a07b851e4e680fa1f58de60bd9426177930d03ec87a0a0827e23680f9098c00a06982820a1818e1ba829e21e827a098928d0a7c70e1c09469098c28209e800a0e98b5a2dd82533e28cb9063c18e09881a60028b7e09e8b5a0a187c61ef82523cb870e1c08e56532946aa9f8e6a49f825a4b342630698b7e09e8b5a0a1818e1ef8f2e39587c6292418f0028b760a0827a2d6818d094c00a0a0827a0a1887a7dfa1ca837928e16083f61ef8bcd07bc2820a186ea002827a09fa1b68269ffa7c9845207b828e4e685124bf423708b81a600287020a082861ba827a00b86a23799f621f5859a03e8e3e79a422f069800a1c0828209e802e0a1a09a7b58582166a0b278287d61d68e3e21e41ef09e828694e41a707ba676069813a0028b760a08b5a0a1941632e8c9e1a641ef069813a0028b760a0827a2d6941632e83a61f1812a3518f6e8da9401069c00a2dd828209e8b5a14d818f33183a5062c02a0c280761504173a7383ba677413b04e8cca67641532d2a68904ec13a569815205c940e0608786a73418300aa64905ce58a5a89baa46881f608b802a96296a2503a64a96296a26ea99061b8999e1cb99e6002878667aa4a24878dd696c99bd054c25a5a8413b01896a2962802a503ab15045c02a))) (q (q (ReplayFast.packedGroup 6 0x3b802e3de814e012a64a056e58256a414f9a0813e8e9881a17a8b4e2d4814e1a18bbe04ea67e8d186fe06799c6a76920e44f91fe05699a9067c02a04e8952002a68204fa3a620685ea2d38b5205386862efa67e8d1828a00b86fe1c9815aac5819e9228f1a483913e47f8bfe564419f1bf911e445904e482842296c84ee0b4415b0309c3103bc13e8e9881a17a8b4e2d4814e04ea67e8d18cca1bf99ba677815a3de99e203b8726086a09e47e920e66699ce411911a4949d3a66b8722663415b00a802e2cb414f00a802e3d78b2d04fccc2332800a00e813a053813e08d82663d7819e056821a1fa87820f88f4a06f830a3db815e668a922670430b677a6ca18899010bdc72614642d3332958e66698f20969d1e5a2426700a8cc200e800a04ea67e053813e08d82661ee802e1c9821a0b1a64a0b48fde3d281be56394ee1d08f7a56b42d308687260b48a0e28282d66bd9bc6701863612e42d308982160868726098a8da6be9c0a06f958ea3f94ed099c00a7eb9c1e708a1920fd8262841423704f814e00e813a99f8cc21f482667eb82f61f487b68ab87260869e9e0b481be0c2a3f28c091a2562846208d430b147852a06a882a5d742f71f48cc200e813a99f82667eb813e1f487b68ab87260869e9e06f82d20bda3f2468958a56b873656342f7147852a33942d30d18122750426700a87d21ed813e00e813a99f8cc200b8cca067821a0b48d3a164826656842d300a803a086819e1f487b604f813a99f8cc200b8f6e34e859256a82670489c49077c72e663415b230819d04fc03a330813a99f814e05687d2891819e1ed8cca0de813e2c5812a88c413f82e800a2308d3a666a6ca3b9813e0fc856d067ccca05c415b002a67e6f69bd60988f59053c03a002813a99f8cc233287ca1ec86861f3814e8aba19213b84f65cd97665dc977a0f6a392585811276e414f00a87ce1a187b21f2800a04ea67e330802e332814e5dc99de13d83ba8598d3aa3585922308676067999a663a11a1cb85f21a899027fa84ae822414f1a187b21f2800a04ea67e330802e2f88f6e19d977a668999213da16606087325a9403b1c9803904de1d60e2403b053852a05387ca086800a00e828e04d815a04881d5056c1221f487ca3308cca002815a101924a4f1415ba33952654b951a54a812a8e4414f086800a00e81360538cc23d285b2172a5fa8238676a96403b04d814e330800a00e815a3d687b21f38fde495868a19d819f332a41299ba6020b4415b00e8cc233287ca1f49f527d791522c5812a7d2403b086814e3308cca19182c60779de616e9faaa9691a200e87b61f4851e04a852a7e19fae06aa7262c5901500ec14e330821a0b181de77985ba7eaa3b2a9681323899f120679c760d4802a00e85da06f864638c866642990ae3f58fc2401815a0278266266a1d6395869e2d390e6546419f330814e04d821a089800a06782c60779f1277985ba7eaa3b2a9691a20518e2606f9ee61918cca0428126757a72610c8e6e0bd8e562ed9fa2365835655f84721dc82dd0bdca52827a3c622388890b1c02a00bab1508bc5ba7bb41df04d800a0868cc24f181c606f9c3a0488f49067c64627d8a1a6cd9aea07782f504dc14e0b58cc2002a39e91983e2006821a2db8c8a04daaee0678226090851e45082c608b9b3619d81de6c882f706f93c50b1c00a0bd85b219d82c50bddaf21049af90b1dba21049bd908bdaea0fb414f00a814e330802e00282c608b87ca1eca6b63f7821a3d2859a1689eee0f5a64a00a87b21f28f5e330802e332800a3a9868a1a1867639482d2265898e302843a4f1825a0bd82ea0c243d71f2800a33085a27bb859a1ec8fde3a9868a1119f127b99fa21a88d920f595c5111c00a4f1815619f443b7c49fa27b08d920ca84710b4c42a4a1422f0538cc200282d208b42ef6c29b360ff9b110b4ccc205382c600287b608682d20bb9dc27729dd677986a20d8e84a68b8c9e68c42ef3308cca69491522c5812a9ca42d30b4859a16c9a52101a0950b4c8261019e061609e010b1c2d20bb87d20b142ef002822f9ad8f5a161822d0b4c00a1f287ce9ad92560868445053ccc200282d20bb83621f287cea92821a053a6ba10e84466d08241111c59a4359e3110edb461669afd053c7ce0588f520068b6e2d3821a10e8a1a2a8814e00a8a8a27d821a1f2802e3328e563a986868f182a600d80ae6ab443b0068b4ea87824110acbde096a1d50d8c2ee0b48cc2002842a0d8843a0028cc210a83629b587d20bb8f521f4800a0a38cca0f8821a14482a6799443b9b587d2388a8d63ea442b08683e60fb842a1619b1e090442b6c582410fbdae609043e76c89b1a1619ae90d8c21a44990210bbc7b61ec87ba0b4a39e330800a0d882ee08982160f3821a40884126949af90f3cabe4508a0a12faa1d0d8ea221e084850bbc7b61ec87ba0b4a39e330802e332821608682260f8801a1a59022129877e2d38b6e322aa1e39591422afa3c62859b36) (ReplayFast.packedGroup 6 0x11b800a1a1a3a652083a68d583ea2db86860028676230903e07984ea63b990e1d3966511bc00a1a1a3a60e983ea2dba35645a94828628676230895e7fa846e63b990e1d3903e59942335a799e21d3998d081c87a8a541cb999892e044800d04cc3da8e9837a97d8101003c02e1508f860b18132049800e0118dee3c883d2499400f00283a63e1813225ca94604982c62a39bba072841a91684160039c5aa9281ba0e19dc5072c00a0e98f8604c8972a51812600b85420b18a8e6ee82061039d826ec9cda12aa8ae13295a256594ee56b95aa566a68208c8eda07244cb06e81c678aa136087868607a92629fd834e37844aba92819606e9e2a0e1c21ea424197065958d081c00a0e98972a51897a04982c62a39bba3e1800e71d84aaa92801a2af8b4e2db820e208a1aa7799f960fb89ca06e899e5674133002812e0b681320819f9904cc00a10681327c242db89c9f6a104a14d02ac00a0e9892e02a801a34082d902ac12e00282c62a39bba00b8f861d980aa0e184dd02ac00e00287260e982820b19b7245a84b6150842646194821f9868602a841a104a14e75f85d208e80ee981813a0fcc79226840ab00280aa89c8207103a17902ac00a0e9916a1099b7202a800a03b977217484f676040ef25480ed003c00a1c983a60a0800e7c482067e683f213b84f635c9fa66dc916a1509d5e46185d21a189525d943f300382067e6800a1c982c62a383a60a09bba04e84ca0428b46153848e0e1ce060e1806a04282c60fc80c61c4851622a88921878a29153dd5e04e9f127b0843e4b29fa21748b167eb854e370a5da559454f096854e2529691174c00a5a7990208e8766520454f2c5825a7eb968e9818dc241444cb1c9800a0e9820604b9b720b6cf8a38242070039f1200287260b18a8e0e982826ee850604481267579c76081813a25e8972a5184aa07a82da1a1918512adc760878ae2779a61606e9f96565a95256442db00283a66ee81ea1b6a7f65208dee08e842e0d69615081c2c600284ee13d82061a19265081c2c67d491860719565003c00a1c9800e105887a7df8f8a99f813904cc00a105887a7df81267da8d8a02acf8a04e400f00287260e9828204c9c5a049810a2d19d5202a800e1d9948208e969232a96a5003dd527c2916aa4983ea7c5892200388fe13298fd02ac726002810a75481267c283a60a0868602a80c24618512207916aa499f067c589228d788fe66c413300287260b18a8e0e982826ee8692081821e07a8766520813246186861744133109828212a9b7216a9eaa7c58132050805a2fa9ef617c82da15345d302182c6002854204b9d5208e94ee58596920228ca25a3897a04e420777181ba91641038de878e0818101173ce6e145863d171c5c61cfa45629daad1171d306a60402b00a941d169c02a311454300a8541164c02a2cb458f00a9089160c02a164457f00a88a515dc02a220455b00a8ed1155c02a921455300a89fd07ec02a07e453b00aa869146c02a8d6451700a91e9144c02a996450700aa41513cc02a3fe44e300a875512fc02a8ce44bb00a8b8500dc02a00d44a314d8049121c70e04e44531c3870a5d7444b7159ea60cb9ed1111c41a1119cfa0c59c9d111c3460c6a01910ec43a7e8840283e443b106840a7b8434b10e834a289443b7ac83327d0442f10b9f6e112a15110bc42e103841a860442f7e884167c344230fe9c55101e13686083327fa43f304b8c666b6807a38143ef7de9faa1059f190f5c5c67bf438b0c38ada31842ff0bf807a082437b33c80090c7c6d61f6430b096958d0b7c726332999a67887421cd969e468998d0a2c72619842678259ed21669e05075c9f62858ec5067c02a00b90d1065c70a56a413f14d8cc1012c13e0128266053c02a00b85ea8e98b4e2d48b2d012c21a053800a0a287ba1f387260d88cca454819e099804a04f82de8dd91a20ba825a4f181d648c81950bac2ea0c742df48983fe3eba6de1a89e1e16ea11d0a2c13e8bd8726006419f09987ca1f4819e04f4267206813d053c13e206814d067ce460aa414f04f814e00aa3a617a8b523d7802e8bd8b2d053c04a04f8cc21c9814e067860a891414f04f881a05342372db8929053c72604fa83a04f821aa1787ba1f387d21c9804a8d18cc2053a22a84da21a8909e5e82e842e17aa3a6168899e2d48bbe86985768dda60292d8236044812676382dea33826508de23a88ca22e2178722698414f08687ba1f387d21c9804a04fa346330814e8dd91a208d85ba78a9e827a29e1210b85ea8e98bbe0c39e9692d828a7a3885e36582d3142919e309428b7a081120499d460b79c4a09942371c9813e8dd91a208687ba1f387d28d18cc2863a2be8aaa8f6840842e17aa3a62efa2de92d82368b481120b79db6099c23a53a42372178d961c895d5053c14e16e858687a419f067881a8b9419f16e858a7a791f687b414f7a69e461629e5d03bd6920969595012c02a04fa3a620685ea2d38b5200b8b2e00a87ba)) (q (ReplayFast.packedGroup 6 0x7c0d2332808a1a197721f28726007805200284ea64080ce91282dd033dc1270382429b4408b00780ce02284e61fa40cf0348cca1c9999a0b7801e0348cca1fa816614b990206a81dd022c01e014853685b401f01287261ec872a0348cca009969e02299021e0801e678408b0348cca1c9999a07c872a014800a67790c666e405301280521c98f5e33280d267786fe666815e0b783ba678819e348998e00786461ec86862199772672810643f910e0348cca5dc82c6568853600299de00b99ba2b58caa02280ce66b8a62073897a0668a1e3988e0ea508d0d033c8ca24c88ed022c0d23328089007c0d23328d2266382c6568817e14d999a07c800a6778ede1bf801e5dc83f219499ca07b823e033860266e90fe47e84d238d82aa022cc1231299ae291808a24c9d3107bc0d233282c6568998e5dc86522c48e5e14d99de6668ede1bf8fee3fc8ffe42d91e248b825ea898f3e0f082be33389a61358c4a8f799ae022810a709401f07c8cca034800a6778ede1bf8c4e349960a38da992672820a1ab8546152801ea948fee37581ed007ccca034800a67794064ff86fe033a63666e99ae2b58caa13488ca24c91fa0df801e277420b0348cca00299de1bf90b247e81ef13499b9067c0d2332800a677815e0ee999a3b78f5e1bf99029b2845a42f90b241291fa66e8caa1348e3610784ea10d83c9057cf5e38c804a0348cca666998e1cc81f200299de91283a2640a6ca09297720b184ea1ae853681f86521eca075034c72607b804a08280d2088825a002a44a0e88f8a05783c61cea0ee1ec87b61dea09209284ea067950907bc20a012800a034822207b824609682f22c486461a1868aab0950a13a95650bcc0d208281ee0888246096800a07c87b2067956656a90c656542471ce918d07bc04a1488f8a13d81ee8e9868631387ea48e8e02130a6a907bc222034804a34884fa082800a07b82f2091977a32a97650bcc5223e282f20c89c0e704824113dc222034804a34884fa0828c9213d8ada09186620bc43231ec84a60c842f31488f8a002a6d21ec83224ab889e0bca75672244f78f281ed091c6fe5df977aa3c93222b28c4107bc5223e2868631381ee0ec87ea1308245082c04a034822213d820913ec7321d0999513dcf8a002802e0968496912815ea2e83c613d853638c958a092950a0bf89cd13dc68aa009102156420b012800a03482220968496912815e0e883c6912815e3e2800a0b1853638c958a092820a2739509125c2c656a8f6656b44371a18d25092c68612540530098051088c0d209682c656340d3034805106fd9a23db8b929128139034c026012405303496a60148cca5a7800a1c9968a06f96aa39b86760889666171813a950968eab3969106fce3201440d35a98052332969e3d98e325aa40535a480d25aa800a5a99686332969e1bf8caa01487265a240d300287265a296a63b7804a5a486fe9128e660e8966620a83c60348e36134920e45181be5a68ace073968d06fce663df802e4e78e4e15f8cfa13887b210d40d30128b369fe94ee08682260349692a4b881e8389e0e1ec81be82d40533d9805274e4223332969e08896aa3d9800a1c9968a092968674e921e375a5b25a4424b3488049088ccca5a782c653b8a4200287265a2a44a341813a13e9695076ca7a34b8d7e350417b21e9bf900acb9621b8ad1009c026468872600b8b06086822600a8a568c5416ba628cc5036c00a012817a03694fa05a96063e081d905ec0da53e816a58186fe00296021c295c61da8179036ccca58085162b280da04e41db33093c63de8205036c0da16995c613d8222510960205a96060928e3638e8f7a399849257c40db16995c613d9602002870a088944205a96063d781da55f845a43086cea9480da57b8b2615345a705a88c258144f7088944200296021c287320128cc24f1a24e1f084873f88205088c16a38c960505ad6021748f66002804a579816a51086e219d94faa16957e1d4822257181f2431422305a86e253e94420128676a16957e1d4800a33093c61d88486893416b1748f6600293c62b2816a17794f905ac5d205a820200293c6579804a2c281f69d0822255f95c61c284f505ace5e1748f6600293c60128aca3b6927617894fa07da742169957e57c874a05a45e33d98aca177cc5e04e45d333285170b195f614594421b896ee19d8e326a985d21d8918619b997233091525f48752886865604e45d3145944219d9a3a17499721dc804a9cd45d3145944238c9aa61b896ee1d081f26a885d200290c66a345d36a8800a04e870e153c04a21e4517012800a6a8848645485165bb9a8e21e9aa233082063de9aa6a209409145daa26ea99726a38cc2454851608184f63de9aa5145daa2121800913dc87a2459409137c70201144cb1c0870e69144ab00484aa0fe83f66c944ab6e984026c3446f12a846e86044ab0fe841683e446f102a085098de2a11b9e766be9af6002a3a60988f4911bc00a103a3a677943a7) (ReplayFast.packedGroup 6 0x599bc26ef9ac639042d701e8306a6382fe008812e36e8d11099d512543873253841b319d81d5034c00a00e928e0b18cc23e1800e9bc80461c0870e57e95ca2c58762ad188ce1a182fe0e2952d02fc1d600280be8f28bc20b5804a39082363a281ce20840bf06c81d6191831601282261f3a3ca3c189c69f5868606b80be00280d209981ba73083f673740d31c9801e00285ca167867615b908602e40bf1a187b21c9801e0e8867602f856e0558e3a05980ba0349dc27789dca0d686a25e643a377a81ba71e40bf1a1867615b80ba03481ba7769de202f886e0d697a50c5c1d600286862b682d70e883160b581ba1089c590e8c3a20ee81ba4ad43bb4ae83f672b43a377481ba7194317103840299742d777183fa77041d73309c1a012821608682260758ff63908bc208d9ac62088a1695041d71c9a3ca089821a085804a00786320b58f8a075880e479426778b83f678641af2ec8cc64408216086822606b8b026159ac506bc7262ec8cc631c8c763c1804a376801e33282661ec890a19d856e06b8ea605781662c59285099c72631c8c760028cca1fa82660b585fa15b9ac61dc9b026f78afa6da83c61fc4267007826640886320fd9b2226a42ab3ae8a2a1838461052c5ae003403b1348039040cf8a012403b00c80fa0078f8a00e403300284e61f487d61f1851e12585360b1852a3328f7a040814a04f82de07d812204a810e10d83ca00c81f604383ca08e812a1bd82ea2ac8ef613d8d3e0e884f211d967900cc2c600290163398b0e405823a0ba841e13582aa1cf84765b296ba00c96c50aad67e1c2966d052c536330852a00281f6048810e984a70e4ea84f9040c51e1f187d2052a60204083e1052c5363308f7a332852a0b18536125851e1f187d61f4800a048812a043848a0fa8b4e2d78b6e0aa8c5a3ab8e8e3a6a3560f8a9260a081fe95c844a0528aaa4aa971a3d5a2ee0ee82ea6aa94c27029c1611d8061052ca222818a12205814a0508b8e16b844604e806299f8316114846a7b0444b07fa356a4982821168f564aa881605085ae49942ab002a356a49845e0f882c607fa5720aa844a3d5845b5d182ea705444b8f488b60e7844a00582ea07184590aac1fea4982aa6f4895e0c080823d5855e22f856205d839e16b844a424801601882ea71a835e11da2d90bac2ea4f1825a45444fb0cb8c2113dc91e24888423748d3513cc1f60f283a208e84765a044d75c0870a5b344d33e28cc1125c52a8e9445b2eaa2b90c5e04e7e1831688644537639d5e0c59d69112e1fe88c841a7d241f707d89ad0f2e83e241841a0f2432f0b78b8e11183f2112832e1029ec110dc6f210d840a1069edd10de0f61009f99107c9f20d19f710fcdc561029c750f2cd2aa0f43a383fa28e1009fa5082e9261b683e107dc1f610284027e141f77b6841a83941cb1a187d906fc06220a968a1d19989068cb528bb4197a2e837905ae6626664133294816902ac4525de400f14d800a0078f8a9bc87ee1a18132003ab468e9928e9f781c9003c01e9bc8536002a3a64a3a7de0a683e202a800d04cc13200785363e287ee1a1a6f23e182c6002887a06fa8aa90d87828e981960e881a24df82fe2ab41bf0078f8621e813214d8f8a1fb86860b18a8e00283ca19d81bead182fe018a3a613a81f667799ba4c28caa3c08aae6d39fea7fb81ea3c1820907dcbfa096849506fc01e14d8f8a1fb8f8619d887a04ca6f20b1800a06587ae06881be66641a31c2a582677413300785363e287ee1a1a6f23e1800a00b9baa0688fe698991a204681328e982faa2e8aae4a3937e0f28b464a8a6bd018c0623329901018c01e00283f2599811a468806207d990a980956663e8a42107813a3dba69245c8dd6940879e63c441f0fc9666046801e18943f309682c655943c325e89e10eeeb0e17340333db803108dcb4e08d437f1768ca509cc32a09c402b01080290d2c61295e43231f286dd0bcc02e14e42df2e782de7b4841a82e42df100840a7d442bf0af9b0e6cc84166c942bf0af840e1069bb50afdbe61049ba5097c25e85e42ab71c834a0aa84460cd835e7ab42ab1119c727188332714424b0aa82be0929c590afc4121059c650aadcda71d840e743425f1069f09092c41a732424726081d9090ce122a78e0108fc91223442231b4aa4905fce2e3be406f031a72201b40bb02e817e787859e78b417f16692f1059c17e059420b2b8a9e507bc4f28c1855506bc01e06b8ea604141af007a72aa9681ad077ce2686a41af06b9dde7e785ba7d241af06b9e9216d9e5906bc5b2172a23506ad1668fb419f39f8641057c1ae7cf815e87c417f05f9f8e1689f2905fc5ca166a1d9059de3e775859e7a141070419f9e7cb85a27774107041a1e61669e91057c5ca793410716785ca79040d71b1a465034dc4e71740cf145825a036408b149897234680d63838e0a31d9429014c93a66e401f0128f8a01280d2014808a191801eab082de332872666680265a7873a9129901)))) (q (q (q (ReplayFast.packedGroup 6 0x254951e067896a2088c5a545842e057886e1039f05068c1860029f727c49f521c284ee07195121d99505062c00a0ba8c82061c1860cf9025061e1360d19f11056cf8a3de8f8e01381020198032028800a0af9bba00e81ae3d787c21a286763ad8e9e3a48eb2520815a16f818a061821e0a4851a07a85aa04b89d201f84da320418703d870e06884723278185062ce9e04085be03d8eb60af9bba3d7a38e965a92a13682da0ba8c7a1c381877dc859e86f415b040926608c81a205640a318280a1036c29a1d89181028c04e027c10200c87da024e2f6aa7404f024810200c82721f6804e1dd877e01980fa0ae80fa06b856a0624093013806600c810206b8b45013c2723e38032040806603e800a0b182fe013810a04993da02480c28e9409303ea7b2386aa32069846e027a08a7609fea85c84062e5885e0248942903409f0fe8d9675d92ca7f240938229d827fa80ca115805e2f980e23f49cb1013c032040806609c80fa013a3468e9881a900404f0bf803204080660b182721f6872a3e380fa0028f5e3868f8a028804e098a08a736a172036804202795ce57489524f681122609d8223d80ca01580923ec8fca03884660f1a18a36995be3d0871257695b23978af5027c0fa386a172010a08a21b886286093da8f7836e04489820c39fea76088f601680ca115834d013c03204080fa38682c60028f5e0c783fa6e3a0ba6e19cbe0d2835201080da13b809e21b8862215886a83e93da8f7836e04489827f29d7623d805a0238fb28e58fca0b2804e039818617b8d9e47489ed027c2c6002809e55c8fbe46190aa56f870219a40a300c81020b1800a3d782868559d0e071835203684ee0e294f202795723ef8782461877242a95da56f95b207c80a219a438b03e8e1a8998042835886e218a27e4f6a3de0db8112260a03a76888f601680ca0d3c08e25680e10d2e0ba0719cbd0c7e2660fea0f10bfc2c63e38f8a0ba80090a1c00a040a2061278aa509cc10200c806618280f9098dcda071a135091c1da11b84161028d7a82041db0768d8a32b41db89b8d7e85341a7855a27e768827280e415f855a27e359a28d050c05e05740f335e8d96855403b00e80f2389803200281020919bba0af9c8209881428e6a576087ab0a1b9aae21c4860e15481a6076834a21189b1098c10200c80f2389803a720822a2b8902e03c8902aa7424700c81029f7902d03cc06603c41db720822a050a84503dc0f6a4341a3092842e0f4835a0d39f123c29f19051ceeea9240f70fb841a104a15d03cc0f20a182fe1f0810200c81820b18cca00294820af9bba03e86863ac8f7a3e285d63a48eb619d82ea919826296e81a203d803615c84fe2d8824a79281ba3cc94e254c874e54340f72f6800a03ea46610b82be6ee828600885660518a2aa4a81da0f784ba210883a09189820e780c603d8139076c00a52081e60e9828e0f5832a7b041a32a48b422078b4a2d38b5279283ea15ca8120518d3228a88a22218f32076847103cc10200c82c60bf87c203e800a0af9bba0a18142083821ea11803607486e606980f29a1867606888210bfc03204080fa0c782fd0ccc71678a9d2a84d43171038ced0bfc03204080fa065801a2db9bae15b4247300884209142db58b8e3a58840f703da05e8b1802a8ae429305b85d509bdb320ff9b0d097db72381422f08b825e87a859a7a6425f172859e791422f7ea9de61689f31075c05a21b804200a809613b826e3ec41d3008aa0600641cf007821a3d6822e3d2413b003813906cc10604e41af09e828203e41a7a528abd067c2da09784161039f9905ec10600341670fc841a1009cbd057c332687413f02b8c06003413305e9b421069c1d046c12a29641070699211034cc8631b80f902fc7e200c87d902bc14a0508f2e003405301499c9019c13e002806608681d68f284d21f9a7de6ca821e08384aa6b180ae074868604c81268e380c647b8cc502bccc20038cca00b8066087820e08681d68f2800a0b18a8e13487e6011a7de1c0870e4a380ae046877e3b0877614182921a188ce9ee8b1629b8aad02bc2c6968800a6ca9ac60b187661d88cc23318bb21a182fe3cc8c8101edf0a0c99eb9019c0661988726330a7de3e287e5019c1d602f80662f080ae01287ce390802e08d807a3c18ea6226857502bc00a8f284aa6ca806602f8bc233180d208d80ae20840670b18cc200380be07580661a1810a3308f060898a928f285be06c857215b80223e288c2ad180c60f0a79e0738c6e1404067075a3ca96e8f063308316009806619d856d019c1d68f280be1a18f06330831600787ce05787b2059802e332a5ba19182c6042812606b8e0e0418c6e2c58cc6019858e0318a02288a941019c06601a84ce405819e263431708a9c820b5c5be00341b3181803a1f940d33c1802e2f0a9e63318ae212f9ac502fc1d61a181d68f280be0348f061c981b215b804a00987b21f38226085801e0b1802e19181ae0b58f32544950e099853e) (ReplayFast.packedGroup 6 0x7688dce01c40030048532000a155029c43201b409f004836e80ea7b27438532855830e352833a8a38dc2022d0ce081407b004884e21b8822899407309aa28d01bc50a9dc82cd013c01200fa272352a27e38188722e68ad2123a039012c03a00dc0121fb402f004916a351402700481c9000c01217a8b522d3a41e8e9881a8f2827a000a28689f83fe076a0d204ea83a0fa819200b8036a5ba20216285ba86e802679c4003004a346907a3a68f28002012804e89c8d96217806e743810a48c81a501bc0128d1804a0c381d680e836688181c64c5404f004a3ca8d1804a8e9830e90782460ffa0ce237804e0479cad013c01217a8b8a042923275c81c27f0404b004a2660ffa0c9000c01217a8b8a2d3a3468e9827aa0e83ea109819200d802e042a96e48c8002897a1fa765a02e365814100bc01204b84b2072400300485ea2e28b528e9830e907881a8f2810aa5b923200081a689c400300481da04e802e012885e2378001012c0124b29d9900bc012810a00a16285ba7fe9df6009c55e8bb40032f98002307401700481260488026382800a9ec80fa9999bba0af81ae31290760058c3a3a98ea23a18d0e045806e03040270028e9a0054023004a7d1005c536005401f7ec841a8b840170048c4e8f7801e0b580fa30b82be6ee80163ac8e9631280220588e0a25c82aa0748849008cc4e8f7801e0058eb200480fa0b586d69bc401f0048c4e8f780fa0af9bba0058eb2083821e07aa7f601340170048c4e00ba3de05280ae0058e8e3ab8df26ee82be0078012083821e07ba845007cc4a72ea685005c012313a3de00584921438e6e04f4017313a3de005801202b814a04f80a605d4017004814a02b868205d4013004881a036401303d809e002806603b810608680127bb87b23f7804a1c98f4a00785ca01c80f208980c600980ba0408cca19d868615b92869048b622db8e2e2c5802297183060228972079807a0054013002809e01980f20868226085802603b81021c9804a19d819a3aa8ea6a96a3c6090a6b6a4680122af410703b802e1ec818103dc7ca03b40f320482ee10483f66e440c708680c603b8ea60488102019804a0498e11031c7260b180ee1f2800a02781020078676049806601280723848cb69048022031402703b80ba1ec802503bc00a128809e03b806607340ef085821a0898726128809e040801e1fa804a0198f5a3d285869adaa5a1dea5568df8236077817e2ed8596090914102ec0ee03680b903bc0ee02ec00a01984a202e40ef38d800a206a3a68f2852a0278102842a2e60ffa19502ec09e040925602e925d035c3920ad40bb027810249591b628f409f00280ba02787260128522a2e409f1c983e202e82521f2801e33285260bd82c602780d608682eaa3940bb0a28102007822202e87b21afaa9e8e783e211e8b4e03585ea0868226085818e0f3a8e640884120f940bb040872605883e21fa847a03580ba3a98e0201240bb0068b4e17a821a00780ba08b84120b940c70ea80c5036c10205340cf2d383e9030ce263a98179028c976208409f39b810211f848218b90de46f401300780120868f4a166826d009c0ce0198f5e002802e15f80260278bd2028402700b8f5e34e8ee6a358c7e0308f5e6828d3a2a58e66033800a00b857e15e8ee6138858295783e2019a4ea036868619d87ca3028e123f7821a3d2801e00981262638f32099825a0559621036cb12033c04a3d7800a019809e20680a309e8d3a3b9a8d631f80a1030c81a028c5928e9409f3d78d3aa358c7e682801a3d78d3a2ae8a9602782f208a409f93a887a3d79a0a34e809e0a7870e1c08582968409f07d80fa1478f5e6828e3206f40531328139013e39e425403b0b18cca02780a2013810200c806606b800a042812603087c2aa78b4e3228c8e32182b6248803a6ee82be0678b460e1810605e81b203b8051030c032019804e028810206b818202787da18281020028032520803a061800a0408032049819e0af9bba04282c63328f7a3e28e9e19d8eb63a48eb20ba80f613f842e031a79e03080da033851624d96e5036c0f236589527c485c208c40c303680f23659f1276085c208e9691027c686013809e03040db03396d9030c10200c87da028804e019800a6ee82beaa78b5e2db80d232380da065820a1d8810a8c98e9a04f80c1036c04e04080321f684a60ec8e9a00c804e04087da1dc84b2019aa9e3238c8a0348b6e028800a0af9bba06b813e03081fa2af40c32b78126030819e248839d028c2c633281a20568102002806600c80a20af9bba092803a0138f8a1a187da0ef83ae3a684a60368f2e018820a04b813a13b8ae2225821e0ba8331068c15a013810200c80a200e81a21df824d056c04e0408032028803a05683da068c1968d5a619062c25e04b41872ada39d056c04e040806600c80a206b8f8e3de8f8a05687daaa78b4e2d780d20618a6a1554187002824a06282ea061847206881f209881c60c541f354c9526546913a)) (q (ReplayFast.packedGroup 6 0x5a940436ea806601580120de803a468800a3f9853614a82fa0108702014999201880aa99f83c60b09fca8198256a7340430048041015c01200299a25b291a267e9baa3f9837a64f853614a83625e682fa0a382c27b0404f1c0804300e804500fc0121f9402b10580fd009c03a522401b2a18515005c0120114003004800200c811a0814003004a156006a28e000802601080160ed83ae015801235b8eb28a5402700080260d98049009c0120059d0e000830e009802a768a156006a28e7dc80fa00f804e89f826a2e6a266078884e0338821013c04e0158001013c012855801a013a28d000c012009802a768a156006a28e1138002016a27e057974e0d0832a0d683567dca03a743a2060268b4a035405b004a156016a03a0179d0e01a831201c406b004805e743802600a9da2855801a8a3844e000974e35c812689c405f004802a7688026855801a8a3844e0008326013974d016c01200980026f99bee1aa861a2d383ea03e4027004801a8a3a156009804f35b804d009c0420168026015c0127dc8016743803e00a9da2015830e855801a8a3844e0a5a2060e0833a80e40270048042016801603e83b61298025016c0120109f72006a28e855802a7688002016a27e0d0805e89c88fe5f1a93624989225eb89fa2a497be2528b1e145405f0049f722e6a1560d0801a8a3802a76880026f89bea24b8126743805600f826a89997be23a910e078884e21d885a01e881e017808e06e81b679d914e26d8e5a00e8579017cb9a0d081aa3f1405b00480427dc802a768a156006a28e113805a0059d0e015803e0a5a2060048eb2121405b00480427dca1560cf806d010c012855805a80e80420c9832a743a7b289f4043004802a768805e855801a8a3a78240c8fc201a8d72057a3de004a2720e5839a8819d0e225a266010a77901ac01200a9da2006a28e9e0a396415a1561138509016c012855838e89f805a0d6806d016c012006838e057a27e00a9da2855a28e016806a743826a386a26501ac01200081260daa2725eb82b2217a265016c38e004884e006815e89f802a768a1568a3844e0b4401b004801a80e806a0e3801289f8016004801a80e848e00a9da283580ca855843274380560d68076130a24e08e80de3f29056016850901dc012855806a000801a80e848e8359d0e00a812e01d815201fa266028808901fc012000a15601a801a80e848e8359d0e00a812e01d8d3e054835a76880560328432010886e0258fb23f280de0ad823a0d9a24e3d087ed01dc0120d6802a7688056032843223d896a0388e1a3f3a2663ee8042126406b004801a80e848e03e401b004806a855801a0c9831274380739ec9f71006c012006806f74380170498015006c01201a8bee00a9da201780026f99bee021812e225a266010801a02381c606ea20679d837603e80d245a823e01b8d320a88eb2081406f0518385006c01201a802a2fb9da2855843e01780023ec8fca436a41e03e80d2006916a1a484b6893823a1d780e63c988f634c406b004a27e004a156004802a76892ca016cd92013c03a8a5402b044801700e80122968205000c012016a156043801200a800201a805a85585269e4a28e0c08b5e013801602eaad622d9d0e899a2722189da233f88fe65184660faa0d5016c0120059d0e013a26602ea272218806a010802a0008072768805a0049d0e139a26689c88620108d4a89f8e060d6a79212b80a6835405b352a7a2109805a01b407300484e602e802a00084c6381aa968f780f901ac012013a2660059d0e00a8076768806a25f809e081a27e37e8dce01ca15501ac02a01d801614d812d013c53601a80ae004804e00a827e25e8512207404f004801601a802a020807e02d80127439bee0309f7201380f9030ce1a2f5821290840bb00480b725f808b00e820501acc4a72e405b00483520cfa2060dd9f71005c122049805a0058e05016c01200a806a000a79212ba3a603e402b0048d4a80e802a743808a899a6b289f805a855810a4b29da1016c012016a039022c01280e802a743808a048801289f802a743a15602d810a76840b72e58d4a070408b004a03a00a8016743405b00a8122743402b004802a0c9831a0cda1567dc8e4689f402b004805a0008d4a02d808a213802a8998e1a7dc9cba89f88722e6a27225f820637e8dce855a28e1109a1d00ac012352802a218a27e027a27102dc012010803e02d408b004805a0008d4a0258fc6459808a89f802a09d80b789982b27dc408b004808a0048dc237ca28e0dca155000c0120008c4e89f400314c8c12000812602bc03a38440030048c1202b9da214c800203e9f7285581ae74383b6013848e25ea28e09aa266208a6162d385120b883e902bc01214c800203e810a0448189027c01225f8dee0814003002801214ca156352809e89f8002743810a0da9da24b2a039000c01202b800289940af004809e14c81ae2f58e1a25e8a4e02d8511000c012027a27e14ca156000897e0448206) (ReplayFast.packedGroup 4 0xad1a8ae004853601985ea0dd926d000c00214d8cca0098002230851e14a803a01982c6002a3a6048812a043805e008802e01d80160a0a9268d5801e150845e0e1801a0ba9e9e8b59d4206e8201000ccca019803a002800200a8092018403f1da802b00e803d001c1fe0ab800aa4983ea8d58b6e240a67a05b8f560c88051000c00600a8002013402b00a88f1001c00600aa19101ac06e01a81669ef835e10e407f93a876e0094013004972501ec0120af4077004813101cc0120b5406f00482dd01ac0120cb406300480b1017c01235140070048005016c01221e4057004a6f1014c0126ee404f0049f7d012c01203e404700480bd010c96668440330048f5e0098c3e003c00e05c4027004800a010804a21e8032009803a7df928e0018662000c41200040270048032009a3a500cc01200c80420028046012c16a1c3870268f404300e8012010800a012870a011404b00480420028052012804e5a2404b010804a00291a2005870e04e8c9e3db9baa3f9937e01982fa819404b1a1852a012405301082c60c28012002804f1c38045010c04e01082c6572404f004804200e800a0b184de56a40430968012010803a8e9852a522404300480660028056010804e))) (ReplayFast.packedGroup 3 0x1214aa3a6004851e14a80063328002016803a00980660b1800a005804639a807e1d881360a9812201a895e111800e19582ea7d44017332802623080121ef852a0018cca000805a009800a0a98676355800e0a3870e010801214780060008cca01982c6002842a0ba837e7e140130018cca000803a00980660b1800a00d803e00a807e1d980ea1a182a68e9803213a828e0ba9f11001c03a3328026019800a14d8012015ab46005804a01e8052001a9268d586d60e18071005c03a3328026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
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
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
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
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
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
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  intro h8 h16 h70 h72 h78 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35005 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 15 3 (by decide)),(zp false [18,24,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1100,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨Z1731,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨bk113.2.1.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z346,(zb 35 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z346⟩,⟨(R Z1224 u8 8),(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2017,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2017,Z2017⟩,⟨Z2817,(zp false [3,29,33] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk109.1.1.1.2.1,(m.conC 7 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1385,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2888,(zp false [9,20,24] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z985,(zp true [19,28] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1524,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1524,Z1524⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3171,(zp false [17,23,30] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 2 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1155,(zp true [26,55] [32] 0 1 (by decide)),Z1155,Z1155⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 Z2668 124),(zp false [3,9,29] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 41 2 (by decide)),(zp false [23,27,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1261,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1261,Z1261⟩,⟨Z2055,(zp true [22,28,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2838,(zp false [3,53,63] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z767,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [27,53,57] [] 0 0 (by decide)),Z767⟩,⟨Z1412,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.2,(zp true [28,47,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z2970 u60 60),(zp false [9,24,39] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z1002,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),Z1002,Z1002⟩,⟨Z1588,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3246,(zp false [17,27,29] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 2 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1176,(zp true [35,55] [32] 0 1 (by decide)),Z1176,Z1176⟩,⟨Z1863,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 10 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1309,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1309,Z1309⟩,⟨(R Z2096 u102 102),(zp true [22,55,62] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2854,(zp false [6,23,53] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u124 Z1449 124),(zp true [14,22,62] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,30,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1024,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z1024,Z1024⟩,⟨(R u96 Z1607 96),(zp true [19,26,28] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.1.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u96 Z3300 96),(zp false [17,30,51] [] 0 0 (by decide)),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(zb 28 4 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),(R u72 Z186 72)⟩,⟨Z1192,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1192,Z1192⟩,⟨Z1889,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(zp false [3,20,57] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z579,(m.conC 3 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z579⟩,⟨Z1325,(zp true [11,28,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2203,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u102 102) u126 126),Z2203,Z2203⟩,⟨Z2871,(zp false [9,17,20] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨Z941,(zp true [14,47] [32] 0 0 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z941⟩,⟨Z1496,(zp true [14,28,47] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u124 Z3100 124),(zp false [17,18,53] [] 0 0 (by decide)),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1042,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z1042,Z1042⟩,⟨(R u96 Z1658 96),(zp true [19,38,47] [] 0 0 (by decide)),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨bk113.1.2.2.2.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3357,(zp false [18,20,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 2 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1108,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z1108,Z1108⟩,⟨Z1754,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1754,Z1754⟩,⟨Z2628,(zp false [30,63] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zb 37 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u96 Z1232 96),(zp true [11,19,28] [] 0 0 (by decide)),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(zp true [22,26,28] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2821,(zp false [3,29,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z703 78),(zb 61 5 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨Z1390,(zp true [14,19,22] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2892,(zp false [9,20,53] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z990,(zp true [19,47] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R (R Z1540 u14 14) u32 32),(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u16 Z2454 16),(zp false [17,23] [46] 0 1 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3180,(zp false [17,23,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z88,(zb 22 3 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),Z88⟩,⟨Z1159,(zp true [26,62] [32] 0 1 (by decide)),Z1159,Z1159⟩,⟨Z1840,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1840,Z1840⟩,⟨Z2673,(zp false [3,17,18] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z459,(zb 42 2 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z459⟩,⟨Z1276,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1276,Z1276⟩,⟨Z2063,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z2063,Z2063⟩,⟨Z2842,(zp false [6,17,23] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1421,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1421,Z1421⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z2986 124),(zp false [9,27,29] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z1006,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),Z1006,Z1006⟩,⟨Z1592,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,27] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3261,(zp false [17,27,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 26 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),(R Z163 u8 8)⟩,⟨Z1180,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z1180,Z1180⟩,⟨Z1873,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u86 86) u126 126),Z1873,Z1873⟩,⟨Z2734,(zp false [3,18,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 48 4 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1313,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2858,(zp false [6,27,54] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z898,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(zp false [29,53,57] [] 0 0 (by decide)),Z898⟩,⟨Z1466,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1466,Z1466⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3085 124),(zp false [9,39,57] [] 0 0 (by decide)),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1029,(zp true [22,26] [16] 1 0 (by decide)),Z1029,Z1029⟩,⟨Z1611,(zp true [19,28,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.2.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3318,(zp false [17,30,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z315,(zb 29 2 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z315⟩,⟨Z1196,(zp true [47,62] [32] 0 1 (by decide)),Z1196,Z1196⟩,⟨(R (R Z1939 u69 69) u102 102),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2795,(zp false [3,23,39] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z605,(zb 55 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z605⟩,⟨Z1330,(zp true [11,35,47] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2875,(zp false [9,17,29] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z959,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [39,53,57] [] 0 0 (by decide)),Z959⟩,⟨Z1501,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1501,Z1501⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 Z3104 124),(zp false [17,20,27] [] 0 0 (by decide)),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1065,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨(R u96 Z1666 96),(zp true [19,47,55] [] 0 0 (by decide)),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [27,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3388,(zp false [18,23,24] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 0 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z1121 u6 6),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90) u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R Z2652 u60 60),(zp false [53,63] [46] 0 1 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zb 38 0 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),(R u72 (R u70 Z391 70) 72)⟩,⟨(R u96 Z1236 96),(zp true [11,19,41] [] 0 0 (by decide)),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2046,(zp true [22,26,55] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2828,(zp false [3,30,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z716 78),(zb 62 2 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),(R u78 Z716 78)⟩,⟨Z1397,(zp true [14,19,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z994,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z994,Z994⟩,⟨(R (R Z1545 u14 14) u32 32),(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R Z2484 u80 80),(zp false [17,27] [46] 0 1 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3184,(zp false [17,24,27] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 3 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1163,(zp true [28,47] [32] 0 1 (by decide)),Z1163,Z1163⟩,⟨Z1850,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1850,Z1850⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z484 u14 14),(zb 44 1 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1293,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨Z2080,(zp true [22,38,55] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2846,(zp false [6,18,29] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(zp true [11,35] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32)⟩,⟨(R Z1437 u60 60),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp true [35,41,55] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [9,27,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z1016,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),Z1016,Z1016⟩,⟨(R u96 Z1599 96),(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3266,(zp false [17,29,30] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 27 0 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1184,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z1184,Z1184⟩,⟨Z1878,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1878,Z1878⟩,⟨Z2750,(zp false [3,18,63] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 51 3 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1317,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨Z2176,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z2176,Z2176⟩,⟨Z2862,(zp false [6,29,53] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨Z907,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [30,51,63] [] 0 0 (by decide)),Z907⟩,⟨Z1477,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk109.2.1.1.1.2,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 Z3092 124),(zp false [9,57,63] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1033,(zp true [22,35] [16] 1 0 (by decide)),Z1033,Z1033⟩,⟨Z1615,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3325,(zp false [17,51,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(m.conC 5 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),(R Z323 u8 8)⟩,⟨Z1200,(zp true [11,14,19] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1964,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u86 86) u126 126),Z1964,Z1964⟩,⟨Z2804,(zp false [3,23,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z615,(zb 57 3 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Z615⟩,⟨Z1362,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1362,Z1362⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2880,(zp false [9,17,51] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z968,(zp true [19,22] [16] 1 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z968⟩,⟨Z1509,(zp true [14,38,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u96 (R Z1674 u80 80) 96),(zp true [19,55,62] [] 0 0 (by decide)),(R u96 (R Z1674 u80 80) 96),(R u96 (R Z1674 u80 80) 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,53] [40] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3437,(zp false [18,23,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 18 4 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1151,(zp true [26,38] [32] 0 1 (by decide)),Z1151,Z1151⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u86 86) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2662 124),(zp false [3,6,30] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,(zb 39 4 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z406⟩,⟨(R u72 Z1246 72),(zp true [11,19,62] [] 0 0 (by decide)),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2050,(zp true [22,28,38] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2834,(zp false [3,39,53] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z726 16),(zp true [11,14] [32] 0 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),(R u16 Z726 16)⟩,⟨Z1408,(zp true [14,19,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u102 102) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2942,(zp false [9,23,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z998,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),Z998,Z998⟩,⟨Z1584,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨bk49.1.1.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3234,(zp false [17,24,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 1 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1167,(zp true [28,62] [32] 0 1 (by decide)),Z1167,Z1167⟩,⟨Z1856,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zb 47 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),(zp true [11,22,35] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u72 Z2085 72),(zp true [22,47,55] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2850,(zp false [6,20,29] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,47] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u96 Z1445 96),(zp true [14,22,38] [] 0 0 (by decide)),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨bk45.2.1.1.1.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z1020,(R (zp true [21,55] [16] 1 0 (by decide)) u86 86),Z1020,Z1020⟩,⟨(R u96 Z1603 96),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u124 Z3295 124),(zp false [17,29,53] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z176,(zb 28 0 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z176⟩,⟨Z1188,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1188,Z1188⟩,⟨Z1885,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1885,Z1885⟩,⟨Z2757,(zp false [3,20,30] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z565,(zb 53 4 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),Z565⟩,⟨Z1321,(zp true [11,26,35] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2197,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z2197,Z2197⟩,⟨Z2867,(zp false [6,53,54] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [14,35] [32] 0 1 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),(R (R Z932 u66 66) u86 86)⟩,⟨Z1490,(zp true [14,26,55] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u124 Z3096 124),(zp false [17,18,29] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1037,(zp true [22,38] [32] 0 1 (by decide)),Z1037,Z1037⟩,⟨(R u96 Z1652 96),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨bk113.1.2.2.1.1,(zp false [23,53] [40] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3351,(zp false [17,54,63] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),(zb 33 3 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R u72 Z333 72)⟩,⟨Z1208,(zp true [11,14,35] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R Z1969 u6 6),(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2810,(zp false [3,27,39] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(m.conC 0 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1371,(zp true [11,41,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2884,(zp false [9,18,27] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨Z981,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),Z981,Z981⟩,⟨Z1515,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1515,Z1515⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z1094 u69 69),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3463,(zp false [18,23,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 15 4 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1102,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z1102,Z1102⟩,⟨Z1742,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z352 u69 69),(zb 35 2 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R Z352 u69 69)⟩,⟨(R (R Z1225 u8 8) u32 32),(zp true [11,19,22] [] 0 0 (by decide)),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2018,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨Z2818,(zp false [3,29,39] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 61 2 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1387,(zp true [11,55,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2889,(zp false [9,20,27] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z986,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),Z986,Z986⟩,⟨Z1526,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),Z1526,Z1526⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3173,(zp false [17,23,33] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 3 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1156,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u124 Z2669 124),(zp false [3,9,39] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 41 4 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1266,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1266,Z1266⟩,⟨Z2057,(zp true [22,35,38] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2839,(zp false [6,9,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,22] [16] 1 0 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1413,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2971,(zp false [9,24,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z1003,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),Z1003,Z1003⟩,⟨Z1589,(zp true [19,22,38] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(zp false [17,63] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,(zp false [17,27,30] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z141,(zb 25 4 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z141⟩,⟨Z1177,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z1177,Z1177⟩,⟨Z1864,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1864,Z1864⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 48 0 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1310,(zp true [11,22,62] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2855,(zp false [6,24,54] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,62] [32] 0 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u124 (R u96 Z1457 96) 124),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u45 Z2312 45),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u102 102) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(zp false [9,30,57] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1025,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z1025,Z1025⟩,⟨(R u96 Z1608 96),(zp true [19,26,47] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2521 113),(zp false [20,53] [40] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3307 124),(zp false [17,30,53] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(zb 28 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R Z191 u66 66)⟩,⟨Z1193,(zp true [47,55] [32] 0 1 (by decide)),Z1193,Z1193⟩,⟨Z1890,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [3,23,27] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z582 16),(zb 54 5 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1326,(zp true [11,28,55] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2204,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u102 102),Z2204,Z2204⟩,⟨Z2872,(zp false [9,17,23] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z945,(zp true [14,47] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z945⟩,⟨Z1497,(zp true [14,28,55] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk45.2.2.1.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u124 Z3101 124),(zp false [17,18,63] [] 0 0 (by decide)),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1044,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z1044,Z1044⟩,⟨(R u96 Z1660 96),(zp true [19,38,55] [] 0 0 (by decide)),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨bk113.1.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3359,(zp false [18,20,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 17 3 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z1110,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z1110,Z1110⟩,⟨Z1755,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1755,Z1755⟩,⟨Z2647,(zp false [53,54] [46] 0 1 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z385 72),(zb 37 3 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),(R u72 Z385 72)⟩,⟨(R u72 Z1233 72),(zp true [11,19,35] [] 0 0 (by decide)),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2041,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z2041,Z2041⟩,⟨Z2822,(zp false [3,29,57] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zb 62 0 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1391,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1391,Z1391⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2893,(zp false [9,20,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z991,(zp true [19,47] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R Z1541 u32 32),(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),(zp false [17,24] [40] 1 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,(zp false [17,23,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 0 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1160,(zp true [28,35] [32] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z1841,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z1841,Z1841⟩,⟨(R u124 Z2674 124),(zp false [3,17,20] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z475,(zb 42 3 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z475⟩,⟨Z1278,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1278,Z1278⟩,⟨Z2066,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z2066,Z2066⟩,⟨Z2843,(zp false [6,17,29] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z776,(zp true [11,26] [32] 0 1 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z776⟩,⟨Z1427,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1427,Z1427⟩,⟨bk107.2.1.2.1.1,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,27,30] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1007,(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),Z1007,Z1007⟩,⟨(R Z1593 u32 32),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3262,(zp false [17,27,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 26 2 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1181,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z1181,Z1181⟩,⟨Z1875,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1875,Z1875⟩,⟨Z2742,(zp false [3,18,39] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 51 0 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1314,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(zp false [6,29,33] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z904,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [29,53,63] [] 0 0 (by decide)),Z904⟩,⟨Z1467,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk109.2.1.1.1.1,(zp true [38,47,55] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 Z3087 124),(zp false [9,51,53] [] 0 0 (by decide)),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1030,(zp true [22,26] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨Z1612,(zp true [19,28,55] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3320,(zp false [17,33,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z318,(zb 29 3 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z318⟩,⟨Z1197,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1197,Z1197⟩,⟨Z1944,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z1944,Z1944⟩,⟨Z2796,(zp false [3,23,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R Z612 u80 80),(m.conC 9 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),(R Z612 u80 80)⟩,⟨Z1333,(zp true [11,35,55] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨bk43.2.1.1.1.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2877,(zp false [9,17,30] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z960,(zp true [14,62] [32] 0 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z960⟩,⟨Z1503,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3105,(zp false [17,20,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1067,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z1067,Z1067⟩,⟨(R u96 Z1669 96),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨bk113.1.2.1.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3413,(zp false [18,23,27] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 1 (by decide)),(zp false [18,27,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1148,(zp true [26,28] [16] 1 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1781 u66 66),(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R Z2653 u60 60),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zb 38 1 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u72 Z1237 72),(zp true [11,19,47] [] 0 0 (by decide)),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2047,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2830,(zp false [3,33,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zb 62 3 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1400,(zp true [14,19,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.2.1.1.2.1.2,(zp true [28,35,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z995,(zp true [19,62] [16] 1 0 (by decide)),Z995,Z995⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R Z2485 u80 80),(zp false [17,29] [40] 1 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3211,(zp false [17,24,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 4 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1164,(zp true [28,55] [32] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z1851,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),Z1851,Z1851⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zb 44 4 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1299,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1299,Z1299⟩,⟨Z2081,(zp true [22,41,47] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2847,(zp false [6,18,30] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(zp false [29,33,53] [] 0 0 (by decide)),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨bk107.2.1.1.2.2.1,(zp true [35,47,55] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [9,27,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z1017,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),Z1017,Z1017⟩,⟨(R u96 Z1600 96),(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3267,(zp false [17,29,33] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 27 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u72 Z172 72)⟩,⟨Z1185,(zp true [38,41] [32] 0 1 (by decide)),Z1185,Z1185⟩,⟨Z1879,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1879,Z1879⟩,⟨Z2751,(zp false [3,20,23] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 51 4 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1318,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2177,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2177,Z2177⟩,⟨Z2864,(zp false [6,29,54] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z908,(zp true [14,26] [16] 1 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z908⟩,⟨Z1487,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1487,Z1487⟩,⟨bk109.1.2.1.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 Z3093 124),(zp false [17,18,20] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1034,(zp true [22,35] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1616,(zp true [19,35,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3326,(zp false [17,53,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(m.conC 11 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z325 u8 8)⟩,⟨Z1201,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1201,Z1201⟩,⟨(R Z1965 u6 6),(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2806,(zp false [3,24,39] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R Z616 u80 80),(zb 57 4 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1365,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2881,(zp false [9,17,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z970,(zp true [19,22] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z970⟩,⟨Z1510,(zp true [14,38,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2382,(zp false [9,17] [40] 1 0 (by decide)),Z2382,Z2382⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z1090 u86 86),(R (R (zp true [25,37] [16] 1 0 (by decide)) u90 90) u102 102),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u96 (R Z1675 u80 80) 96),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,53] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3439,(zp false [18,23,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zb 18 5 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1152,(zp true [26,47] [16] 1 0 (by decide)),Z1152,Z1152⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u86 86) u90 90) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u124 Z2663 124),(zp false [3,6,39] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 39 5 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u96 (R u72 Z1247 72) 96),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2051,(zp true [22,28,41] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2835,(zp false [3,39,54] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z729 16),(zp true [11,19] [16] 1 0 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),(R u16 Z729 16)⟩,⟨Z1409,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1409,Z1409⟩,⟨bk43.2.1.2.1.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2946,(zp false [9,24,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z999,(R (R (zp true [21,25] [16] 1 0 (by decide)) u86 86) u90 90),Z999,Z999⟩,⟨Z1585,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3235,(zp false [17,24,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 2 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1168,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z1168,Z1168⟩,⟨Z1857,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1857,Z1857⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zb 47 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1305 u90 90),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u72 Z2093 72),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2851,(zp false [6,20,53] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,55] [16] 1 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u124 (R u96 Z1446 96) 124),(zp true [14,22,47] [] 0 0 (by decide)),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1021,(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),Z1021,Z1021⟩,⟨(R u96 Z1604 96),(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u124 Z3296 124),(zp false [17,29,54] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z177,(zb 28 1 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),Z177⟩,⟨Z1189,(zp true [38,62] [32] 0 1 (by decide)),Z1189,Z1189⟩,⟨Z1886,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1886,Z1886⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [3,20,33] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),(zb 54 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨Z1322,(zp true [11,26,47] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2199,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),Z2199,Z2199⟩,⟨Z2868,(zp false [6,53,57] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [30,57,63] [] 0 0 (by decide)),(R (R Z933 u66 66) u90 90)⟩,⟨Z1492,(zp true [14,26,62] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk109.1.2.1.1.2,(zp false [3,23] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 Z3097 124),(zp false [17,18,30] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1038,(zp true [22,47] [16] 1 0 (by decide)),Z1038,Z1038⟩,⟨(R u96 Z1653 96),(zp true [19,35,62] [] 0 0 (by decide)),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3352,(zp false [17,57,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),(zb 33 4 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R u72 Z334 72)⟩,⟨Z1214,(zp true [11,14,47] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z1996,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1996,Z1996⟩,⟨Z2813,(zp false [3,27,51] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(m.conC 1 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1381,(zp true [11,47,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.2.2.2,(zp true [26,28,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2885,(zp false [9,18,29] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z982,(zp true [19,26] [16] 1 0 (by decide)),Z982,Z982⟩,⟨Z1516,(zp true [14,47,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1096,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3464,(zp false [18,24,27] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 0 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1104,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z1104,Z1104⟩,⟨Z1743,(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),Z1743,Z1743⟩,⟨bk113.2.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zb 35 4 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2020,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z2020,Z2020⟩,⟨Z2819,(zp false [3,29,51] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 61 3 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1388,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1388,Z1388⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,38,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2890,(zp false [9,20,29] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z988,(zp true [19,38] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1528,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1528,Z1528⟩,⟨Z2435,(zp false [17,20] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3176,(zp false [17,23,39] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 21 3 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1157,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z1157,Z1157⟩,⟨Z1833,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1833,Z1833⟩,⟨(R u124 Z2671 124),(zp false [3,9,53] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 41 5 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1267,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1267,Z1267⟩,⟨Z2060,(zp true [22,35,47] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2840,(zp false [6,9,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,22] [32] 0 1 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨Z1415,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1415,Z1415⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z2972 u60 60),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z1004,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),Z1004,Z1004⟩,⟨Z1590,(zp true [19,22,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3258,(zp false [17,27,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,(zb 25 5 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z161⟩,⟨Z1178,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z1178,Z1178⟩,⟨Z1866,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1866,Z1866⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 48 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1311,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1311,Z1311⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2856,(zp false [6,27,39] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z883,(zp true [14,19] [16] 1 0 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z883⟩,⟨(R u124 (R u96 Z1458 96) 124),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 Z3082 124),(zp false [9,33,53] [] 0 0 (by decide)),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1026,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),Z1026,Z1026⟩,⟨Z1609,(zp true [19,26,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2522,(zp false [20,53] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨(R u124 (R u96 Z3308 96) 124),(zp false [17,30,54] [] 0 0 (by decide)),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 29 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1194,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1194,Z1194⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(zp false [3,23,29] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z589,(zb 55 0 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z589⟩,⟨Z1327,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨Z2206,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z2206,Z2206⟩,⟨Z2873,(zp false [9,17,24] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z957,(zp true [14,55] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z957⟩,⟨Z1498,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1498,Z1498⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 Z3102 124),(zp false [17,20,23] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1063,(zp true [22,62] [16] 1 0 (by decide)),Z1063,Z1063⟩,⟨(R u96 Z1662 96),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨bk113.1.2.2.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3382,(zp false [18,20,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 17 4 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1113,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z1113,Z1113⟩,⟨Z1756,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1756,Z1756⟩,⟨(R Z2650 u60 60),(zp false [53,57] [46] 0 1 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),(zb 37 4 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R u72 Z386 72)⟩,⟨Z1234,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1234,Z1234⟩,⟨Z2043,(zp true [22,26,38] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2823,(zp false [3,29,63] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(m.conC 6 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1394,(zp true [14,19,26] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk49.2.2.2.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z992,(zp true [19,55] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1543 u14 14) u32 32),(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨Z2456,(zp false [17,24] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨Z3182,(zp false [17,23,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 1 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1161,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z1161,Z1161⟩,⟨Z1847,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u86 86) u126 126),Z1847,Z1847⟩,⟨Z2677,(zp false [3,17,23] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R Z481 u14 14),(zb 42 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R Z481 u14 14)⟩,⟨Z1279,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z1279,Z1279⟩,⟨(R Z2072 u8 8),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2844,(zp false [6,17,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,28] [16] 1 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),(R u16 Z784 16)⟩,⟨(R Z1434 u32 32),(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp true [35,38,47] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z2999,(zp false [9,27,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z1008,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),Z1008,Z1008⟩,⟨(R Z1594 u32 32),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3263,(zp false [17,27,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,(zb 26 4 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z165⟩,⟨Z1182,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z1182,Z1182⟩,⟨Z1876,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1876,Z1876⟩,⟨Z2748,(zp false [3,18,51] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1315,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1315,Z1315⟩,⟨Z2155,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z2155,Z2155⟩,⟨Z2860,(zp false [6,29,39] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨Z905,(zp true [14,22] [32] 0 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z905⟩,⟨Z1468,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨bk109.1.2.2.1.2,(zp true [38,47,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3089 124),(zp false [9,53,57] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1031,(zp true [22,28] [16] 1 0 (by decide)),Z1031,Z1031⟩,⟨Z1613,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1613,Z1613⟩,⟨bk49.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3322,(zp false [17,39,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z320,(zb 30 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z320⟩,⟨Z1198,(zp true [55,62] [32] 0 1 (by decide)),Z1198,Z1198⟩,⟨Z1949,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u126 126),Z1949,Z1949⟩,⟨Z2797,(zp false [3,23,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z613 u80 80),(zb 57 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1360,(zp true [11,35,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2878,(zp false [9,17,33] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z962,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(zp false [51,53,54] [] 0 0 (by decide)),Z962⟩,⟨Z1506,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨bk109.2.2.1.1.1,(zp false [6,27] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1068,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z1068,Z1068⟩,⟨(R u96 (R Z1672 u80 80) 96),(zp true [19,47,62] [] 0 0 (by decide)),(R u96 (R Z1672 u80 80) 96),(R u96 (R Z1672 u80 80) 96)⟩,⟨Z2574,(zp false [27,53] [46] 0 1 (by decide)),Z2574,Z2574⟩,⟨Z3417,(zp false [18,23,29] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 2 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1149,(zp true [26,35] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R Z2654 u60 60),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zb 38 2 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u96 (R u72 Z1244 72) 96),(zp true [11,19,55] [] 0 0 (by decide)),(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨Z2048,(zp true [22,26,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2831,(zp false [3,33,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zb 62 4 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80)⟩,⟨Z1403,(zp true [14,19,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z996,(zp true [19,62] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1572,(R (zp true [19,21,55] [] 0 0 (by decide)) u86 86),Z1572,Z1572⟩,⟨(R Z2486 u80 80),(zp false [17,29] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3220,(zp false [17,24,30] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 5 (by decide)),(zp false [18,54,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1165,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z1165,Z1165⟩,⟨Z1852,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1852,Z1852⟩,⟨bk49.2.2.1.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z489,(m.conC 4 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z489⟩,⟨(R Z1301 u90 90),(zp true [11,22,26] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u72 Z2082 72),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2848,(zp false [6,18,53] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,38] [32] 0 1 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1439 u32 32) u60 60),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp true [35,47,62] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [9,29,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z1018,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z1018,Z1018⟩,⟨(R u96 Z1601 96),(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.1.2.1.1,(zp false [20,27] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3272,(zp false [17,29,39] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 27 3 (by decide)),(zp false [20,24,54] [] 0 0 (by decide)),(R u72 Z173 72)⟩,⟨Z1186,(zp true [38,47] [32] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z1883,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u102 102) u126 126),Z1883,Z1883⟩,⟨Z2754,(zp false [3,20,27] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 51 5 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1319,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1319,Z1319⟩,⟨Z2178,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),Z2178,Z2178⟩,⟨Z2865,(zp false [6,29,63] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(zp true [14,26] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1488,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk109.1.2.2.1.1,(zp false [3,6] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 Z3094 124),(zp false [17,18,23] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1035,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z1035,Z1035⟩,⟨Z1618,(zp true [19,35,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3333,(zp false [17,53,57] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(zb 33 0 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),(R u72 Z331 72)⟩,⟨Z1202,(zp true [11,14,22] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨(R Z1966 u6 6),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u86 86) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2807,(zp false [3,27,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z617 u80 80),(m.conC 2 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨Z1368,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1368,Z1368⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2882,(zp false [9,17,57] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z979,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),Z979,Z979⟩,⟨Z1513,(zp true [14,38,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,17] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u96 (R Z1676 u80 80) 96),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),(R u96 (R Z1676 u80 80) 96),(R u96 (R Z1676 u80 80) 96)⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3460,(zp false [18,23,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 0 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1153,(zp true [26,47] [32] 0 1 (by decide)),Z1153,Z1153⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2665 124),(zp false [3,9,17] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 41 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1254,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1254,Z1254⟩,⟨Z2052,(zp true [22,28,47] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2836,(zp false [3,39,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,19] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨Z1410,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1410,Z1410⟩,⟨bk43.2.1.2.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2965,(zp false [9,24,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z1000,(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),Z1000,Z1000⟩,⟨Z1586,(zp true [19,22,26] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3236,(zp false [17,24,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 3 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1174,(zp true [35,38] [32] 0 1 (by decide)),Z1174,Z1174⟩,⟨Z1858,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u86 86) u126 126),Z1858,Z1858⟩,⟨bk113.2.2.1.1.1,(zp false [3,17,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z512,(zb 47 3 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z512⟩,⟨Z1306,(zp true [11,22,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u72 Z2094 72),(zp true [22,47,62] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2852,(zp false [6,20,54] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,55] [32] 0 1 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1447,(zp true [14,22,55] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z1022,(R (R (zp true [21,61] [16] 1 0 (by decide)) u86 86) u126 126),Z1022,Z1022⟩,⟨(R u96 Z1605 96),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u124 (R u96 Z3297 96) 124),(zp false [17,29,57] [] 0 0 (by decide)),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(zb 28 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),(R u72 Z184 72)⟩,⟨Z1190,(zp true [41,47] [32] 0 1 (by decide)),Z1190,Z1190⟩,⟨Z1887,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1887,Z1887⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),(zb 54 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1323,(zp true [11,26,55] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2201,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z2201,Z2201⟩,⟨Z2869,(zp false [6,53,63] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(zp true [14,38] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1493,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1493,Z1493⟩,⟨bk109.2.1.2.1.1,(zp false [3,27] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 Z3098 124),(zp false [17,18,39] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1040,(zp true [22,47] [32] 0 1 (by decide)),Z1040,Z1040⟩,⟨(R u96 Z1655 96),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3353,(zp false [18,20,23] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),(zb 33 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R u72 Z335 72)⟩,⟨(R (R Z1222 u8 8) u32 32),(zp true [11,14,55] [] 0 0 (by decide)),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2003,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z2003,Z2003⟩,⟨Z2815,(zp false [3,27,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 61 0 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1382,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1382,Z1382⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2886,(zp false [9,18,57] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z983,(zp true [19,26] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1517,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3153 u126 126),(zp false [17,23,27] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1097,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3465,(zp false [18,24,29] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 1 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1106,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),Z1106,Z1106⟩,⟨Z1744,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u86 86) u126 126),Z1744,Z1744⟩,⟨bk113.2.1.1.1.2.1,(zp false [30,63] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zb 37 0 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(zp true [11,19,26] [] 0 0 (by decide)),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2021,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨Z2820,(zp false [3,29,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zb 61 4 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1389,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1389,Z1389⟩,⟨bk107.1.2.2.1.1,(zp true [26,47,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2891,(zp false [9,20,33] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z989,(zp true [19,41] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1537,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1537,Z1537⟩,⟨(R u16 Z2453 16),(zp false [17,23] [40] 1 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3179,(zp false [17,23,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 21 5 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1158,(zp true [26,62] [16] 1 0 (by decide)),Z1158,Z1158⟩,⟨Z1837,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1837,Z1837⟩,⟨(R u124 Z2672 124),(zp false [3,9,57] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z455,(zb 42 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z455⟩,⟨Z1275,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1275,Z1275⟩,⟨Z2061,(zp true [22,35,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2841,(zp false [6,17,20] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1416,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 Z2975 124),(zp false [9,24,63] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z1005,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨Z1591,(zp true [19,22,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3260,(zp false [17,27,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 26 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1179,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z1179,Z1179⟩,⟨Z1867,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1867,Z1867⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 48 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1312,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2857,(zp false [6,27,53] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z894,(zp true [14,19] [32] 0 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z894⟩,⟨(R u124 Z1459 124),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3083 124),(zp false [9,39,53] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1028,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z1028,Z1028⟩,⟨Z1610,(zp true [19,28,35] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,53] [46] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u124 (R u96 Z3309 96) 124),(zp false [17,30,57] [] 0 0 (by decide)),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨Z300,(zb 29 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z300⟩,⟨Z1195,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1195,Z1195⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u86 86) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2787,(zp false [3,23,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z593,(zb 55 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z593⟩,⟨Z1329,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1329,Z1329⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2874,(zp false [9,17,27] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨Z958,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(zp false [39,53,54] [] 0 0 (by decide)),Z958⟩,⟨Z1499,(zp true [14,28,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk45.2.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 Z3103 124),(zp false [17,20,24] [] 0 0 (by decide)),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1064,(zp true [22,62] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨(R u96 Z1664 96),(zp true [19,38,62] [] 0 0 (by decide)),(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨bk113.2.1.1.1.1,(zp false [27,30] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3385,(zp false [18,20,63] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 5 (by decide)),(zp false [18,27,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z1119 u6 6),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2651,(zp false [53,63] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z389 72),(zb 37 5 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R u72 Z389 72)⟩,⟨(R u96 (R u72 Z1235 72) 96),(zp true [11,19,38] [] 0 0 (by decide)),(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨Z2044,(zp true [22,26,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2827,(zp false [3,30,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zb 62 1 (by decide)),(zp false [27,30,54] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1395,(zp true [14,19,28] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z993,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z993,Z993⟩,⟨(R Z1544 u14 14),(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R Z2483 u80 80),(zp false [17,27] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3183,(zp false [17,23,63] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 2 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1162,(zp true [28,38] [32] 0 1 (by decide)),Z1162,Z1162⟩,⟨Z1849,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1849,Z1849⟩,⟨Z2681,(zp false [3,17,24] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z483,(zb 44 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z483⟩,⟨Z1292,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z1292,Z1292⟩,⟨(R Z2074 u8 8),(zp true [22,38,47] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2845,(zp false [6,17,53] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),(zp true [11,28] [32] 0 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u86 86) u126 126),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,38,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z1009,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),Z1009,Z1009⟩,⟨(R Z1596 u32 32),(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3264,(zp false [17,27,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 26 5 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1183,(R (R (zp true [37,61] [32] 0 1 (by decide)) u102 102) u126 126),Z1183,Z1183⟩,⟨Z1877,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1877,Z1877⟩,⟨Z2749,(zp false [3,18,53] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 51 2 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1316,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨Z2175,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z2175,Z2175⟩,⟨Z2861,(zp false [6,29,51] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z906,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [29,57,63] [] 0 0 (by decide)),Z906⟩,⟨Z1471,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk109.2.1.1.2.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 Z3091 124),(zp false [9,53,63] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1032,(zp true [22,28] [32] 0 1 (by decide)),Z1032,Z1032⟩,⟨Z1614,(zp true [19,28,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3324,(zp false [17,39,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(zb 30 1 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),(R Z321 u8 8)⟩,⟨Z1199,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z1955,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1955,Z1955⟩,⟨Z2801,(zp false [3,23,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z614 u80 80),(zb 57 1 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R Z614 u80 80)⟩,⟨Z1361,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1361,Z1361⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2879,(zp false [9,17,39] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z967,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(zp false [51,53,57] [] 0 0 (by decide)),Z967⟩,⟨Z1507,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,51] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk45.2.2.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1083,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),Z1083,Z1083⟩,⟨(R u96 Z1673 96),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u96 Z1673 96),(R u96 Z1673 96)⟩,⟨Z2575,(zp false [27,63] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3418,(zp false [18,23,30] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 3 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1150,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z1150,Z1150⟩,⟨Z1784,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z1784,Z1784⟩,⟨(R u124 Z2659 124),(zp false [3,6,29] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zb 38 3 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),(R (R u72 Z404 72) u80 80)⟩,⟨(R u96 Z1245 96),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2049,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z2049,Z2049⟩,⟨Z2833,(zp false [3,39,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z724,(zb 62 5 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z724⟩,⟨Z1407,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨Z2242,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z2242,Z2242⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z997,(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),Z997,Z997⟩,⟨Z1583,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z1583,Z1583⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3232,(zp false [17,24,39] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 0 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1166,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z1166,Z1166⟩,⟨Z1853,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1853,Z1853⟩,⟨bk113.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zb 47 0 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),(zp true [11,22,28] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u72 Z2084 72),(zp true [22,41,62] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2849,(zp false [6,18,54] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,41] [32] 0 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u96 Z1444 96),(zp true [14,22,28] [] 0 0 (by decide)),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨bk45.1.2.2.2.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [9,29,33] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z1019,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z1019,Z1019⟩,⟨(R u96 Z1602 96),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk113.1.2.1.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3278,(zp false [17,29,51] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 27 4 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),(R u72 Z174 72)⟩,⟨Z1187,(zp true [38,55] [32] 0 1 (by decide)),Z1187,Z1187⟩,⟨Z1884,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1884,Z1884⟩,⟨Z2756,(zp false [3,20,29] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z559,(zb 53 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z559⟩,⟨Z1320,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1320,Z1320⟩,⟨Z2196,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2196,Z2196⟩,⟨Z2866,(zp false [6,30,54] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [14,28] [32] 0 1 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90)⟩,⟨Z1489,(zp true [14,26,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 Z3095 124),(zp false [17,18,27] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1036,(zp true [22,38] [16] 1 0 (by decide)),Z1036,Z1036⟩,⟨Z1624,(zp true [19,35,55] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3339,(zp false [17,53,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(zb 33 1 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),(R u72 Z332 72)⟩,⟨Z1205,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1205,Z1205⟩,⟨(R Z1967 u6 6),(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2809,(zp false [3,27,30] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z618,(m.conC 8 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),Z618⟩,⟨Z1369,(zp true [11,38,55] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,(zp false [9,17,63] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z980,(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),Z980,Z980⟩,⟨Z1514,(zp true [14,47,55] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u96 (R Z1677 u80 80) 96),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R u96 (R Z1677 u80 80) 96),(R u96 (R Z1677 u80 80) 96)⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3462,(zp false [18,23,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1154,(zp true [26,55] [16] 1 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2666,(zp false [3,9,20] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 41 1 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1255,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1255,Z1255⟩,⟨Z2054,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨Z2837,(zp false [3,39,63] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z750,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [27,51,63] [] 0 0 (by decide)),Z750⟩,⟨Z1411,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1411,Z1411⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z2968 u60 60),(zp false [9,24,30] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z1001,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),Z1001,Z1001⟩,⟨Z1587,(zp true [19,22,28] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3237,(zp false [17,24,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1175,(zp true [35,47] [32] 0 1 (by decide)),Z1175,Z1175⟩,⟨Z1862,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1862,Z1862⟩,⟨bk113.2.2.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 47 4 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1308,(zp true [11,22,55] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u72 Z2095 72),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2853,(zp false [6,23,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(zp false [29,51,53] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u124 Z1448 124),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z1023,(R (R (zp true [21,61] [32] 0 1 (by decide)) u86 86) u126 126),Z1023,Z1023⟩,⟨(R u96 Z1606 96),(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u96 Z3299 96),(zp false [17,29,63] [] 0 0 (by decide)),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 28 3 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),(R u72 Z185 72)⟩,⟨Z1191,(zp true [41,55] [32] 0 1 (by decide)),Z1191,Z1191⟩,⟨Z1888,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u86 86) u126 126),Z1888,Z1888⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [3,20,53] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u16 Z577 16),(zb 54 2 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1324,(zp true [11,28,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2202,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u90 90) u102 102),Z2202,Z2202⟩,⟨Z2870,(zp false [6,54,63] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z936,(zp true [14,47] [16] 0 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z936⟩,⟨Z1494,(zp true [14,28,38] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u109 Z2328 109),(zp false [3,39] [40] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3099 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1041,(zp true [22,55] [32] 0 1 (by decide)),Z1041,Z1041⟩,⟨(R u96 Z1656 96),(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3355,(zp false [18,20,24] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),(zb 35 0 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),(R u72 Z336 72)⟩,⟨(R Z1223 u32 32),(zp true [11,14,62] [] 0 0 (by decide)),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2006,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z2006,Z2006⟩,⟨Z2816,(zp false [3,27,63] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 61 1 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,(zp true [11,47,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.1.1,(zp true [26,35,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2887,(zp false [9,20,23] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z984,(zp true [19,28] [16] 1 0 (by decide)),Z984,Z984⟩,⟨Z1519,(zp true [14,55,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3169,(zp false [17,23,29] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z1099,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3467,(zp false [18,24,30] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
